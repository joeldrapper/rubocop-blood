# frozen_string_literal: true

# Offense-level diff of upstream RuboCop 1.92.3 and rubocop-native for a few
# cops, for porting work: faster and more focused than bench/difftest.rb.
#
#   ruby bench/copdiff.rb [options] COPS DIR... [-- EXTRA RUBOCOP ARGS]
#
#   COPS            comma-separated cop names (passed to `--only`)
#   DIR...          directories to run in (each run is `cd DIR && rubocop ...`);
#                   a directory with gNN subdirectories (a spec corpus cop dir,
#                   e.g. <corpus>/specs/rubocop/metrics/abc_size) runs in each
#   --native BIN    rubocop-native binary (default: target/release/rubocop-native)
#   --specs         use the spec corpus plugin gems (bench/specs/env.sh) on both
#                   sides; on by default for directories under <corpus>/specs
#   --show N        diffs to print per directory (default 20)
#   --jobs N        directories run concurrently (default 4)
#   --allow-bridged don't stop when a cop in COPS runs in the Ruby bridge
#
# rubocop-native runs with RUBOCOP_NATIVE_EXPECT_NATIVE=COPS: if a cop in
# COPS would run in the bridge (no native implementation, its `configure`
# failing for the config, or `native_autocorrect` false under -a/-A), it
# exits 2 and says why, rather than compare upstream with upstream.
#
# Both sides run as `--format json --out FILE --only COPS --cache false
# EXTRA...` (e.g. `-- -c /path/stress.yml`), with the environment
# bench/difftest.rb gives the directory (the spec corpus gems, the
# rubocop-rspec plugin for <corpus>/src/rubocop-rspec). Offenses are compared as multisets keyed
# by path, cop, location (line, column, last line, last column), message and
# severity. Prints one line per directory with offense counts and diffs, the
# diffs themselves (`-` upstream only, `+` native only), and totals.
#
# Exit status: 0 when nothing differs, 1 otherwise.

require 'json'
require 'open3'
require 'optparse'
require 'tmpdir'
require_relative 'pinned_gems'

ROOT = File.expand_path('..', __dir__)
CORPUS = ENV.fetch('CORPUS', '/home/user/corpus')

opts = { native: File.join(ROOT, 'target/release/rubocop-native'), show: 20, jobs: 4 }
argv = ARGV.dup
extra = []
if (i = argv.index('--'))
  extra = argv[(i + 1)..]
  argv = argv[0...i]
end
OptionParser.new do |o|
  o.on('--native BIN') { |v| opts[:native] = File.expand_path(v) }
  o.on('--specs') { opts[:specs] = true }
  o.on('--show N', Integer) { |v| opts[:show] = v }
  o.on('--jobs N', Integer) { |v| opts[:jobs] = v }
  o.on('--allow-bridged') { opts[:allow_bridged] = true }
end.parse!(argv)
PinnedGems.check!
abort 'usage: ruby bench/copdiff.rb [options] COPS DIR... [-- ARGS]' if argv.size < 2
cops = argv.shift
dirs = argv.flat_map do |d|
  d = File.expand_path(d)
  subs = Dir.children(d).grep(/\Ag\d+\z/).sort.map { |s| File.join(d, s) }
  subs.empty? ? [d] : subs
end

def specs_env
  system_gems = Open3.capture2('env', '-u', 'GEM_HOME', '-u', 'GEM_PATH', 'ruby', '-e', 'print Gem.default_dir')[0]
  home = File.join(CORPUS, 'specs-gems')
  { 'GEM_HOME' => home, 'GEM_PATH' => [home, system_gems].join(File::PATH_SEPARATOR) }
end
SPECS_ENV = specs_env

# bench/difftest.rb's `variant_env`.
def dir_env(dir, specs)
  return SPECS_ENV if specs || dir.start_with?(File.join(CORPUS, 'specs'))
  return {} unless dir == File.join(CORPUS, 'src', 'rubocop-rspec')

  { 'GEM_PATH' => [File.join(CORPUS, 'gems', 'rubocop-rspec'), *Gem.path].join(File::PATH_SEPARATOR) }
end

def run(env, cmd, dir)
  Dir.mktmpdir('copdiff') do |tmp|
    out_file = File.join(tmp, 'out.json')
    t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    _out, err, st = Open3.capture3(env, *cmd, '--out', out_file, chdir: dir)
    secs = Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
    json = begin
      JSON.parse(File.read(out_file))
    rescue JSON::ParserError, Errno::ENOENT
      nil
    end
    { json: json, err: err, status: st.exitstatus, secs: secs }
  end
end

def offenses(json)
  return nil unless json

  json['files'].flat_map do |f|
    f['offenses'].map do |o|
      l = o['location']
      [f['path'], o['cop_name'], l['start_line'], l['start_column'], l['last_line'], l['last_column'],
       o['message'], o['severity']]
    end
  end
end

def fmt(o)
  path, cop, line, col, last_line, last_col, msg, sev = o
  "#{path}:#{line}:#{col}-#{last_line}:#{last_col} #{cop} (#{sev}) #{msg}"
end

base = ['--format', 'json', '--only', cops, '--cache', 'false', *extra]
upstream = ['rubocop', '_1.92.3_', *base]
native = [opts[:native], *base]

results = Array.new(dirs.size)
queue = Queue.new
dirs.each_with_index { |d, i| queue << [d, i] }
threads = Array.new([opts[:jobs], dirs.size].min) do
  Thread.new do
    while (item = begin
      queue.pop(true)
    rescue ThreadError
      nil
    end)
      dir, i = item
      env = dir_env(dir, opts[:specs])
      nenv = opts[:allow_bridged] ? env : env.merge('RUBOCOP_NATIVE_EXPECT_NATIVE' => cops)
      results[i] = [dir, run(env, upstream, dir), run(nenv, native, dir)]
    end
  end
end
threads.each(&:join)

total = { up: 0, native: 0, diffs: 0, up_secs: 0.0, native_secs: 0.0 }
failed = false
results.each do |dir, up, nat|
  rel = dir.delete_prefix("#{CORPUS}/")
  a = offenses(up[:json])
  b = offenses(nat[:json])
  unless a && b
    failed = true
    puts "#{rel}: no JSON from #{a ? 'native' : 'upstream'} (exit #{a ? nat[:status] : up[:status]})"
    puts (a ? nat : up)[:err].lines.first(10).map { "  #{_1}" }.join
    next
  end
  ta = a.tally
  tb = b.tally
  only_up = ta.flat_map { |o, n| [o] * [n - tb.fetch(o, 0), 0].max }
  only_native = tb.flat_map { |o, n| [o] * [n - ta.fetch(o, 0), 0].max }
  diffs = only_up.size + only_native.size
  status_note = up[:status] == nat[:status] ? '' : " exit #{up[:status]} vs #{nat[:status]}"
  failed ||= diffs.positive? || !status_note.empty?
  printf("%-60s upstream %6d  native %6d  diffs %4d  (%.1fs / %.1fs)%s\n",
         rel, a.size, b.size, diffs, up[:secs], nat[:secs], status_note)
  (only_up.map { "  - #{fmt(_1)}" } + only_native.map { "  + #{fmt(_1)}" })
    .sort_by { _1[4..] }.first(opts[:show]).each { puts _1 }
  total[:up] += a.size
  total[:native] += b.size
  total[:diffs] += diffs
  total[:up_secs] += up[:secs]
  total[:native_secs] += nat[:secs]
end
printf("TOTAL %d dirs: upstream %d offenses, native %d, diffs %d (%.1fs / %.1fs)\n",
       results.size, total[:up], total[:native], total[:diffs], total[:up_secs], total[:native_secs])
# A file the runner bridges whole on purpose (a plugin may preprocess it, or
# the Parser gem reads it differently) is only a note, not a failure.
bridged = results.flat_map { |_, _, nat| nat[:err].b.lines.grep(/RUBOCOP_NATIVE_EXPECT_NATIVE/) }
                 .grep_v(/ ran in the Ruby bridge for /).uniq
unless bridged.empty?
  puts "\nNOT NATIVE: these runs stopped because a cop under test would run in the Ruby bridge"
  puts '(pass --allow-bridged to compare anyway):'
  bridged.each { puts "  #{_1}" }
end
exit(failed ? 1 : 0)
