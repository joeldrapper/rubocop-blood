# frozen_string_literal: true

# Differential harness: upstream RuboCop 1.92.3 vs rubocop-native on the
# corpus, compared exactly.
#
#   ruby bench/difftest.rb [options]
#
#   --repos a,b         corpus repos (default: every repo in bench/corpus.txt;
#                       `--repos none` for spec suites only)
#   --specs a,b         spec-suite corpus (docs/spec-corpus.md): each suite in
#                       <corpus>/specs/<suite> is one more variant, `spec`, run
#                       with its plugins on the gem path (bench/specs/env.sh)
#   --variants src,default
#                       src = the repo's own config (/home/user/corpus/src/<repo>),
#                       default = default config (/home/user/corpus/default/<repo>)
#   --modes bridge,native
#                       bridge = RUBOCOP_NATIVE_BRIDGE_ONLY=1 (every cop in Ruby);
#                       native = native cops on (the default)
#   --native BIN        rubocop-native binary (default: target/release/rubocop-native)
#   --corpus DIR        corpus root (default: $CORPUS or /home/user/corpus)
#   --cache DIR         upstream output cache (default: <corpus>/upstream-cache)
#   --out DIR           per-diff details (default: tmp/difftest)
#   --args "..."        extra rubocop arguments for both sides
#   --autocorrect a|A   autocorrect (`-a` or `-A`): each side runs in its own
#                       fresh copy of the repo (at the same path, under a
#                       directory private to the run), and the
#                       files it changed are compared byte for byte
#   --show N            diffs to print per run (default 10)
#   --allow-bridged     with `--only COPS` in --args, don't stop when one of
#                       COPS runs in the Ruby bridge in native mode
#
# In native mode with `--only COPS` in --args, rubocop-native runs with
# RUBOCOP_NATIVE_EXPECT_NATIVE=COPS: if one would run in the bridge (no native
# implementation, `configure` failing for the repo's config, or
# `native_autocorrect` false under --autocorrect), it exits 2 and says why,
# instead of comparing upstream with upstream.
#
# For every repo variant, upstream runs as
#   rubocop _1.92.3_ --format progress --format json --out J -P --cache-root <fresh dir>
# (progress on stdout: with `-P`, a progress formatter writing to an `--out`
# file repeats "Inspecting N files" once per forked worker, an upstream quirk)
# and its outputs, stderr and exit status are cached on disk, keyed by the
# repo SHA, the arguments and the installed rubocop gems, so reruns only run
# rubocop-native. rubocop-native runs with the same arguments (minus the
# cache options, which it ignores anyway).
#
# Compared: exit status; the inspected file list (in order); the JSON
# summary and metadata; every offense (cop, location, message, severity,
# correctable, corrected), per file and in order; the progress output byte
# for byte. stderr is compared as a set of lines (parallel upstream prints
# warnings in any order) and reported, but does not count as a diff.
# With --autocorrect, also every file either side changed, byte for byte
# (upstream's corrected files are cached with its outputs).
#
# Exit status: 0 when nothing differs, 1 otherwise.

require 'digest'
require 'fileutils'
require 'json'
require 'open3'
require 'optparse'
require 'shellwords'
require 'tmpdir'
require_relative 'pinned_gems'

HERE = File.expand_path(__dir__)
ROOT = File.dirname(HERE)
UPSTREAM_VERSION = '1.92.3'

opts = {
  corpus: ENV.fetch('CORPUS', '/home/user/corpus'),
  variants: %w[src default],
  modes: %w[bridge native],
  native: File.join(ROOT, 'target/release/rubocop-native'),
  out: File.join(ROOT, 'tmp/difftest'),
  args: [],
  show: 10
}
OptionParser.new do |o|
  o.on('--repos LIST') { |v| opts[:repos] = v == 'none' ? [] : v.split(',') }
  o.on('--specs LIST') { |v| opts[:specs] = v.split(',') }
  o.on('--variants LIST') { |v| opts[:variants] = v.split(',') }
  o.on('--modes LIST') { |v| opts[:modes] = v.split(',') }
  o.on('--native BIN') { |v| opts[:native] = File.expand_path(v) }
  o.on('--corpus DIR') { |v| opts[:corpus] = v }
  o.on('--cache DIR') { |v| opts[:cache] = v }
  o.on('--out DIR') { |v| opts[:out] = File.expand_path(v) }
  o.on('--args ARGS') { |v| opts[:args] = Shellwords.split(v) }
  o.on('--autocorrect MODE', %w[a A]) { |v| opts[:autocorrect] = v }
  o.on('--show N', Integer) { |v| opts[:show] = v }
  o.on('--allow-bridged') { opts[:allow_bridged] = true }
end.parse!
PinnedGems.check!
opts[:cache] ||= File.join(opts[:corpus], 'upstream-cache')
opts[:args] = ["-#{opts[:autocorrect]}", *opts[:args]] if opts[:autocorrect]

# The cops named by `--only` in --args (`--only A,B` or `--only=A,B`).
def only_cops(args)
  args.each_with_index.filter_map do |a, i|
    if a == '--only' then args[i + 1]
    elsif a.start_with?('--only=') then a.delete_prefix('--only=')
    end
  end.join(',')
end
# The runner's note for a file it sends to the bridge whole on purpose (a
# plugin may preprocess it, or the Parser gem reads it differently from
# Prism): every cop runs there for that file, as designed, so it is neither
# a NOT NATIVE failure nor a stderr difference.
BRIDGED_FILE = /RUBOCOP_NATIVE_EXPECT_NATIVE: \S+ ran in the Ruby bridge for /
EXPECT_NATIVE = opts[:allow_bridged] ? '' : only_cops(opts[:args])

CORPUS = File.readlines(File.join(HERE, 'corpus.txt')).filter_map do |l|
  next if l.start_with?('#') || l.strip.empty?

  name, repo, sha, role = l.split
  { name: name, repo: repo, sha: sha, role: role }
end
repos = opts[:repos] ? CORPUS.select { |r| opts[:repos].include?(r[:name]) } : CORPUS
abort "unknown repos: #{opts[:repos] - repos.map { _1[:name] }}" if opts[:repos] && repos.size != opts[:repos].size

# Spec suites: the variant `spec` of a pseudo-repo per suite, keyed by the
# spec sources' commit and the generated corpus's manifest.
SPEC_SUITES = File.readlines(File.join(HERE, 'specs', 'sources.txt')).filter_map do |l|
  next if l.start_with?('#') || l.strip.empty?

  name, repo, _tag, sha = l.split
  { name: name, repo: repo, sha: sha, spec: true }
end
if opts[:specs]
  specs = SPEC_SUITES.select { |s| opts[:specs].include?(s[:name]) }
  abort "unknown spec suites: #{opts[:specs] - specs.map { _1[:name] }}" if specs.size != opts[:specs].size
  specs.each do |s|
    manifest = File.join(opts[:corpus], 'specs', "#{s[:name]}.manifest.jsonl")
    s[:sha] += "+#{Digest::SHA256.file(manifest).hexdigest[0, 16]}" if File.exist?(manifest)
  end
  repos += specs
end

# Environment a variant needs on both sides. rubocop-rspec's own config loads
# the repo's unreleased plugin code (Bundler's `gemspec`); prepare_corpus.sh
# installs it as a gem into its own GEM_HOME.
def variant_env(corpus, repo, variant)
  if variant == 'spec'
    # bench/specs/env.sh
    system_gems = ENV.fetch('SPECS_SYSTEM_GEMS', Gem.default_dir)
    home = File.join(corpus, 'specs-gems')
    return { 'GEM_HOME' => home, 'GEM_PATH' => [home, system_gems].join(File::PATH_SEPARATOR) }
  end
  return {} unless repo == 'rubocop-rspec' && variant == 'src'

  gems = File.join(corpus, 'gems', 'rubocop-rspec')
  { 'GEM_PATH' => [gems, *Gem.path].join(File::PATH_SEPARATOR) }
end

# Without CI set, both sides would print extension suggestions; `--out`
# already turns them off, this makes it independent of the arguments.
BASE_ENV = { 'CI' => '1', 'NO_COLOR' => nil, 'RUBOCOP_OPTS' => nil }.freeze

def gem_fingerprint
  @gem_fingerprint ||= Gem::Specification.select { |s| s.name.start_with?('rubocop') }
                                         .map(&:full_name).sort.join(',')
end

# Command output as UTF-8 with invalid bytes replaced, for matching and
# printing: under a US-ASCII locale a non-ASCII message (a cop message about
# a non-ASCII name, say) makes `grep` raise ArgumentError.
def utf8(text)
  text.dup.force_encoding(Encoding::UTF_8).scrub
end

def run_cmd(env, cmd, dir)
  t0 = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  out, err, st = Open3.capture3(env, *cmd, chdir: dir)
  [out, err, st.exitstatus, Process.clock_gettime(Process::CLOCK_MONOTONIC) - t0]
end

# --autocorrect: both sides correct a fresh copy of the repo at this path.
# Each run has its own root, so concurrent runs (several worktrees on one
# box) never share a copy.
def work_dir(repo, variant)
  @work_root ||= Dir.mktmpdir('rubocop-native-difftest-').tap do |root|
    at_exit { FileUtils.rm_rf(root) }
  end
  File.join(@work_root, "#{repo[:name]}-#{variant}")
end

def fresh_copy(dir, work)
  FileUtils.rm_rf(work)
  FileUtils.mkdir_p(File.dirname(work))
  system('cp', '-a', dir, work, exception: true)
end

def tree_files(root)
  Dir.chdir(root) do
    Dir.glob('**/*', File::FNM_DOTMATCH).reject do |f|
      f.split('/').include?('.git') || !File.file?(f) || File.symlink?(f)
    end
  end
end

# Files the run changed, created or deleted: { relative path => sha256 or nil }.
def tree_changes(orig, work)
  changes = {}
  (tree_files(orig) | tree_files(work)).each do |f|
    a = File.join(orig, f)
    b = File.join(work, f)
    next if File.exist?(a) && File.exist?(b) && File.size(a) == File.size(b) && File.binread(a) == File.binread(b)

    changes[f] = File.exist?(b) ? Digest::SHA256.file(b).hexdigest : nil
  end
  changes
end

def save_changes(changes, work, into)
  changes.each_key do |f|
    next unless File.exist?(File.join(work, f))

    FileUtils.mkdir_p(File.dirname(File.join(into, f)))
    FileUtils.cp(File.join(work, f), File.join(into, f))
  end
  File.write(File.join(File.dirname(into), 'changes.json'), JSON.pretty_generate(changes))
end

def upstream(opts, repo, variant, dir, env)
  key = Digest::SHA256.hexdigest(
    [repo[:name], variant, repo[:sha], UPSTREAM_VERSION, opts[:args], gem_fingerprint, env].to_json
  )[0, 16]
  cdir = File.join(opts[:cache], "#{repo[:name]}-#{variant}-#{key}")
  meta = File.join(cdir, 'meta.json')
  return JSON.parse(File.read(meta)).merge('dir' => cdir) if File.exist?(meta)

  # Written into a private directory and renamed into place, so a concurrent
  # run never reads a half-written entry (a complete one has meta.json).
  tdir = "#{cdir}.tmp-#{Process.pid}-#{rand(1 << 32).to_s(16)}"
  FileUtils.mkdir_p(tdir)
  data = Dir.mktmpdir('rubocop-cache') do |cache_root|
    cmd = ['rubocop', "_#{UPSTREAM_VERSION}_", '--format', 'progress',
           '--format', 'json', '--out', File.join(tdir, 'out.json'),
           '-P', '--cache-root', cache_root, *opts[:args]]
    warn "  upstream: #{repo[:name]} (#{variant}) ..."
    run_dir = dir
    if opts[:autocorrect]
      run_dir = work_dir(repo, variant)
      fresh_copy(dir, run_dir)
    end
    out, err, status, secs = run_cmd(BASE_ENV.merge(env), cmd, run_dir)
    File.write(File.join(tdir, 'progress.txt'), out)
    File.write(File.join(tdir, 'stderr.txt'), err)
    if opts[:autocorrect]
      save_changes(tree_changes(dir, run_dir), run_dir, File.join(tdir, 'corrected'))
      FileUtils.rm_rf(run_dir)
    end
    { 'status' => status, 'secs' => secs, 'cmd' => cmd }
  end
  File.write(File.join(tdir, 'meta.json'), JSON.pretty_generate(data))
  publish_cache(tdir, cdir)
  JSON.parse(File.read(meta)).merge('dir' => cdir)
end

# Renames a finished cache entry into place. Another run may have published
# the same entry meanwhile (same inputs, same result): keep theirs. A
# directory left without meta.json by an interrupted older harness is
# replaced.
def publish_cache(tdir, cdir)
  FileUtils.rm_rf(cdir) if File.directory?(cdir) && !File.exist?(File.join(cdir, 'meta.json'))
  File.rename(tdir, cdir)
rescue SystemCallError
  FileUtils.rm_rf(tdir)
  raise unless File.exist?(File.join(cdir, 'meta.json'))
end

def native(opts, repo, variant, mode, dir, env)
  ndir = File.join(opts[:out], "#{repo[:name]}-#{variant}-#{mode}")
  FileUtils.rm_rf(ndir)
  FileUtils.mkdir_p(ndir)
  cmd = [opts[:native], '--format', 'progress',
         '--format', 'json', '--out', File.join(ndir, 'out.json'), '-P', *opts[:args]]
  menv = BASE_ENV.merge(env).merge('RUBOCOP_NATIVE_STATS' => '1',
                                   'RUBOCOP_NATIVE_BRIDGE_ONLY' => mode == 'bridge' ? '1' : nil,
                                   'RUBOCOP_NATIVE_EXPECT_NATIVE' =>
                                     mode == 'native' && !EXPECT_NATIVE.empty? ? EXPECT_NATIVE : nil)
  run_dir = dir
  if opts[:autocorrect]
    run_dir = work_dir(repo, variant)
    fresh_copy(dir, run_dir)
  end
  out, err, status, secs = run_cmd(menv, cmd, run_dir)
  utf8(err).lines.grep(/RUBOCOP_NATIVE_EXPECT_NATIVE/).grep_v(BRIDGED_FILE).each do |l|
    warn "  NOT NATIVE (pass --allow-bridged to compare anyway): #{l}"
  end
  File.write(File.join(ndir, 'progress.txt'), out)
  File.write(File.join(ndir, 'stderr.txt'), err)
  if opts[:autocorrect]
    save_changes(tree_changes(dir, run_dir), run_dir, File.join(ndir, 'corrected'))
    FileUtils.rm_rf(run_dir)
  end
  { 'status' => status, 'secs' => secs, 'dir' => ndir }
end

# --autocorrect: the files each side changed, byte for byte.
def compare_corrections(up, nat)
  uc = read_json(File.join(up['dir'], 'changes.json'))
  nc = read_json(File.join(nat['dir'], 'changes.json'))
  return ["changes.json missing (upstream: #{!uc.nil?}, native: #{!nc.nil?})"] if uc.nil? || nc.nil?

  (uc.keys | nc.keys).sort.filter_map do |f|
    next if uc[f] == nc[f]
    next "#{f}: corrected only by upstream" unless nc.key?(f)
    next "#{f}: corrected only by native" unless uc.key?(f)

    ul = File.binread(File.join(up['dir'], 'corrected', f)).lines rescue []
    nl = File.binread(File.join(nat['dir'], 'corrected', f)).lines rescue []
    i = (0...[ul.size, nl.size].max).find { |k| ul[k] != nl[k] }.to_i
    "#{f}: corrected differently, line #{i + 1}: #{ul[i].inspect} vs #{nl[i].inspect}"
  end
end

def read_json(path)
  JSON.parse(File.read(path))
rescue Errno::ENOENT, JSON::ParserError
  nil
end

OFFENSE_FIELDS = %w[cop_name severity message correctable corrected location].freeze

def offense_key(o)
  OFFENSE_FIELDS.map { |f| o[f] }
end

def describe(o)
  l = o['location']
  "#{l['start_line']}:#{l['start_column']}-#{l['last_line']}:#{l['last_column']} (len #{l['length']}) " \
    "#{o['severity'][0].upcase} #{o['cop_name']}: #{o['message']}#{' [correctable]' if o['correctable']}"
end

# Returns [diffs (array of strings), counts].
def compare(up, nat)
  diffs = []
  diffs << "exit status: upstream #{up['status']}, native #{nat['status']}" if up['status'] != nat['status']
  uj = read_json(File.join(up['dir'], 'out.json'))
  nj = read_json(File.join(nat['dir'], 'out.json'))
  counts = { files: uj&.dig('summary', 'inspected_file_count'), offenses: uj&.dig('summary', 'offense_count'),
             native_offenses: nj&.dig('summary', 'offense_count'), offense_diffs: 0 }
  if uj.nil? || nj.nil?
    if !uj.nil? || !nj.nil?
      diffs << "json output missing (upstream: #{!uj.nil?}, native: #{!nj.nil?})"
    elsif up['status'] != 2
      # Neither side wrote JSON, yet neither reported an error: nothing was
      # compared, which must not pass as "no diffs". (Identical errors,
      # status 2, are compared through stderr.)
      diffs << "json output missing on both sides (exit status #{up['status']})"
    end
    return [diffs, counts]
  end
  diffs << "metadata: #{uj['metadata']} vs #{nj['metadata']}" if uj['metadata'] != nj['metadata']
  diffs << "summary: #{uj['summary']} vs #{nj['summary']}" if uj['summary'] != nj['summary']
  up_paths = uj['files'].map { _1['path'] }
  nat_paths = nj['files'].map { _1['path'] }
  if up_paths != nat_paths
    missing = up_paths - nat_paths
    extra = nat_paths - up_paths
    diffs << "file list differs: #{missing.size} missing (#{missing.first(5).join(', ')}), " \
             "#{extra.size} extra (#{extra.first(5).join(', ')})#{', order differs' if missing.empty? && extra.empty?}"
  end
  nat_by_path = nj['files'].to_h { [_1['path'], _1['offenses']] }
  uj['files'].each do |f|
    a = f['offenses']
    b = nat_by_path[f['path']] || []
    next if a == b

    ak = a.map { offense_key(_1) }
    bk = b.map { offense_key(_1) }
    if ak == bk
      # Only what OFFENSE_FIELDS leaves out differs: the correction edits.
      edits = a.zip(b).reject { |x, y| x == y }.map { |x, y| "#{describe(x)}: #{x['correction'].to_json} vs #{y['correction'].to_json}" }
      diffs << "#{f['path']}: correction edits differ: #{edits.first}"
      counts[:offense_diffs] += 1
      next
    elsif ak.sort_by(&:to_s) == bk.sort_by(&:to_s)
      diffs << "#{f['path']}: same offenses, different order"
      counts[:offense_diffs] += 1
      next
    end
    (a.reject { ak.count(offense_key(_1)) <= bk.count(offense_key(_1)) }).each do |o|
      diffs << "#{f['path']}: missing #{describe(o)}"
      counts[:offense_diffs] += 1
    end
    (b.reject { bk.count(offense_key(_1)) <= ak.count(offense_key(_1)) }).each do |o|
      diffs << "#{f['path']}: extra   #{describe(o)}"
      counts[:offense_diffs] += 1
    end
  end
  up_prog = File.binread(File.join(up['dir'], 'progress.txt')) rescue nil
  nat_prog = File.binread(File.join(nat['dir'], 'progress.txt')) rescue nil
  if up_prog != nat_prog
    ul = (up_prog || '').lines
    nl = (nat_prog || '').lines
    i = (0...[ul.size, nl.size].max).find { |k| ul[k] != nl[k] }
    diffs << "progress output differs at line #{i.to_i + 1}: #{ul[i.to_i].inspect} vs #{nl[i.to_i].inspect}"
  end
  [diffs, counts]
end

def stderr_lines(dir)
  File.binread(File.join(dir, 'stderr.txt')).lines.map(&:chomp)
      .reject { _1.start_with?('rubocop-native stats:') || BRIDGED_FILE.match?(_1) }.uniq.sort
rescue Errno::ENOENT
  []
end

FileUtils.mkdir_p(opts[:out])
rows = []
total_diffs = 0
repos.each do |repo|
  (repo[:spec] ? ['spec'] : opts[:variants]).each do |variant|
    dir = File.join(opts[:corpus], variant == 'spec' ? 'specs' : variant, repo[:name])
    unless Dir.exist?(dir)
      warn "skipping #{repo[:name]} (#{variant}): #{dir} missing (bench/prepare_corpus.sh)"
      next
    end
    env = variant_env(opts[:corpus], repo[:name], variant)
    up = upstream(opts, repo, variant, dir, env)
    opts[:modes].each do |mode|
      warn "  native (#{mode}): #{repo[:name]} (#{variant}) ..."
      nat = native(opts, repo, variant, mode, dir, env)
      diffs, counts = compare(up, nat)
      if opts[:autocorrect]
        cdiffs = compare_corrections(up, nat)
        counts[:corrected_files] = (read_json(File.join(up['dir'], 'changes.json')) || {}).size
        counts[:correction_diffs] = cdiffs.size
        diffs.concat(cdiffs)
      end
      us = stderr_lines(up['dir'])
      ns = stderr_lines(nat['dir'])
      stderr_note = us == ns ? 'same' : "#{(us - ns).size} only upstream, #{(ns - us).size} only native"
      File.write(File.join(nat['dir'], 'diffs.txt'), diffs.join("\n") + "\n")
      File.write(File.join(nat['dir'], 'stderr-diff.txt'),
                 (us - ns).map { "- #{_1}" }.join("\n") + "\n" + (ns - us).map { "+ #{_1}" }.join("\n") + "\n")
      total_diffs += diffs.size
      rows << { repo: repo[:name], variant: variant, mode: mode, files: counts[:files], offenses: counts[:offenses],
                native_offenses: counts[:native_offenses], offense_diffs: counts[:offense_diffs],
                diffs: diffs.size, status: "#{up['status']}/#{nat['status']}", stderr: stderr_note,
                corrected_files: counts[:corrected_files], correction_diffs: counts[:correction_diffs],
                up_secs: up['secs'], nat_secs: nat['secs'] }
      unless diffs.empty?
        puts "#{repo[:name]} (#{variant}, #{mode}): #{diffs.size} diffs, details in #{nat['dir']}/diffs.txt"
        diffs.first(opts[:show]).each { puts "  #{_1}" }
      end
    end
  end
end

puts
ac = opts[:autocorrect]
puts "| repo | config | mode | files | offenses (upstream) | offenses (native) | offense diffs |" \
     "#{' files corrected | correction diffs |' if ac} all diffs | exit (up/native) | stderr lines | upstream s | native s |"
puts "|---|---|---|---:|---:|---:|---:|#{'---:|---:|' if ac}---:|---|---|---:|---:|"
rows.each do |r|
  puts "| #{r[:repo]} | #{r[:variant]} | #{r[:mode]} | #{r[:files]} | #{r[:offenses]} | #{r[:native_offenses]} | " \
       "#{r[:offense_diffs]} | #{"#{r[:corrected_files]} | #{r[:correction_diffs]} | " if ac}#{r[:diffs]} | " \
       "#{r[:status]} | #{r[:stderr]} | " \
       "#{format('%.1f', r[:up_secs].to_f)} | #{format('%.1f', r[:nat_secs])} |"
end
puts
puts total_diffs.zero? ? 'No diffs.' : "#{total_diffs} diffs."
exit(total_diffs.zero? ? 0 : 1)
