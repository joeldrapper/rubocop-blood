# frozen_string_literal: true

# Runs upstream RuboCop over one generated suite, the way the harness will
# (from the suite root, JSON formatter, parallel), and checks each corpus file
# against what its spec asserts: the number of offenses and, for each
# expect_offense annotation, its line, column, caret length and message.
#
# Writes OUT/SUITE.upstream.json (raw rubocop output), rewrites
# OUT/SUITE.manifest.jsonl with a `status` ("match" or "mismatch") and a
# `mismatch` detail on each entry, and writes OUT/SUITE.validation.json.
#
# Usage: ruby validate.rb SUITE OUT_ROOT [--no-run]
#   --no-run  reuse OUT/SUITE.upstream.json from a previous run
# Env: RUBOCOP (default "rubocop _1.92.3_"), PARALLEL_PROCESSOR_COUNT.

require 'json'
require 'open3'
require 'shellwords'
require 'fileutils'

suite, out_root, *opts = ARGV
abort 'usage: validate.rb SUITE OUT_ROOT [--no-run]' unless out_root

suite_root = File.join(out_root, suite)
manifest_path = File.join(out_root, "#{suite}.manifest.jsonl")
upstream_path = File.join(out_root, "#{suite}.upstream.json")
stderr_path = File.join(out_root, "#{suite}.upstream.stderr")

unless opts.include?('--no-run')
  # --parallel needs the result cache; give it a fresh root of its own.
  cache_root = File.join(out_root, ".cache-#{suite}")
  FileUtils.rm_rf(cache_root)
  cmd = Shellwords.split(ENV.fetch('RUBOCOP', 'rubocop _1.92.3_')) +
        ['--format', 'json', '--parallel', '--cache-root', cache_root]
  started = Time.now
  out, err, status = Open3.capture3(*cmd, chdir: suite_root)
  File.write(upstream_path, out)
  File.write(stderr_path, err)
  FileUtils.rm_rf(cache_root)
  warn format('%<suite>s: rubocop exit %<code>d in %<secs>.1fs', suite: suite,
                                                                code: status.exitstatus,
                                                                secs: Time.now - started)
end

upstream = JSON.parse(File.read(upstream_path))
by_path = upstream['files'].to_h { |f| [f['path'], f['offenses']] }

# "An error occurred while Foo/Bar cop was inspecting /abs/path:3:4."
crashed = Hash.new { |h, k| h[k] = [] }
File.foreach(stderr_path) do |line|
  next unless (m = line.match(/An error occurred while (\S+) cop was inspecting (\S+?):\d+:\d+\./))

  crashed[m[2].delete_prefix("#{File.realpath(suite_root)}/")] << m[1]
end

def caret_length(offense, lines)
  loc = offense['location']
  return loc['length'] if loc['start_line'] == loc['last_line']

  line = lines[loc['start_line'] - 1].to_s.chomp
  line.length - (loc['start_column'] - 1)
end

def annotation(offense, lines)
  loc = offense['location']
  { 'line' => loc['start_line'], 'column' => loc['start_column'] - 1,
    'length' => caret_length(offense, lines), 'message' => offense['message'] }
end

def same?(exp, act)
  return false unless exp['line'] == act['line'] && exp['column'] == act['column'] &&
                      exp['length'] == act['length']

  exp['abbrev'] ? act['message'].start_with?(exp['message']) : exp['message'] == act['message']
end

# Pairs expected with actual annotations; returns [missing, unexpected].
def diff(expected, actual)
  left = actual.dup
  missing = expected.reject do |exp|
    i = left.index { |act| same?(exp, act) }
    left.delete_at(i) if i
  end
  [missing, left]
end

def classify(missing, unexpected)
  return 'count' if missing.size != unexpected.size

  pairs = missing.zip(unexpected)
  return 'message' if pairs.all? do |e, a|
    e['line'] == a['line'] && e['column'] == a['column'] && e['length'] == a['length']
  end
  return 'position' if pairs.all? { |e, a| e['message'] == a['message'] || e['abbrev'] }

  'position_and_message'
end

entries = File.foreach(manifest_path).map { |l| JSON.parse(l) }
entries.each do |entry|
  entry.delete('status')
  entry.delete('mismatch')
  path = entry['path']
  offenses = by_path[path]
  if offenses.nil?
    entry['status'] = 'mismatch'
    entry['mismatch'] = { 'reason' => 'not_inspected' }
    next
  end
  if crashed.key?(path)
    entry['status'] = 'mismatch'
    entry['mismatch'] = { 'reason' => 'cop_error', 'cops' => crashed[path].uniq }
    next
  end
  lines = File.binread(File.join(suite_root, path)).force_encoding('UTF-8').scrub.lines
  own, foreign = offenses.partition { |o| o['cop_name'] == entry['cop'] }
  actual = own.map { |o| annotation(o, lines) }
  expected = entry['expected']
  if expected.any? { |e| e['global'] }
    ok = actual.size == expected.size &&
         expected.zip(actual).all? { |e, a| e['message'].empty? || e['message'] == a['message'] }
    missing, unexpected = ok ? [[], []] : [expected, actual]
  else
    missing, unexpected = diff(expected, actual)
  end
  if missing.empty? && unexpected.empty? && foreign.empty?
    entry['status'] = 'match'
  else
    reason = if missing.empty? && unexpected.empty?
               'foreign_offenses'
             else
               classify(missing, unexpected)
             end
    entry['status'] = 'mismatch'
    entry['mismatch'] = {
      'reason' => reason,
      'missing' => missing.empty? ? nil : missing,
      'unexpected' => unexpected.empty? ? nil : unexpected,
      'foreign' => foreign.empty? ? nil : foreign.map { |o| "#{o['cop_name']}: #{o['message']}" }.uniq
    }.compact
  end
end

File.open(manifest_path, 'w') { |f| entries.each { |e| f.puts(JSON.generate(e)) } }

matched = entries.count { |e| e['status'] == 'match' }
mismatched = entries.reject { |e| e['status'] == 'match' }
rate = ->(list) { list.empty? ? nil : (100.0 * list.count { |e| e['status'] == 'match' } / list.size).round(2) }
flag_rates = entries.flat_map { |e| e['flags'] }.uniq.sort.to_h do |flag|
  with = entries.select { |e| e['flags'].include?(flag) }
  [flag, { 'examples' => with.size, 'match_pct' => rate.call(with) }]
end
by_cop = entries.group_by { |e| e['cop'] }.to_h do |cop, list|
  [cop, { 'examples' => list.size, 'mismatches' => list.count { |e| e['status'] != 'match' } }]
end
summary = {
  'suite' => suite,
  'examples' => entries.size,
  'matched' => matched,
  'match_pct' => rate.call(entries),
  'match_pct_unflagged' => rate.call(entries.select { |e| e['flags'].empty? }),
  'expect_offense_match_pct' => rate.call(entries.select { |e| e['kind'] == 'offense' }),
  'expect_no_offenses_match_pct' => rate.call(entries.select { |e| e['kind'] == 'no_offenses' }),
  'offense_annotations' => entries.sum { |e| e['expected'].size },
  'mismatch_reasons' => mismatched.map { |e| e['mismatch']['reason'] }.tally.sort_by { |_k, v| -v }.to_h,
  'mismatches_matching_inprocess' => mismatched.count do |e|
    e['inprocess_offenses'] && e.dig('mismatch', 'reason') != 'not_inspected' &&
      e['inprocess_offenses'].size == e['expected'].size
  end,
  'cops' => by_cop.size,
  'cops_all_match' => by_cop.count { |_c, v| v['mismatches'].zero? },
  'flags' => flag_rates,
  'cops_with_most_mismatches' => by_cop.select { |_c, v| v['mismatches'].positive? }
                                       .sort_by { |c, v| [-v['mismatches'], c] }.first(40).to_h
}
File.write(File.join(out_root, "#{suite}.validation.json"), "#{JSON.pretty_generate(summary)}\n")
puts JSON.pretty_generate(summary.slice('suite', 'examples', 'matched', 'match_pct', 'match_pct_unflagged',
                                        'mismatch_reasons', 'cops', 'cops_all_match'))
