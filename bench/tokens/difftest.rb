# frozen_string_literal: true

# Token-stream differential test: `processed_source.tokens` from upstream
# (rubocop-ast 1.53.0 via RuboCop 1.92.3) against `src/tokens` in
# rubocop-native, file by file.
#
#   ruby bench/tokens/difftest.rb [--ruby 3.4] [--native BIN] [--show N] DIR_OR_FILE...
#
# --ruby picks the target Ruby version and so upstream's lexer: 3.3 and later
# use Prism (`RuboCop::AST::PrismLexer`), earlier versions the Parser gem's
# lexer. Files either side cannot parse are skipped. Prints a summary and the
# first --show differing files with their first differing token.

require 'json'
require 'open3'
require 'optparse'
gem 'rubocop', '1.92.3'
require 'rubocop'

ROOT = File.expand_path('../..', __dir__)
opts = { ruby: 3.4, native: File.join(ROOT, 'target/release/rubocop-native'), show: 10 }
OptionParser.new do |o|
  o.on('--ruby V', Float) { |v| opts[:ruby] = v }
  o.on('--native BIN') { |v| opts[:native] = v }
  o.on('--show N', Integer) { |v| opts[:show] = v }
end.parse!

files = ARGV.flat_map do |a|
  File.directory?(a) ? Dir.glob(File.join(a, '**', '*.{rb,rake,gemspec,ru}')).sort : [a]
end.select { |f| File.file?(f) }

def text_json(text)
  text.dup.force_encoding('UTF-8').valid_encoding? ? text.dup.force_encoding('UTF-8') : { 'hex' => text.unpack1('H*') }
end

def upstream_tokens(path, version)
  ps = RuboCop::AST::ProcessedSource.from_file(path, version)
  return nil unless ps.valid_syntax?

  ps.tokens.map { |t| [t.type.to_s, t.begin_pos, t.end_pos, text_json(t.text)] }
rescue StandardError
  nil
end

native = {}
files.each_slice(500) do |batch|
  env = { 'RUBOCOP_NATIVE_DUMP_TOKENS' => '1', 'RUBOCOP_NATIVE_TOKENS_WHITEQUARK' => opts[:ruby] < 3.3 ? '1' : '0' }
  out, err, st = Open3.capture3(env, opts[:native], *batch)
  abort "native failed: #{err}" unless st.success?
  out.each_line do |l|
    j = JSON.parse(l)
    native[j['path']] = j['tokens']
  end
end

compared = skipped = same = 0
diffs = []
categories = Hash.new(0)
files.each do |f|
  up = upstream_tokens(f, opts[:ruby])
  nat = native[f]
  if up.nil? || nat.nil?
    skipped += 1
    next
  end
  up = JSON.parse(JSON.generate(up))
  compared += 1
  if up == nat
    same += 1
    next
  end
  i = (0...[up.size, nat.size].max).find { |k| up[k] != nat[k] }
  key = "#{up[i]&.first || '(none)'} vs #{nat[i]&.first || '(none)'}#{up[i] && nat[i] && up[i][0] == nat[i][0] ? (up[i][1..2] == nat[i][1..2] ? ' (text)' : ' (range)') : ''}"
  categories[key] += 1
  diffs << [f, i, up[i], nat[i], up[i - 1], key]
end

puts "target Ruby #{opts[:ruby]}: #{compared} files compared, #{same} identical, #{diffs.size} differ, #{skipped} skipped"
categories.sort_by { -_2 }.first(40).each { |k, n| puts "  #{n.to_s.rjust(6)}  #{k}" }
# Up to --show examples, spread over the categories.
shown = Hash.new(0)
diffs.each do |f, i, u, n, prev, key|
  next if shown[key] >= [opts[:show] / [categories.size, 1].max, 1].max

  shown[key] += 1
  puts "#{f}: token #{i}: upstream #{u.inspect} native #{n.inspect} (after #{prev.inspect})"
end
exit(diffs.empty? ? 0 : 1)
