# frozen_string_literal: true

# Checks the worker's byte offsets on sources where characters are not bytes:
# CRLF line endings, multi-byte UTF-8, a BOM, and non-UTF-8 magic-comment
# encodings.
#
#   ruby ruby/test_offsets.rb CONFIG.json
#
# For every offense the worker returns, the raw bytes in `b...e` must decode
# (magic-comment encoding -> UTF-8, CRLF -> LF) to the text of the offense's
# range as upstream RuboCop sees it, and applying the offense's edits to the
# raw bytes must give, after the same decoding, what upstream's corrector
# gives on its normalised source. Exits 1 on any mismatch.
require 'json'
require 'open3'
require 'rubocop'
require 'tmpdir'

COPS = %w[
  Style/StringLiterals Layout/TrailingWhitespace Layout/SpaceAroundOperators
  Style/RedundantSelf Layout/EndOfLine Style/AsciiComments Layout/LineLength
  Lint/Syntax Lint/UselessAssignment Style/HashSyntax Layout/ExtraSpacing Style/FrozenStringLiteralComment
].freeze

body = <<~RUBY
  def m(x)
    s = "héllo wörld – ✓ 日本語"
    t = "#{'plain'}"
    a=1+2
    self.foo({ :k => "ü" })
    unused = "x"
    "€" + s
  end
RUBY

CASES = {
  'utf8_multibyte.rb' => body.b,
  'crlf.rb' => body.gsub("\n", "\r\n").b,
  'crlf_ascii.rb' => body.gsub(/[^\x00-\x7f]/, 'x').gsub("\n", "\r\n").b,
  'bom.rb' => "\xEF\xBB\xBF".b + body.b,
  'latin1.rb' => "# encoding: iso-8859-1\n".b + body.gsub(/[^\u0000-\u00ff]/, 'x').encode('ISO-8859-1').b,
  'shift_jis.rb' => "# encoding: shift_jis\n".b + body.gsub(/[^\x00-\x7f日本語]/, 'x').encode('Shift_JIS').b,
  'shift_jis_crlf.rb' => ("# encoding: shift_jis\n" + body.gsub(/[^\x00-\x7f日本語]/, 'x')).encode('Shift_JIS').gsub("\n".encode('Shift_JIS'), "\r\n".encode('Shift_JIS')).b,
  'binary.rb' => "# encoding: binary\n".b + body.b,
  'invalid_utf8.rb' => "x = \"\xff\"\n".b
}.freeze

# Decodes bytes of a file whose encoding is `enc` the way Parser does.
def decode(raw, enc)
  s = raw.dup.force_encoding(enc)
  s = s.encode(Encoding::UTF_8) unless enc == Encoding::BINARY || enc == Encoding::UTF_8
  s.gsub("\r\n", "\n")
end

def apply(src, edits)
  out = src.dup
  edits.sort_by { |b, _e, _r| -b }.each { |b, e, r| out[b...e] = r }
  out
end

config_doc = File.binread(ARGV.fetch(0))
dir = Dir.mktmpdir('rubocop-native-offsets')
failures = 0
checked = 0
skipped = 0

Open3.popen2('ruby', File.join(__dir__, 'worker.rb')) do |win, wout, _thr|
  rpc = lambda do |header, payload = nil|
    header = header.merge('len' => payload.bytesize) if payload
    win.write(JSON.generate(header), "\n")
    win.write(payload) if payload
    win.flush
    JSON.parse(wout.gets)
  end
  JSON.parse(wout.gets)
  rpc.call({ 'op' => 'config', 'seq' => 1, 'config' => 1 }, config_doc)
  rpc.call({ 'op' => 'cops', 'seq' => 2, 'config' => 1, 'set' => 1, 'names' => COPS })
  doc = JSON.parse(config_doc)

  CASES.each do |name, raw|
    path = File.join(dir, name)
    File.binwrite(path, raw)
    resp = rpc.call({ 'op' => 'inspect', 'seq' => 3, 'config' => 1, 'cops' => 1, 'path' => path }, raw)
    abort "#{name}: #{resp['error']}" unless resp['ok']

    # Upstream's view: the same cops in-process, character ranges.
    config = RuboCop::Config.new(RuboCop::ConfigLoader.default_configuration.to_h, doc['loaded_path'])
    ps = RuboCop::ProcessedSource.from_file(path, doc['pinned']['target_ruby_version'])
    ps.config = config
    ps.registry = RuboCop::Cop::Registry.global
    team = RuboCop::Cop::Team.mobilize(COPS.map { |c| RuboCop::Cop::Registry.global.find_by_cop_name(c) }, config,
                                       ignore_disable_comments: true, display_cop_names: false)
    upstream = team.investigate(ps).offenses.sort_by { |o| [o.location.begin_pos, o.cop_name] }
    ours = resp['offenses'].sort_by { |o| [o['b'], o['cop']] }
    if upstream.size != ours.size
      warn "#{name}: #{upstream.size} upstream offenses, #{ours.size} from the worker"
      failures += 1
    end
    norm = ps.parser_error.is_a?(EncodingError) ? '' : ps.buffer.source
    enc = Parser::Source::Buffer.recognize_encoding(raw.dup) || Encoding::UTF_8
    upstream.zip(ours).each do |up, o|
      next unless up && o

      checked += 1
      want = up.location.source rescue '' # rubocop:disable Style/RescueModifier
      got = decode(raw.byteslice(o['b'], o['e'] - o['b']), enc)
      unless want.b == got.b && up.cop_name == o['cop']
        warn "#{name}: #{o['cop']} #{o['b']}...#{o['e']}: got #{got.inspect}, want #{want.inspect} (#{up.cop_name})"
        failures += 1
      end
      next if up.corrections.empty?

      if ![Encoding::UTF_8, Encoding::BINARY].include?(enc) && !o['edits'].all? { |_, _, r| r.ascii_only? }
        # Replacements are UTF-8 text; splicing non-ASCII ones into a source
        # in another encoding is an open issue (see docs/bridge-protocol.md).
        skipped += 1
        next
      end
      want_fix = apply(norm, up.corrections.map { |c| [c.begin_pos, c.end_pos, c.replacement] })
      got_fix = decode(apply(raw, o['edits'].map { |b, e, r| [b, e, r.b] }), enc)
      next if want_fix.b == got_fix.b

      warn "#{name}: #{o['cop']} edits differ:\n  got  #{got_fix.inspect}\n  want #{want_fix.inspect}"
      failures += 1
    end
    puts format('%-18s %2d offenses, cops: %s', name, ours.size, ours.map { |x| x['cop'].split('/').last }.tally.map { |k, v| "#{k}×#{v}" }.join(' '))
  end
  rpc.call({ 'op' => 'shutdown', 'seq' => 9 })
end
puts "#{checked} offenses checked, #{failures} failures, #{skipped} edit checks skipped"
exit(failures.zero? ? 0 : 1)
