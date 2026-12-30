# frozen_string_literal: true

# Upstream's view of source positions, for the differential test in
# src/source_tests.blood
# (`RN_UPSTREAM_POSITIONS=1 blood test src/source_tests.blood`):
#
#   ruby ruby/test_source_positions.rb DIR
#
# Writes tricky files (encodings, BOM, CRLF, lone CR, invalid bytes) into DIR
# and prints, as JSON, what RuboCop's ProcessedSource / Parser buffer makes
# of each: the encoding error message, the source lines (as bytes), and for
# every character the raw byte offset it starts at with its 1-based line and
# 0-based column.
require 'json'
require 'rubocop'

dir = ARGV.fetch(0)

utf8_body = "x = \"héllo – ✓ 日本語 😀 e\u0301\"   \n# é comment\ny = \"日本\" + \"\\t\"\n\tz = \"a\"\n"
jp = "x = '日本語 表 ｱｲｳ ①'\n# 漢字のコメント\ny = 1\n"

def enc(str, name)
  str.encode(name).b
end

CASES = {
  'utf8.rb' => utf8_body.b,
  'utf8_noeol.rb' => 'x = "é"'.b,
  'empty.rb' => ''.b,
  'only_newline.rb' => "\n".b,
  'crlf.rb' => utf8_body.gsub("\n", "\r\n").b,
  'crlf_mixed.rb' => "a = 1\r\nb = 2\nc = \"\r\"\r\r\nd\r".b,
  'lone_cr.rb' => "x = \"a\"\ry = \"é\"\r".b,
  'bom.rb' => "\xEF\xBB\xBF".b + utf8_body.b,
  'bom_crlf.rb' => "\xEF\xBB\xBF".b + utf8_body.gsub("\n", "\r\n").b,
  'magic_utf8.rb' => "# encoding: utf-8\n#{utf8_body}".b,
  'emacs_dos.rb' => "# -*- coding: utf-8-dos -*-\r\n#{utf8_body}".b,
  'latin1.rb' => enc("# encoding: iso-8859-1\nx = 'é ü ß \u0085 \u00a0 ÿ'\r\n# ©\n", 'ISO-8859-1'),
  'latin9.rb' => enc("# coding: ISO-8859-15\nx = '€ œ é'\n", 'ISO-8859-15'),
  'cp1252.rb' => enc("# encoding: windows-1252\nx = '€ „quoted“ é'\n", 'Windows-1252'),
  'cp1251.rb' => enc("# encoding: cp1251\nx = 'Привет'\n", 'Windows-1251'),
  'koi8r.rb' => enc("# encoding: koi8-r\nx = 'Привет'\n", 'KOI8-R'),
  'ascii.rb' => "# encoding: us-ascii\nx = 'plain'\n".b,
  'sjis.rb' => enc("# -*- coding: shift_jis -*-\n#{jp.delete('①')}", 'Shift_JIS'),
  'sjis_shebang_crlf.rb' => enc("#!/usr/bin/env ruby\r\n# encoding: Shift_JIS\r\n#{jp.delete('①').gsub("\n", "\r\n")}", 'Shift_JIS'),
  'cp932.rb' => enc("# encoding: Windows-31J\n#{jp}", 'Windows-31J'),
  'sjis_alias.rb' => enc("# encoding: sjis\n#{jp}", 'Windows-31J'),
  'eucjp.rb' => enc("# encoding: euc-jp\n#{jp.delete('①')}# 丂\n", "EUC-JP"),
  'eucjp_3byte.rb' => "# encoding: euc-jp\nx = '\x8F\xB0\xA1 \x8E\xB1'\n".b,
  'binary.rb' => "# encoding: binary\n".b + utf8_body.b + "z = \"\xff\xfe\"\n".b,
  'binary_ascii8bit.rb' => "# encoding: ASCII-8BIT\nx = '\xC3\xA9'\n".b,
  'shebang_binary.rb' => "#!ruby\n# coding: binary\nx = '\xff'\n".b,
  'second_line_noeol.rb' => "#!ruby\n# encoding: iso-8859-1".b,
  'vim.rb' => "# vim: set fileencoding=iso-8859-1 :\nx = 'é'\n".b,
  'magic_line3.rb' => "\n# encoding: iso-8859-1\nx = 'é'\n".b,
  'tabs.rb' => "\tx = \"日本\"\t; y = \"a\"\n".b,
  'invalid_utf8.rb' => "x = \"\xff\"\n".b,
  'invalid_magic_utf8.rb' => "# encoding: utf-8\nx = \"\xC3\"\n".b,
  'unknown_encoding.rb' => "# encoding: nope\nx = 1\n".b,
  'latin1_name.rb' => "# encoding: latin1\nx = 1\n".b,
  'sjis_invalid.rb' => "# encoding: shift_jis\nx = \"\x81\x20\"\n".b,
  'sjis_incomplete.rb' => "# encoding: shift_jis\nx = 1 \x81".b,
  'cp1252_undefined.rb' => "# encoding: windows-1252\nx = \"\x81\"\n".b,
  'ascii_high.rb' => "# encoding: us-ascii\nx = \"\xC3\xA9\"\n".b,
  'eucjp_invalid.rb' => "# encoding: euc-jp\nx = \"\xA1\"\n".b,
  'no_converter.rb' => "# encoding: ibm864\nx = \"\xff\"\n".b,
  'no_converter_ascii.rb' => "# encoding: ibm864\nx = 1\n".b
}.freeze

result = CASES.map do |name, raw|
  path = File.join(dir, name)
  File.binwrite(path, raw)
  ps = RuboCop::ProcessedSource.from_file(path, 2.7)
  entry = { 'name' => name }
  if ps.parser_error.is_a?(EncodingError) || ps.parser_error.is_a?(Parser::UnknownEncodingInMagicComment)
    entry['error'] = ps.parser_error.message
    next entry
  end

  buf = ps.buffer
  src = buf.source
  encoding = Parser::Source::Buffer.recognize_encoding(raw.dup) || Encoding::UTF_8
  raw_chars = raw.dup.force_encoding(encoding).each_char.to_a
  positions = []
  j = 0
  byte = 0
  src.each_char.with_index do |ch, ci|
    positions << [byte, *buf.decompose_position(ci)]
    count = ch == "\n" && raw_chars[j] == "\r" && raw_chars[j + 1] == "\n" ? 2 : 1
    count.times do
      byte += raw_chars[j].bytesize
      j += 1
    end
  end
  positions << [byte, *buf.decompose_position(src.length)]
  raise "#{name}: walked #{byte} of #{raw.bytesize} bytes" unless byte == raw.bytesize

  entry['encoding'] = encoding.name
  entry['lines'] = buf.source_lines.map { |l| l.b.bytes }
  entry['positions'] = positions
  entry
end
puts JSON.generate(result)
