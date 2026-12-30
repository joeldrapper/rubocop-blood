# frozen_string_literal: true

# Fixture for the formatter differential test in src/formatter/mod_tests.blood
# (`UPSTREAM_FORMATTERS=$PWD blood test src/formatter/mod_tests.blood`):
#
#   ruby ruby/formatter_fixture.rb DIR
#
# Writes a small project into DIR whose offenses exercise the formatters
# (multi-byte characters, tabs, multi-line ranges, blank source lines, CRLF,
# BOM, Latin-1, binary, invalid UTF-8, global offenses, backquotes, files
# without offenses, a subdirectory), and prints as JSON what the `offenses`
# formatter needs about every cop: nil when not correctable, else whether
# its autocorrect is safe, as OffenseCountFormatter#cop_information decides.
require 'fileutils'
require 'json'
require 'rubocop'

dir = ARGV.fetch(0)
FileUtils.mkdir_p(File.join(dir, 'lib/deep'))

FILES = {
  '.rubocop.yml' => <<~YAML,
    AllCops:
      NewCops: disable
      SuggestExtensions: false
    Style/AsciiComments:
      Enabled: true
    Metrics/MethodLength:
      Max: 2
    Layout/ExtraSpacing:
      Severity: info
    Style/RedundantReturn:
      Severity: error
  YAML
  'clean.rb' => "# frozen_string_literal: true\n\nputs 'ok'\n",
  'utf8.rb' => "x = \"héllo – ✓ 日本語\"   \n# é comment\ny = \"日本\" + \"\\t\"\n\tz = \"a\"\n",
  'tabs.rb' => "\tx = \"日本\"\t; y = \"a\"\n",
  'multiline.rb' => <<~RUBY,
    # frozen_string_literal: true

    def long_method
      a = 1
      b = 2
      c = 3
      a + b + c
    end

    foo(1,
        2) {
      bar
    }
  RUBY
  'blank_line.rb' => "# frozen_string_literal: true\n\nputs 1\n   \nputs 2\n",
  'crlf.rb' => "x = 'a'\r\nputs  x\r\n",
  'bom.rb' => "\xEF\xBB\xBFx = \"é\"\n",
  'latin1.rb' => "# encoding: iso-8859-1\nx = \"\xE9t\xE9\"\n".b,
  # (A byte that isn't UTF-8 in a message or edit crashes upstream's JSON.)
  'binary.rb' => "# encoding: binary\nx = \"\xC3\xA9 \t\"\n".b,
  'invalid.rb' => "x = \"\xFF\"\n".b,
  'BadName.rb' => "# frozen_string_literal: true\n\nputs 1\n",
  'lib/deep/thing.rb' => "class Thing\n  def m\n    return  1\n  end\nend\n",
  'severities.rb' => "# frozen_string_literal: true\n\ndef m(a)\n  eval('1')\n  x = 1\nend\n",
  'syntax.rb' => "x = (1\n",
  'suppressed.rb' => "x = \"a\" # rubocop:disable Style/StringLiterals -- because\nputs x\n"
}.freeze

FILES.each { |name, content| File.binwrite(File.join(dir, name), content) }

registry = RuboCop::Cop::Registry.global
info = registry.cops.to_h do |klass|
  cop = klass.new
  [klass.cop_name, cop.correctable? ? cop.safe_autocorrect? : nil]
end
puts JSON.generate(info)
