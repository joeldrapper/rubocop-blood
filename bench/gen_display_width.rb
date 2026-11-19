# frozen_string_literal: true

# Regenerates src/cops/util/display_width_table.rs from the installed
# unicode-display_width gem (the version RuboCop 1.92.3 resolves to):
#   LANG=C.UTF-8 ruby bench/gen_display_width.rb
require 'unicode/display_width'

runs = []
prev = nil
(0..0x10FFFF).each do |cp|
  w = (0xD800..0xDFFF).cover?(cp) ? 1 : Unicode::DisplayWidth.of([cp].pack('U'))
  if prev && prev[2] == w && prev[1] == cp - 1
    prev[1] = cp
  else
    prev = [cp, cp, w]
    runs << prev
  end
end
runs.reject! { |r| r[2] == 1 }

out = +"//! Generated from the unicode-display_width #{Unicode::DisplayWidth::VERSION} gem (RuboCop 1.92.3's dependency):\n" \
       "//! `Unicode::DisplayWidth.of(char)` for every code point whose width is not 1,\n" \
       "//! as inclusive `(first, last, width)` runs. Regenerate with bench/gen_display_width.rb.\n\n" \
       "#[rustfmt::skip]\npub static NON_ONE: &[(u32, u32, u8)] = &[\n"
runs.each_slice(4) do |s|
  out << '    ' << s.map { |a, b, w| format('(0x%X, 0x%X, %d)', a, b, w) }.join(', ') << ",\n"
end
out << "];\n"
File.write(File.expand_path('../src/cops/util/display_width_table.rs', __dir__), out)
