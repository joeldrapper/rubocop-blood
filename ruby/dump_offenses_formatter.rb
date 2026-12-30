# frozen_string_literal: true

# A RuboCop formatter that dumps exactly what formatters are given, for the
# formatter differential test in src/formatter/mod_tests.blood:
#
#   rubocop -r ./ruby/dump_offenses_formatter.rb -f RuboCopNative::DumpFormatter
#
# Prints JSON: for every file, the source buffers its offenses are located
# in (with autocorrect, each iteration's offenses refer to the source that
# iteration inspected) and every offense with its status and its exact
# line/column positions.
require 'json'

module RuboCopNative
  class DumpFormatter < RuboCop::Formatter::BaseFormatter
    def started(_target_files)
      @files = []
    end

    def file_finished(file, offenses)
      original = original_source(file)
      buffers = []
      list = offenses.map do |o|
        loc = o.location
        global = !loc.is_a?(Parser::Source::Range)
        buffer = loc.source_buffer unless global
        index = (buffers.index { |b| b.equal?(buffer) } || (buffers << buffer).size - 1) unless global
        {
          cop: o.cop_name, severity: o.severity.name, message: o.message,
          corrected: o.corrected?, corrected_with_todo: o.corrected_with_todo?,
          correctable: o.status != :unsupported, disabled: o.disabled?, justification: o.justification,
          safe: o.correction_safe, global: global, buffer: index,
          begin: global ? nil : [loc.line, loc.column], end: global ? nil : [loc.last_line, loc.last_column],
          edits: global ? [] : edits(o, buffer)
        }
      end
      @files << {
        path: file,
        buffers: buffers.map do |b|
          { source: b.source.b.bytes, binary: b.source.encoding == Encoding::BINARY, original: b.source == original }
        end,
        offenses: list
      }
    end

    def finished(_inspected_files)
      output.write(JSON.generate(@files))
    end

    private

    def original_source(file)
      # Autocorrect has rewritten the file by now: read the pristine copy.
      pristine = ENV.fetch('PRISTINE_DIR', Dir.pwd)
      path = File.join(pristine, RuboCop::PathUtil.relative_path(file, Dir.pwd))
      RuboCop::ProcessedSource.from_file(path, 2.7).buffer.source
    rescue StandardError
      nil
    end

    def edits(offense, buffer)
      offense.corrections.map do |c|
        r = Parser::Source::Range.new(buffer, c.begin_pos, c.end_pos)
        [[r.line, r.column], [r.last_line, r.last_column], c.replacement]
      end
    end
  end
end
