# frozen_string_literal: true

# Runs one suite's cop specs under real rspec-core, with RuboCop's
# ExpectOffense helpers wrapped so that every call records what the example
# exercises: the plain source (annotations stripped by RuboCop's own
# AnnotatedSource), the expected offenses, the cop under test, the config the
# cop was built with (as a diff against the default configuration), the
# target Ruby/Rails version, parser engine, file name, gem versions, stubs in
# effect, and the expected correction. Each wrapped helper still runs, so the
# record also says whether the example passed in process.
#
# Because the specs run for real, `let(:cop_config)`, `let(:config)`,
# `let(:other_cops)`, `:ruby27`-style metadata, context overrides, shared
# examples and interpolated heredocs are evaluated exactly as in the suite.
#
# Usage: ruby capture.rb SUITE SRC_DIR OUT.jsonl SPEC_FILE...
# Run from any directory; it chdirs into SRC_DIR like `rspec` would.

require 'json'
require 'base64'

suite, src_dir, out_path, *spec_files = ARGV
abort 'usage: capture.rb SUITE SRC_DIR OUT.jsonl SPEC_FILE...' if spec_files.empty?

SRC_DIR = File.realpath(src_dir)
OUT_PATH = File.expand_path(out_path)
SUITE = suite
HERE = __dir__

ENV.delete('PARSER_ENGINE')
ENV['NO_COVERAGE'] = '1'
Dir.chdir(SRC_DIR)
# The suite's own lib/ goes first, as under `bundle exec rspec` in its checkout
# (identical to the pinned gem's lib/). Plugins are also activated as gems so
# that CopHelper's plugin integration finds them in Gem.loaded_specs.
gem SUITE unless SUITE == 'rubocop'
$LOAD_PATH.unshift(File.join(SRC_DIR, 'lib'), File.join(SRC_DIR, 'spec'))

require 'rspec/core'

module SpecCorpus
  CONFIG_STUBS = %i[gem_versions_in_target path_sourced_gems_in_target].freeze
  META_FLAGS = %i[isolated_environment restore_registry restore_configuration
                  isolated_bundler lsp mock_obsoletion].freeze

  @buffers = Hash.new { |h, k| h[k] = [] }
  @current = nil
  @depth = 0
  @defaults = nil
  @stats = Hash.new(0)

  class << self
    attr_reader :stats
    attr_accessor :current, :depth

    def out
      @out ||= File.open(OUT_PATH, 'w')
    end

    # A JSON-safe, type-preserving encoding for config values and sources.
    def enc(value)
      case value
      when Hash
        value.each_with_object({}) do |(k, v), h|
          h[k.is_a?(String) ? k : "$sym:#{k}"] = enc(v)
        end
      when Array then value.map { |v| enc(v) }
      when Symbol then { '$sym' => value.to_s }
      when Regexp then { '$re' => value.source, 'opts' => value.options }
      when String then enc_string(value)
      when Integer, Float, true, false, nil then value
      else { '$unsupported' => value.class.name, 'inspect' => value.inspect[0, 200] }
      end
    end

    def enc_string(str)
      if str.encoding == Encoding::UTF_8 && str.valid_encoding?
        str
      elsif str.encoding.ascii_compatible? && str.ascii_only?
        str.dup.force_encoding(Encoding::UTF_8)
      else
        { '$b64' => Base64.strict_encode64(str.b), 'encoding' => str.encoding.name }
      end
    end

    def defaults
      @defaults ||= Marshal.load(Marshal.dump(RuboCop::ConfigLoader.default_configuration.to_h))
    end

    def call_site
      in_spec = caller_locations.select do |l|
        l.path.start_with?("#{SRC_DIR}/spec/") && !l.path.end_with?('spec_helper.rb')
      end
      loc = in_spec.find { |l| l.path.end_with?('_spec.rb') } || in_spec.first
      loc && "#{loc.path.delete_prefix("#{SRC_DIR}/")}:#{loc.lineno}"
    end

    def new_record(ctx, kind, **fields)
      ex = RSpec.current_example
      buf = @buffers[ex.id]
      {
        'suite' => SUITE,
        'spec' => ex.metadata[:file_path].delete_prefix('./'),
        'example_id' => ex.id.delete_prefix('./'),
        'example_line' => ex.metadata[:line_number],
        'description' => ex.full_description,
        'call_site' => call_site,
        'seq' => buf.size,
        'kind' => kind.to_s,
        'cwd' => Dir.pwd == SRC_DIR ? nil : 'changed',
        'meta' => META_FLAGS.select { |f| ex.metadata[f] }.map(&:to_s)
      }.merge(fields).tap { |rec| buf << rec }
    end

    def file_arg(file)
      return [nil, nil] if file.nil?
      return [nil, 'io_file'] if file.respond_to?(:write)

      file = file.to_s
      return [file, nil] unless file.start_with?('/')

      [SRC_DIR, Dir.pwd].each do |root|
        return [file.delete_prefix("#{root}/"), nil] if file.start_with?("#{root}/")
      end
      [file.delete_prefix('/'), 'absolute_path']
    end

    def parse_annotation(line, text)
      m = text.match(/\A(?<indent>\s*)(?<carets>\^\{\}|\^+) ?(?<msg>.*?)\n?\z/m)
      msg = m[:msg]
      abbrev = msg.end_with?('[...]')
      {
        'line' => line,
        'column' => m[:indent].size,
        'length' => m[:carets] == '^{}' ? 0 : m[:carets].size,
        'message' => abbrev ? msg.delete_suffix('[...]') : msg,
        'abbrev' => abbrev
      }
    end

    # Wraps one helper call: records, runs the original, notes the outcome.
    def record(ctx, kind, source:, file:, chomp: false, severity: nil, replacements: {})
      expected = []
      plain = source
      if kind == :offense
        annotated = RuboCop::RSpec::ExpectOffense::AnnotatedSource
                    .parse(ctx.format_offense(source, **replacements))
        plain = annotated.plain_source
        plain = plain.chomp if chomp
        expected = annotated.send(:annotations).map { |l, t| parse_annotation(l, t) }
      end
      rel, file_flag = file_arg(file)
      rec = new_record(ctx, kind, 'source' => enc_string(plain), 'expected' => expected,
                                  'file' => rel, 'file_flag' => file_flag,
                                  'severity' => severity&.to_s)
      run(ctx, rec) { yield }
    end

    def run(ctx, rec)
      self.current = rec
      self.depth += 1
      begin
        result = yield
        rec['inprocess'] = 'pass'
        result
      rescue RSpec::Expectations::ExpectationNotMetError => e
        rec['inprocess'] = 'fail'
        rec['inprocess_error'] = e.message[0, 2000]
        nil
      rescue Exception => e # rubocop:disable Lint/RescueException
        rec['inprocess'] = 'error'
        rec['inprocess_error'] = "#{e.class}: #{e.message}"[0, 2000]
        raise
      ensure
        self.depth -= 1
        finalize(ctx, rec)
        self.current = nil
      end
    end

    def finalize(ctx, rec)
      cop = rec.delete(:cop_obj) || (ctx.respond_to?(:cop) ? (ctx.cop rescue nil) : nil)
      rec['stubs'] = stubs
      return rec['cop'] = nil unless cop.is_a?(RuboCop::Cop::Base)

      name = cop.class.badge.to_s
      rec['cop'] = name
      rec['registered'] = RuboCop::Cop::Registry.global.find_by_cop_name(name) == cop.class
      config_info(cop, rec)
    rescue StandardError => e
      rec['finalize_error'] = "#{e.class}: #{e.message}"
    end

    def section_diff(actual, default)
      actual ||= {}
      default ||= {}
      diff = actual.reject { |k, v| default.key?(k) && default[k] == v }
      [diff, default.keys - actual.keys]
    end

    def config_info(cop, rec)
      cfg = cop.config
      hash = cfg.to_h
      name = rec['cop']
      cop_diff, missing = section_diff(hash[name], defaults[name])
      all_cops_diff, = section_diff(hash['AllCops'], defaults['AllCops'])
      others_missing = {}
      others = hash.except(name, 'AllCops').to_h do |key, section|
        next [key, section] unless section.is_a?(Hash)

        diff, other_missing = section_diff(section, defaults[key])
        diff['Enabled'] = section['Enabled'] if section.key?('Enabled')
        others_missing[key] = other_missing unless other_missing.empty?
        [key, diff]
      end
      rec['config'] = enc('cop' => cop_diff, 'all_cops' => all_cops_diff, 'others' => others)
      rec['others_missing_keys'] = others_missing unless others_missing.empty?
      rec['cop_missing_keys'] = missing unless missing.empty?
      rec['gem_versions'] = (cfg.gem_versions_in_target || {}).to_h { |k, v| [k, v.to_s] } rescue nil
      rec['path_sourced_gems'] = cfg.path_sourced_gems_in_target rescue nil
      opts = (cop.instance_variable_get(:@options) || {}).except(:autocorrect)
      rec['cop_options'] = enc(opts) unless opts.empty?
    end

    def stubs
      space = RSpec::Mocks.space
      list = []
      space.proxies.each_value do |proxy|
        obj = proxy.instance_variable_get(:@object)
        (proxy.instance_variable_get(:@method_doubles) || {}).each_key do |meth|
          next if obj.is_a?(RuboCop::Config) && CONFIG_STUBS.include?(meth)

          owner = obj.is_a?(Module) ? obj.name.to_s : obj.class.name.to_s
          list << "#{owner}##{meth}"
        end
      end
      space.any_instance_recorders.each_value do |recorder|
        klass = recorder.instance_variable_get(:@klass)
        list << "#{klass}#any_instance"
      end
      (space.instance_variable_get(:@constant_mutators) || []).each do |m|
        list << "const:#{m.full_constant_name}" if m.respond_to?(:full_constant_name)
      end
      list.uniq.sort
    rescue StandardError => e
      ["stubs_error:#{e.class}"]
    end

    def last_record
      ex = RSpec.current_example
      @buffers[ex.id].reverse.find { |r| %w[offense correction_source].include?(r['kind']) }
    end

    def correction(ctx, correction, loop, source)
      rec =
        if source
          plain = RuboCop::RSpec::ExpectOffense::AnnotatedSource.parse(source).plain_source
          new_record(ctx, :correction_source, 'source' => enc_string(plain), 'expected' => nil,
                                              'file' => nil)
        else
          last_record
        end
      return yield unless rec

      rec['correction'] = enc_string(correction)
      rec['correction_loop'] = loop
      self.current = rec if source
      begin
        yield
        rec['correction_inprocess'] = 'pass'
      rescue RSpec::Expectations::ExpectationNotMetError => e
        rec['correction_inprocess'] = 'fail'
        rec['correction_error'] = e.message[0, 1000]
      rescue Exception => e # rubocop:disable Lint/RescueException
        rec['correction_inprocess'] = 'error'
        rec['correction_error'] = "#{e.class}: #{e.message}"[0, 1000]
        raise
      ensure
        if source
          finalize(ctx, rec)
          self.current = nil
        end
      end
    end

    def no_corrections(_ctx)
      rec = last_record
      rec['no_corrections'] = true if rec
      begin
        yield
      rescue RSpec::Expectations::ExpectationNotMetError => e
        rec['correction_inprocess'] = 'fail' if rec
        rec['correction_error'] = e.message[0, 1000] if rec
      end
    end

    # Called from the _investigate hook for the first investigation of a record.
    def investigated(cop, processed_source, offenses)
      rec = current
      return unless rec && !rec.key?('parse')

      rec[:cop_obj] = cop
      rec['parse'] = {
        'ruby_version' => processed_source.ruby_version,
        'parser_engine' => processed_source.parser_engine.to_s,
        'path' => processed_source.path
      }
      rec['inprocess_offenses'] = offenses.map do |o|
        { 'line' => o.line, 'column' => o.column, 'length' => o.column_length,
          'message' => enc_string(o.message), 'cop' => o.cop_name }
      end
    end

    def example_finished(notification)
      ex = notification.example
      @stats['examples'] += 1
      @stats["status_#{ex.execution_result.status}"] += 1
      recs = @buffers.delete(ex.id) || []
      @stats['examples_with_records'] += 1 unless recs.empty?
      recs.each do |rec|
        rec.delete(:cop_obj)
        rec['example_status'] = ex.execution_result.status.to_s
        rec['pending'] = true if ex.metadata[:pending] || ex.execution_result.pending_message
        if ex.execution_result.exception
          rec['example_error'] = ex.execution_result.exception.message.to_s[0, 500]
        end
        @stats["kind_#{rec['kind']}"] += 1
        out.puts(JSON.generate(rec))
      end
      out.flush
    end
  end

  # Prepended to RuboCop::RSpec::ExpectOffense.
  module ExpectHooks
    def expect_offense(source, file = nil, severity: nil, chomp: false, **replacements)
      return super if SpecCorpus.depth.positive?

      SpecCorpus.record(self, :offense, source: source, file: file, chomp: chomp,
                                        severity: severity, replacements: replacements) { super }
    end

    def expect_no_offenses(source, file = nil)
      return super if SpecCorpus.depth.positive?

      SpecCorpus.record(self, :no_offenses, source: source, file: file) { super }
    end

    def expect_correction(correction, loop: true, source: nil)
      SpecCorpus.correction(self, correction, loop, source) { super }
    end

    def expect_no_corrections
      SpecCorpus.no_corrections(self) { super }
    end
  end

  # Prepended to rubocop-rspec's spec-support ExpectOffense, when present.
  module GlobalHooks
    def expect_global_offense(source, file = nil, message = '')
      rel, flag = SpecCorpus.file_arg(file)
      rec = SpecCorpus.new_record(self, :global_offense,
                                  'source' => SpecCorpus.enc_string(source),
                                  'expected' => [{ 'global' => true, 'message' => message }],
                                  'file' => rel, 'file_flag' => flag)
      SpecCorpus.run(self, rec) { super }
    end

    def expect_no_global_offenses(source, file = nil)
      rel, flag = SpecCorpus.file_arg(file)
      rec = SpecCorpus.new_record(self, :no_offenses, 'source' => SpecCorpus.enc_string(source),
                                                      'expected' => [], 'file' => rel,
                                                      'file_flag' => flag)
      SpecCorpus.run(self, rec) { super }
    end
  end

  # Prepended to RuboCop::Config: notes which other cops the cop under test
  # looks up while a record is open, and whether they counted as enabled. In a
  # spec's config, a cop it does not mention is enabled (no DisabledByDefault),
  # which the generated config has to reproduce.
  module ConfigHooks
    def for_cop(cop)
      result = super
      rec = SpecCorpus.current
      if rec && result.is_a?(Hash)
        name = cop.respond_to?(:cop_name) ? cop.cop_name : cop.to_s
        (rec['queried_cops'] ||= {})[name] = result['Enabled'] ? true : false
      end
      result
    end
  end

  # Prepended to CopHelper.
  module CopHelperHooks
    def _investigate(cop, processed_source)
      offenses = super
      SpecCorpus.investigated(cop, processed_source, offenses)
      offenses
    end

    # Bare inspect_source/autocorrect_source calls assert through ordinary
    # RSpec matchers, so there is no annotation to read. They are recorded with
    # the source and, later, the in-process offenses (and corrected source),
    # which the generator uses as the expectation when the example passed.
    def inspect_source(source, file = nil)
      return super if SpecCorpus.depth.positive?

      rel, flag = SpecCorpus.file_arg(file)
      rec = SpecCorpus.new_record(self, :inspect_source, 'source' => SpecCorpus.enc_string(source),
                                                         'expected' => nil, 'file' => rel,
                                                         'file_flag' => flag)
      SpecCorpus.run(self, rec) { super }
    end

    def autocorrect_source(source, file = nil)
      return super if SpecCorpus.depth.positive?

      rel, flag = SpecCorpus.file_arg(file)
      rec = SpecCorpus.new_record(self, :autocorrect_source,
                                  'source' => SpecCorpus.enc_string(source), 'expected' => nil,
                                  'file' => rel, 'file_flag' => flag)
      SpecCorpus.run(self, rec) do
        super.tap { |corrected| rec['correction'] = SpecCorpus.enc_string(corrected.to_s) }
      end
    end
  end
end

helper = if SUITE == 'rubocop'
           File.join(HERE, 'rubocop_spec_helper.rb')
         else
           File.join(SRC_DIR, 'spec', 'spec_helper.rb')
         end
require helper

RuboCop::RSpec::ExpectOffense.prepend(SpecCorpus::ExpectHooks)
CopHelper.prepend(SpecCorpus::CopHelperHooks)
RuboCop::Config.prepend(SpecCorpus::ConfigHooks)
if defined?(ExpectOffense) && ExpectOffense.method_defined?(:expect_global_offense)
  ExpectOffense.prepend(SpecCorpus::GlobalHooks)
end
RSpec.configure { |c| c.order = :defined }

# `-O /dev/null` keeps the source tree's .rspec (`--require spec_helper`) out.
options = RSpec::Core::ConfigurationOptions.new(
  ['-O', File::NULL, '--order', 'defined', '--no-color', '--format', 'progress', *spec_files]
)
runner = RSpec::Core::Runner.new(options)
status = File.open("#{OUT_PATH}.rspec.log", 'w') do |log|
  runner.setup(log, log)
  RSpec.configuration.reporter.register_listener(SpecCorpus, :example_finished)
  runner.run_specs(RSpec.world.ordered_example_groups)
end
SpecCorpus.out.close
File.write("#{OUT_PATH}.summary.json", JSON.pretty_generate(SpecCorpus.stats.sort.to_h))
warn "#{SUITE}: rspec exit #{status}; #{SpecCorpus.stats.sort.to_h}"
