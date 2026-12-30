# frozen_string_literal: true

# rubocop-blood bridge worker. Protocol v8, NOT FROZEN; see
# docs/bridge-protocol.md for the wire format.
#
#   ruby ruby/worker.rb
#
# Reads one request at a time on the control socket or on stdin and
# writes one response line per request to the socket or stdout.
# The process is long-lived: it loads RuboCop once, then inspects any number
# of files with configs the client registers once and refers to by id.
#
# The worker writes no files but its compile cache (below), and never reads
# `rubocop:disable` comments:
# the client sends each file's disabled line ranges, which cops consult
# (`Base#enabled_line?`), and marks disabled offenses itself.

BOOT_T0 = Process.clock_gettime(Process::CLOCK_MONOTONIC, :microsecond)

if $PROGRAM_NAME == __FILE__
  # Keep the protocol channels to ourselves: anything a cop prints with
  # puts (or C code writes to fd 1) goes to stderr.
  input = $stdin.dup.binmode
  output = $stdout.dup.binmode
  $stdout.reopen($stderr)
  $stdin.reopen(File::NULL)
end

# A compile cache for the Ruby the worker loads (RuboCop, its cops,
# plugins), as bootsnap's is: compiled instruction sequences go to the
# directory the client names, keyed by the file's path, size and mtime
# and the Ruby that compiled them. Loading RuboCop is most of a worker's
# start-up, and most of that is compiling.
# CRuby only (JRuby and TruffleRuby have no `RubyVM::InstructionSequence`).
if ENV.fetch('RUBOCOP_BLOOD_ISEQ_CACHE', '') != '' &&
   defined?(RubyVM::InstructionSequence) &&
   RubyVM::InstructionSequence.respond_to?(:load_from_binary) &&
   !RubyVM::InstructionSequence.respond_to?(:load_iseq)
  require 'digest/sha2'

  module RuboCopBloodIseqCache
    DIR = ENV.fetch('RUBOCOP_BLOOD_ISEQ_CACHE').dup.freeze
    SALT = [RUBY_VERSION, RUBY_REVISION, RUBY_PLATFORM,
            RubyVM::InstructionSequence.compile_option.sort.inspect].join(':').freeze

    def load_iseq(path)
      st = File.stat(path)
      key = Digest::SHA256.hexdigest("#{SALT}:#{path}:#{st.size}:#{st.mtime.to_r}")
      file = File.join(DIR, key[0, 2], key)
      begin
        return RubyVM::InstructionSequence.load_from_binary(File.binread(file))
      rescue SystemCallError, RuntimeError, TypeError, ArgumentError
        # Not cached yet (or unreadable): compile and store it.
      end
      iseq = RubyVM::InstructionSequence.compile_file(path)
      begin
        FileUtils.mkdir_p(File.dirname(file))
        tmp = "#{file}.#{Process.pid}.tmp"
        File.binwrite(tmp, iseq.to_binary)
        File.rename(tmp, file)
      rescue SystemCallError, RuntimeError, TypeError
        # A read-only or full cache only costs the compile.
      end
      iseq
    rescue SyntaxError, SystemCallError, RuntimeError
      nil # Ruby compiles (and reports) it the usual way.
    end
  end
  require 'fileutils'
  RubyVM::InstructionSequence.singleton_class.prepend(RuboCopBloodIseqCache)
end

require 'json'
# The pinned RuboCop (DECISIONS.md), unless a bundle already chose one: under
# `bundle exec` the project's Gemfile.lock decides, as it does for upstream.
unless defined?(Bundler) || defined?(RuboCop::Version)
  begin
    gem 'rubocop', ENV.fetch('RUBOCOP_BLOOD_RUBOCOP_VERSION', '1.92.3')
  rescue Gem::LoadError
    # Fall back to whatever is installed; the client checks `hello`.
  end
end
require 'rubocop'
# Upstream's parallel run (the default) has `timeout` loaded when it
# inspects files, and cops that resolve constants (Lint/ShadowedException:
# `Timeout::Error, RuntimeError`) see it.
require 'timeout'

module RuboCopBloodWorker
  PROTOCOL_VERSION = 8

  def self.run(input, output, shared = nil)
    Server.new(input, output, shared).run
  rescue ProtocolError, JSON::ParserError => e
    warn "rubocop-blood worker #{Process.pid}: protocol error: #{e.message}"
    exit 3
  rescue Errno::EPIPE, Errno::ECONNRESET
    exit 0
  end

  # rubocop-ast already defers converting Prism tokens to Parser tokens.
  # Also defer allocating the Prism tokens themselves. Use the same source
  # buffer and parser options for both operations, including partial_script,
  # the target Ruby version and encoding. Never retain the parse result in
  # the deferred block. Preparsed input keeps the upstream path.
  module LazyLex
    def tokenize_deferred(source_buffer)
      return super unless @parser.equal?(Prism)

      @source_buffer = source_buffer
      source = source_buffer.source
      options = prism_options
      offsets = build_offset_cache(source)
      if (shared = Thread.current[:rubocop_blood_ast]) && (built = shared.build(source_buffer, @builder))
        return [*built, lex_later(source_buffer, options, offsets)]
      end
      result = unwrap(Prism.parse(source, **options), offsets)
      ast = build_ast(result.value, offsets) if result.success?
      [ast, build_comments(result.comments, offsets), lex_later(source_buffer, options, offsets)]
    ensure
      @source_buffer = nil
    end

    private

    def lex_later(buffer, options, offsets)
      lambda do
        tokens = Prism.lex(buffer.source, **options).value
        deferred_tokens(buffer, tokens, offsets).call
      end
    end
  end

  # These are private methods of the pinned translation parser.
  if RuboCop::AST::Version::STRING == '1.53.0' && Prism::VERSION == '2.1.0'
    RuboCop::AST::PrismLazyTokens.prepend(LazyLex)
  end

  # Options every cop instance gets. Disable comments come from the client
  # (`disabled` in the inspect request) and cop names are added by the
  # client's formatters. Autocorrect is off unless the cop set asks for it
  # (`cops` with `autocorrect`); either way corrections only come back as
  # data (`Offense#corrections`, and each cop's corrector), never applied.
  COP_OPTIONS = {
    ignore_disable_comments: false,
    display_cop_names: false,
    autocorrect: false
  }.freeze

  def self.now_us = Process.clock_gettime(Process::CLOCK_MONOTONIC, :microsecond)

  # A path that is not valid UTF-8, from its bytes: binary outside a UTF-8
  # locale (as upstream's `ARGV` and `Dir.pwd`, and what `Dir.glob` finds
  # below them), else a UTF-8 string.
  def self.path_string(bytes)
    utf8 = Encoding.default_external == Encoding::UTF_8
    bytes.pack('C*').force_encoding(utf8 ? Encoding::UTF_8 : Encoding::BINARY)
  end

  # Messages go back bare: the client annotates them (cop name, `Details`,
  # style guide URLs) with the run's options, as `MessageAnnotator` does, so
  # native cops and this worker's cops are annotated the same way.
  module BareMessages
    private

    def annotate(message) = message
  end
  RuboCop::Cop::Base.prepend(BareMessages)

  class ProtocolError < StandardError; end

  # Plugins that read the run's ConfigStore (rubocop-md's preprocessing asks
  # `Markdown.config_store.for(file)`, which `Runner#get_processed_source`
  # sets) get the config of the file being processed.
  module CurrentConfigStore
    class << self
      attr_accessor :config

      def for(_file) = config
      alias for_file for
      alias for_pwd for
    end

    def self.install(config)
      self.config = config
      RuboCop::Markdown.config_store = self if defined?(RuboCop::Markdown) && RuboCop::Markdown.respond_to?(:config_store=)
    end
  end

  # Decodes the tagged values dump_config.rb uses for what JSON can't express.
  module ConfigCodec
    module_function

    def decode(value)
      case value
      when Hash then decode_hash(value)
      when Array then value.map { |v| decode(v) }
      else value
      end
    end

    def decode_hash(hash)
      if hash.size <= 2 && (tag = hash.keys.find { |k| k.start_with?('!') })
        case tag
        when '!sym' then return hash[tag].to_sym
        when '!regexp' then return Regexp.new(hash[tag], hash.fetch('options', 0))
        when '!float' then return parse_float(hash[tag])
        when '!bytes' then return RuboCopBloodWorker.path_string(hash[tag])
        when '!hash' then return hash[tag].to_h { |k, v| [decode(k), decode(v)] }
        end
      end
      hash.transform_values { |v| decode(v) }
    end

    def parse_float(str)
      case str
      when 'Infinity' then Float::INFINITY
      when '-Infinity' then -Float::INFINITY
      when 'NaN' then Float::NAN
      else Kernel.Float(str)
      end
    end
  end

  # A registered config: the RuboCop::Config plus everything the worker would
  # otherwise derive from the filesystem, pinned to what dump_config resolved.
  class ConfigEntry
    attr_reader :config, :registry, :ruby_version, :parser_engine

    def initialize(doc)
      pinned = doc.fetch('pinned')
      (doc['requires'] || []).each { |feature| require_feature(feature) }
      integrate_plugins(doc['plugins'])
      hash = ConfigCodec.decode(doc.fetch('config'))
      @config = RuboCop::Config.new(hash, ConfigCodec.decode(doc['loaded_path']))
      pin(pinned)
      @ruby_version = @config.target_ruby_version
      @parser_engine = @config.parser_engine
      # What Runner#mobilized_cop_classes gives ProcessedSource#registry
      # (CommentConfig asks it which cops the config disables, some cops
      # whether another cop is enabled): the client's mobilized cops, with
      # the run's options (--only, --safe, pending flags, --preview).
      # Without `registry`, every cop and no options.
      @cop_options = COP_OPTIONS.dup
      if (reg = doc['registry'])
        options = registry_options(reg)
        @cop_options[:preview] = options[:preview] if options.key?(:preview)
        names = reg.fetch('names').to_set
        @registry = RuboCop::Cop::Registry.global.filter_by_badge(options) { |badge| names.include?(badge.to_s) }
      else
        @registry = RuboCop::Cop::Registry.global.filter_by_badge(COP_OPTIONS.dup) do |badge|
          badge.department != :Test && !@config.missing_default_config_for?(badge)
        end
      end
      @cop_sets = {}
    end

    # The registry's share of the run's options, as `Registry#enabled_cop_name?`
    # and `Config#preview?` read them.
    def registry_options(reg)
      options = {}
      options[:only] = reg['only'] if reg['only']
      options[:safe] = true if reg['safe']
      options[:disable_pending_cops] = true if reg['disable_pending_cops']
      options[:enable_pending_cops] = true if reg['enable_pending_cops']
      options[:preview] = reg['preview'] unless reg['preview'].nil?
      options
    end

    # `FeatureLoader#load` for a feature the client already resolved
    # (relative ones are joined to their config's directory): `a-b` falls
    # back to `a/b`.
    def require_feature(feature)
      require feature
    rescue LoadError => e
      raise if e.path != feature || feature.start_with?('/')

      require feature.tr('-', '/')
    end

    def cop_set(id) = @cop_sets.fetch(id) { raise ProtocolError, "unknown cop set #{id}" }

    def register_cop_set(id, names, autocorrect = nil, stdin: false)
      unknown = []
      classes = names.filter_map do |name|
        klass = RuboCop::Cop::Registry.global.find_by_cop_name(name)
        unknown << name unless klass
        klass
      end
      options = CopSet.options_for(autocorrect, @cop_options)
      # `--stdin`: upstream's options hold the source there (`inspect` sets
      # each request's source, as `Team#autocorrect` updates it after every
      # correction pass).
      options[:stdin] = '' if stdin
      @cop_sets[id] = CopSet.new(classes, @config, options)
      unknown
    end

    private

    INTEGRATED_PLUGINS = {} # rubocop:disable Style/MutableConstant

    # Loads lint_roller plugins (their cops, and their defaults into
    # ConfigLoader.default_configuration, which `missing_default_config_for?`
    # consults), once per distinct plugin list. The resolved config already
    # holds the plugins' settings.
    def integrate_plugins(plugins)
      return if plugins.nil? || plugins.empty?
      # A worker forked from the config helper inherits its loaded plugins.
      plugins = plugins - RuboCop::ConfigLoader.loaded_plugins.map { |p| p.about.name }
      return if plugins.empty?

      INTEGRATED_PLUGINS[JSON.generate(plugins)] ||=
        RuboCop::Plugin.integrate_plugins(RuboCop::Config.new({}, ''), plugins)
    end

    def pin(pinned)
      config = @config
      base_dir = ConfigCodec.decode(pinned.fetch('base_dir_for_path_parameters'))
      config.instance_variable_set(:@base_dir_for_path_parameters, base_dir)
      if pinned.key?('gem_versions_in_target')
        versions = pinned['gem_versions_in_target']&.transform_values { |v| Gem::Version.new(v) }
        config.instance_variable_set(:@gem_versions_in_target, versions)
        # `||=` would re-read the lockfile for a nil value; define it outright.
        config.define_singleton_method(:gem_versions_in_target) { versions }
      end
      if pinned.key?('path_sourced_gems_in_target')
        gems = pinned['path_sourced_gems_in_target']
        config.define_singleton_method(:path_sourced_gems_in_target) { gems }
      end
      rails = pinned['target_rails_version']
      config.define_singleton_method(:target_rails_version) { rails } if rails
    end
  end

  # The cops of one (config, cop list) pair. Like Cop::Team, the cops are
  # instantiated (and their config validated) once, then made `ready` between
  # files: a cop that does not `support_multiple_source?` (all core cops)
  # comes back as a fresh instance, so per-file state never leaks.
  class CopSet
    # The cops' options for an autocorrecting run (`cops` with
    # `autocorrect`), as `Options` derives them from `-a`/`-A`/`-x` and
    # `--disable-uncorrectable`, on top of the config's `base` options.
    def self.options_for(autocorrect, base = COP_OPTIONS)
      options = base.dup
      return options unless autocorrect

      options[:autocorrect] = true
      options[:safe_autocorrect] = true if autocorrect['safe']
      options[:autocorrect_all] = true unless autocorrect['safe']
      options[:disable_uncorrectable] = true if autocorrect['disable_uncorrectable']
      options
    end

    def initialize(classes, config, options = COP_OPTIONS.dup)
      @config = config
      @options = options
      @cops = classes.map { |klass| klass.new(config, @options) }
      @cops.each { |cop| cop.validate_config if cop.respond_to?(:validate_config) }
      @used = false
    end

    attr_reader :options

    def autocorrect? = @options[:autocorrect]

    def size = @cops.size

    # The cops to run on `path`, filtered the way Team#roundup_relevant_cops
    # does (Include/Exclude, target Ruby/Rails version) but not by `Enabled`:
    # the client decides which cops are enabled.
    def cops_for(path)
      @cops.map!(&:ready) if @used
      @used = true
      @cops.select do |cop|
        !cop.excluded_file?(path) &&
          support_target_ruby_version?(cop) && support_target_rails_version?(cop)
      end
    end

    private

    def support_target_ruby_version?(cop)
      return true unless cop.class.respond_to?(:support_target_ruby_version?)

      cop.class.support_target_ruby_version?(cop.target_ruby_version)
    end

    def support_target_rails_version?(cop)
      return true if defined?(RuboCop::Rails::TargetRailsVersion::USES_REQUIRES_GEM_API)
      return true unless cop.class.respond_to?(:support_target_rails_version?)

      cop.class.support_target_rails_version?(cop.target_rails_version)
    end
  end

  # Converts Parser source positions (character offsets into the buffer's
  # source: CRLF normalised to LF, transcoded to UTF-8 from a magic-comment
  # encoding) into byte offsets into the source bytes the client sent.
  class OffsetMap
    IDENTITY = Object.new.tap { |o| o.define_singleton_method(:byte) { |pos| pos } }

    def self.for(raw, buffer)
      # Fast path: ASCII without CR, so characters are bytes and nothing was
      # normalised. (An unparseable encoding leaves the buffer without a
      # source; its only offense is Lint/Syntax at 0...0.)
      return IDENTITY if (raw.ascii_only? && !raw.include?("\r")) || !populated?(buffer)

      new(raw, buffer)
    end

    def self.populated?(buffer)
      buffer.source
      true
    rescue RuntimeError # "Cannot extract source from uninitialized Source::Buffer"
      false
    end

    def initialize(raw, buffer)
      @raw = raw
      @buffer = buffer
      @encoding = Parser::Source::Buffer.recognize_encoding(raw.dup) || Encoding::UTF_8
      @line_starts = [0]
      i = 0
      while (j = raw.index("\n", i))
        @line_starts << (i = j + 1)
      end
    end

    # Lines are the same in both (LF only splits lines, CRLF just loses its
    # CR), and a line's first N characters are the same characters whatever
    # the encoding, so map (line, char column) onto the raw line's bytes.
    #
    # A position past the end of the buffer (a range built from a raw
    # line's length over the CRLF-normalised buffer, or from tab-expanded
    # widths) maps past the end of the bytes by the same overflow; the
    # client counts it in `length` and `last_column` as Parser does.
    def byte(pos)
      @size ||= @buffer.source.size
      return @raw.bytesize + (pos - @size) if pos > @size

      line, col = @buffer.decompose_position(pos)
      start = @line_starts.fetch(line - 1)
      return start if col.zero?

      stop = @line_starts[line] || @raw.bytesize
      text = @raw.byteslice(start, stop - start).force_encoding(@encoding)
      text.ascii_only? ? start + col : start + text[0, col].bytesize
    end
  end

  class Server
    def initialize(input, output, shared = nil)
      @shared = shared
      @in = input
      @out = output
      @configs = {}
    end

    def run
      hello
      while (line = @in.gets)
        header = JSON.parse(line)
        payload = read_payload(header)
        t0 = RuboCopBloodWorker.now_us
        response = handle(header, payload)
        response['seq'] = header['seq']
        response['t'] ||= {}
        response['t']['total_us'] = RuboCopBloodWorker.now_us - t0
        write(response)
        break if header['op'] == 'shutdown'
      end
      @shared&.report
    end

    private

    def hello
      write(
        'op' => 'hello',
        'protocol' => PROTOCOL_VERSION,
        'rubocop_version' => RuboCop::Version::STRING,
        'ruby_version' => RUBY_VERSION,
        'ruby_engine' => RUBY_ENGINE,
        'yjit' => defined?(RubyVM::YJIT) && RubyVM::YJIT.enabled? ? true : false,
        'pid' => Process.pid,
        'boot_us' => RuboCopBloodWorker.now_us - BOOT_T0
      )
    end

    def read_payload(header)
      len = header['len']
      return nil unless len

      data = @in.read(len)
      raise ProtocolError, "short payload: wanted #{len}, got #{data&.bytesize.to_i}" unless data&.bytesize == len

      data
    end

    def handle(header, payload)
      case header['op']
      when 'inspect' then inspect_file(header, source_of(header, payload))
      when 'parse' then parse_only(header, source_of(header, payload))
      when 'echo' then { 'ok' => true, 'len' => (payload || header['source'] || '').bytesize }
      when 'config' then register_config(header, payload)
      when 'cops' then register_cops(header)
      when 'shutdown' then { 'ok' => true }
      else raise ProtocolError, "unknown op #{header['op'].inspect}"
      end
    rescue StandardError, ScriptError, SystemStackError => e
      { 'ok' => false, 'error' => error_data(e) }
    end

    def source_of(header, payload)
      src = payload || header['source']&.b
      raise ProtocolError, 'request has no source' unless src

      src
    end

    def register_config(header, payload)
      t0 = RuboCopBloodWorker.now_us
      (header['evict'] || []).each { |id| @configs.delete(id) }
      doc = JSON.parse(payload)
      @configs[header.fetch('config')] = ConfigEntry.new(doc)
      { 'ok' => true, 't' => { 'config_us' => RuboCopBloodWorker.now_us - t0 } }
    end

    def register_cops(header)
      t0 = RuboCopBloodWorker.now_us
      unknown = config_entry(header).register_cop_set(header.fetch('set'), header.fetch('names'),
                                                      header['autocorrect'], stdin: header['stdin'] == true)
      { 'ok' => true, 'unknown' => unknown, 't' => { 'cops_us' => RuboCopBloodWorker.now_us - t0 } }
    rescue StandardError, SyntaxError, LoadError => e
      # A cop that rejects its configuration (`RuboCop::ValidationError`
      # from `Base#initialize`) raises where upstream builds its team, which
      # no one rescues before `CLI#run`: the run ends.
      { 'ok' => false, 'crash' => true, 'rubocop_error' => e.is_a?(RuboCop::Error), 'error' => crash_data(e) }
    end

    def config_entry(header)
      @configs.fetch(header.fetch('config')) { raise ProtocolError, "unknown config #{header['config']}" }
    end

    # The request's file path. One that is not valid UTF-8 comes as its
    # bytes (`path_bytes`); see `RuboCopBloodWorker.path_string`.
    def request_path(header)
      bytes = header['path_bytes']
      return header.fetch('path') unless bytes

      RuboCopBloodWorker.path_string(bytes)
    end

    def processed_source(entry, path, src)
      CurrentConfigStore.install(entry.config)
      # ProcessedSource.from_file reads in binary and forces UTF-8; do the same.
      ps = RuboCop::ProcessedSource.new(src.dup.force_encoding(Encoding::UTF_8), entry.ruby_version, path,
                                        parser_engine: entry.parser_engine)
      ps.config = entry.config
      ps.registry = entry.registry
      ps
    end

    def parse_only(header, src)
      entry = config_entry(header)
      t0 = RuboCopBloodWorker.now_us
      ps = processed_source(entry, request_path(header), src)
      { 'ok' => true, 'valid' => ps.valid_syntax?, 't' => { 'parse_us' => RuboCopBloodWorker.now_us - t0 } }
    end

    def inspect_file(header, src)
      entry = config_entry(header)
      cop_set = entry.cop_set(header.fetch('cops'))
      path = request_path(header)
      # `Options#parse` reads stdin in binary mode.
      cop_set.options[:stdin] = src if cop_set.options.key?(:stdin)

      t0 = RuboCopBloodWorker.now_us
      begin
        ps = if @shared
               @shared.during(header.fetch('seq'), path, src) { processed_source(entry, path, src) }
             else
               processed_source(entry, path, src)
             end
        install_disabled_ranges(ps, header['disabled'])
        t1 = RuboCopBloodWorker.now_us
        cops = cop_set.cops_for(path)
        report, others_ran = investigate(cops, cop_set, ps, header['others'] == 'skip')
      rescue StandardError, SyntaxError, LoadError => e
        # Not a cop error (the Commissioner rescues those): upstream's run
        # ends here, `CLI#run` printing the message and the backtrace.
        return { 'ok' => false, 'crash' => true, 'error' => crash_data(e) }
      end
      t2 = RuboCopBloodWorker.now_us
      # rubocop-md reports offenses in the Markdown file's own buffer
      # (`range_for_original`), not in the Ruby it parsed.
      document = ps.markdown_document if ps.respond_to?(:markdown_document)
      map = OffsetMap.for(src, document ? document.buffer : ps.buffer)
      status = cop_set.autocorrect?
      offenses = report.offenses.map { |o| offense_data(o, map, status) }
      begin
        errors = report.errors.map { |e| cop_error_data(e) }
      rescue StandardError => e
        # `Team#process_errors` itself raised, e.g. `#line` of an error whose
        # offense has no location (Metrics/ParameterLists with `Max: -1`):
        # nothing rescues that upstream, so the run ends.
        return { 'ok' => false, 'crash' => true, 'error' => crash_data(e) }
      end
      response = {
        'ok' => true,
        'offenses' => offenses,
        'errors' => errors,
        # Upstream runs no other cop on a file with invalid syntax (for the
        # target Ruby, with the target's parser), so the client drops its
        # native cops' offenses for it.
        'valid' => ps.valid_syntax?
      }
      if cop_set.autocorrect?
        response['correctors'] = correctors_data(report, map, document)
        response['others'] = others_ran
      end
      t3 = RuboCopBloodWorker.now_us
      response['t'] = { 'parse_us' => t1 - t0, 'cops_us' => t2 - t1, 'convert_us' => t3 - t2, 'ran' => cops.size }
      response['processed'] = processed_ruby(ps) if document
      response
    end

    # `Team#investigate_with_corrector`: with autocorrect, the correcting
    # cops run first, and the others only when none of them corrected
    # anything (another iteration follows otherwise) and the client did not
    # correct anything with its native cops (`others: "skip"`; ignored for a
    # file with invalid syntax, whose native corrections the client drops).
    # Without autocorrect no cop is correcting, so this is one pass of all.
    def investigate(cops, cop_set, ps, skip_others)
      correcting, others = cops.partition do |cop|
        cop.autocorrect? || cop.skipped_unsafe_correction_with_disable_uncorrectable?
      end
      report = if correcting.empty?
                 RuboCop::Cop::Commissioner::InvestigationReport.new(ps, [], [])
               else
                 commissioner(correcting, cop_set).investigate(ps)
               end
      corrected = cop_set.autocorrect? && !ps.parser_error &&
                  report.cop_reports.any? { |r| r.corrector && !r.corrector.empty? }
      return [report, false] if corrected || (skip_others && ps.valid_syntax?)

      rest = commissioner(others, cop_set).investigate(ps)
      [report.merge(rest), true]
    end

    def commissioner(cops, cop_set)
      RuboCop::Cop::Commissioner.new(cops, RuboCop::Cop::Team.forces_for(cops), cop_set.options)
    end

    # Each cop's corrector (`Base#current_corrector`, the merge of its
    # offenses' corrections), in the Commissioner's order, as action trees:
    # the client merges them with its native cops' in team order
    # (`Team#collate_corrections`), so it needs the trees, not their
    # flattened replacements.
    #
    # A Markdown document's correctors are in the Ruby rubocop-md made of
    # it; `Document#corrected_source` maps each replacement back onto the
    # Markdown file (the range by `original_range`, the text without the
    # comment markers and with the code block's line prefix after each
    # newline), and `MarkdownAction` does the same for each node of the tree.
    def correctors_data(report, map, document = nil)
      return [] if ps_parser_error?(report)

      report.cop_reports.filter_map do |r|
        next if r.corrector.nil? || r.corrector.empty?

        root = r.corrector.instance_variable_get(:@action_root)
        actions = children_of(root)
        actions = actions.map { |a| MarkdownAction.new(a, document) } if document
        data = { 'cop' => r.cop.cop_name, 'nodes' => actions.map { |a| action_data(a, map) } }
        incompatible = r.cop.class.autocorrect_incompatible_with.map(&:cop_name)
        data['incompatible'] = incompatible unless incompatible.empty?
        data
      end
    end

    def ps_parser_error?(report) = report.processed_source&.parser_error

    def children_of(action)
      action.is_a?(MarkdownAction) ? action.children : action.instance_variable_get(:@children)
    end

    # `[begin, end, insert_before, replacement, insert_after, children]`, in
    # byte offsets; `replacement` is null for none, `children` is left out
    # when there are none. Text that is not valid UTF-8 is `{"b64": ...}`;
    # a replacement that is not a String (a cop bug: `replace(range, :sym)`)
    # is `{"class": ..., "text": ...}`, the text as Parser would write it
    # (`[replacement].join`): it never equals a String replacement, and
    # rubocop-md can't rewrite a Markdown file with it.
    def action_data(action, map)
      range = action.range
      data = [map.byte(range.begin_pos), map.byte(range.end_pos), text_data(action.insert_before),
              replacement_data(action.replacement), text_data(action.insert_after)]
      children = children_of(action)
      data << children.map { |c| action_data(c, map) } unless children.empty?
      data
    end

    # A corrector action as `Document#corrected_source` applies it to the
    # Markdown file: `insert_before` is a replacement at the range's begin
    # (the prefix of its line), `insert_after` one at its end (the prefix of
    # the last line).
    class MarkdownAction
      def initialize(action, document)
        @action = action
        @document = document
      end

      def range = @document.original_range(@action.range)
      def insert_before = text(@action.insert_before, @action.range.first_line)
      def insert_after = text(@action.insert_after, @action.range.last_line)

      # Not a String: `Document#corrected_source` raises on it (`gsub!`),
      # so it stays as the cop gave it, for the client to see.
      def replacement
        r = @action.replacement
        r.is_a?(String) ? text(r, @action.range.first_line) : r
      end

      def children = @action.instance_variable_get(:@children).map { |c| MarkdownAction.new(c, @document) }

      private

      def text(text, line)
        text = [text].join.dup
        RuboCop::Markdown::Preprocess.restore!(text)
        prefix = @document.code_prefixes[line]
        prefix ? text.gsub("\n", "\n#{prefix}") : text
      end
    end

    def text_data(text)
      text = [text].join unless text.is_a?(String)
      utf8?(text) ? text : { 'b64' => [text.b].pack('m0') }
    end

    def replacement_data(replacement)
      return if replacement.nil?
      return text_data(replacement) if replacement.is_a?(String)

      text = [replacement].join
      data = { 'class' => replacement.class.name }
      data.merge!(utf8?(text) ? { 'text' => text } : { 'b64' => [text.b].pack('m0') })
    end

    # Answers `CommentConfig#cop_enabled_at_lines?` (and so
    # `cop_enabled_at_line?`, `Base#enabled_line?`) from the client's ranges
    # (`{cop => [[first, last], ...]}`, 1-based lines, null for infinity), so
    # a cop sees its own and other cops' disabled lines as upstream's do:
    # offenses there come back without corrections, and corrections that
    # stop at disabled neighbours stop there. No ranges: every line enabled.
    # `cop_disabled_line_ranges` stays RuboCop's own analysis: cops that
    # inspect directives (Style/DirectiveScope,
    # Lint/MissingCopEnableDirective) need its `DirectiveRange`s.
    # A Markdown document keeps its own answers too: its directives are in
    # the Ruby rubocop-md makes of it, which the client has not seen yet.
    def install_disabled_ranges(ps, ranges)
      return if ranges && ps.respond_to?(:markdown_document) && ps.markdown_document

      table = (ranges || {}).to_h do |cop, list|
        [cop, list.map { |b, e| [b || -Float::INFINITY, e || Float::INFINITY] }]
      end
      ps.comment_config.define_singleton_method(:cop_enabled_at_lines?) do |cop, first_line, last_line|
        cop = cop.cop_name if cop.respond_to?(:cop_name)
        table.fetch(cop, []).none? { |b, e| e >= first_line && b <= last_line }
      end
    end

    # The Ruby rubocop-md made of a Markdown file and its comments (with
    # `<!-- # rubocop:... -->` prose already narrowed to the directive), in
    # bytes: the client reads the directives from these.
    def processed_ruby(ps)
      source = ps.buffer.source
      bytes = nil
      unless source.ascii_only?
        bytes = []
        b = 0
        source.each_char do |ch|
          bytes << b
          b += ch.bytesize
        end
        bytes << b
      end
      comments = ps.comments.map do |c|
        r = c.source_range
        bytes ? [bytes[r.begin_pos], bytes[r.end_pos]] : [r.begin_pos, r.end_pos]
      end
      { 'source' => source, 'comments' => comments }
    end

    def offense_data(offense, map, status)
      loc = offense.location
      data = {
        'cop' => offense.cop_name,
        'sev' => offense.severity.name.to_s,
        'msg' => message_data(offense.message),
        'b' => map.byte(loc.begin_pos),
        'e' => map.byte(loc.end_pos),
        'correctable' => offense.correctable?
      }
      # `Offense#status` (`corrected`, `corrected_with_todo`, `uncorrected`,
      # `unsupported`, `disabled`), for autocorrecting cop sets.
      data['st'] = offense.status.to_s if status
      # `add_global_offense`: no location (formatters print no source line).
      data['global'] = true if loc.equal?(RuboCop::Cop::Offense::NO_LOCATION)
      unless offense.corrections.empty?
        data['safe'] = offense.correction_safe ? true : false
        data['edits'] = offense.corrections.map do |c|
          r = c.replacement
          if r.is_a?(String)
            # A replacement that is not plain text also sends its state
            # (as `message_data` does), which decides what `--format json`
            # prints or raises.
            state = string_state(r)
            next [map.byte(c.begin_pos), map.byte(c.end_pos), r] unless state

            next [map.byte(c.begin_pos), map.byte(c.end_pos), r, nil, nil, state]
          end

          # A cop passed a non-string to `corrector.replace` (upstream bug):
          # `--format json` prints the object, so send its JSON text.
          [map.byte(c.begin_pos), map.byte(c.end_pos), '', nil, r.to_json]
        end
      end
      data
    end

    # An offense's message: the string when it is plain UTF-8 text, else
    # `{"b64": bytes, "enc": encoding name, "cr": "7bit"|"valid"|"broken"}`
    # with the coderange Ruby has cached for it, which can be wrong
    # (`format` of a binary string flags the result 7-bit). Encoding and
    # coderange decide what upstream's formatters print or raise.
    def message_data(msg)
      msg = msg.to_s
      state = string_state(msg)
      return msg unless state

      { 'b64' => [msg.unpack1('a*')].pack('m0'), **state }
    end

    # `nil` for plain text (ASCII, or valid UTF-8 that Ruby knows to be),
    # else `{"enc" => encoding name, "cr" => cached coderange}`.
    def string_state(str)
      ascii = str.ascii_only?
      real_ascii = str.each_byte.all? { |b| b < 0x80 }
      return if ascii && real_ascii
      return if !ascii && str.encoding == Encoding::UTF_8 && str.valid_encoding? && utf8?(str)

      cr = if ascii then '7bit'
           elsif str.valid_encoding? then 'valid'
           else 'broken'
           end
      { 'enc' => str.encoding.name, 'cr' => cr }
    end

    # A cop error caught by the Commissioner, classified like Team#process_errors.
    def cop_error_data(error)
      cause = error.cause
      kind = 'error'
      cop = error.cop
      if cause.is_a?(RuboCop::Warning)
        kind = 'warning'
      elsif cause.is_a?(RuboCop::Cop::Force::HookError)
        cop = cause.joining_cop
        cause = cause.cause
      end
      {
        'kind' => kind,
        'cop' => cop.respond_to?(:cop_name) ? cop.cop_name : cop.class.name,
        'line' => error.line,
        'column' => error.column,
        'class' => cause.class.name,
        'message' => cause.message,
        'backtrace' => Array(cause.backtrace).first(5)
      }
    end

    # The backtrace as upstream's would start: its frames up to where the
    # worker called into RuboCop (upstream's go on through Team, Runner and
    # the CLI).
    def crash_data(error)
      frames = Array(error.backtrace).take_while { |f| !f.start_with?(__FILE__) }
      { 'class' => error.class.name, 'message' => error.message, 'backtrace' => frames }
    end

    def error_data(error)
      { 'class' => error.class.name, 'message' => error.message, 'backtrace' => Array(error.backtrace).first(8) }
    end

    def write(response)
      json = begin
        JSON.generate(response)
      rescue JSON::GeneratorError, EncodingError
        nil
      end
      # The generator copies a string Ruby wrongly takes for ASCII (`format`
      # of a binary string) as is, which is not JSON's UTF-8.
      json = JSON.generate(sanitize(response)) unless json && utf8?(json)
      @out.write(json, "\n")
      @out.flush
    end

    # Strings JSON can't carry (invalid UTF-8, e.g. from a `# encoding: binary`
    # file) are scrubbed; an edit's replacement also keeps its exact bytes as
    # base64 in a fourth element.
    def sanitize(value)
      case value
      when Hash
        value.to_h do |k, v|
          if k == 'edits'
            [k, v.map do |b, e, r, *rest|
              utf8?(r) ? [b, e, r, *rest] : [b, e, scrub(r), [r.b].pack('m0'), *rest.drop(1)]
            end]
          else
            [k, sanitize(v)]
          end
        end
      when Array then value.map { |v| sanitize(v) }
      when String then utf8?(value) ? value : scrub(value)
      else value
      end
    end

    # On a fresh copy of the bytes: a copy made with `dup` keeps a wrong
    # cached coderange (see `message_data`).
    def utf8?(str) = str.unpack1('a*').force_encoding(Encoding::UTF_8).valid_encoding?

    def scrub(str) = str.unpack1('a*').force_encoding(Encoding::UTF_8).scrub
  end
end

RuboCopBloodWorker.run(input, output) if $PROGRAM_NAME == __FILE__
