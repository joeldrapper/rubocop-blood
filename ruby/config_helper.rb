# frozen_string_literal: true

# The parts of RuboCop's configuration loading that need Ruby, for
# rubocop-blood's config resolution (src/config/helper.blood). The native
# side starts this only when a configuration needs it: ERB with Ruby code in
# it, `inherit_gem`, `require`, `plugins` (or `--require`/`--plugin`).
#
#   ruby ruby/config_helper.rb            # serve requests, one JSON line each
#   ruby ruby/config_helper.rb --registry # print vendor/rubocop/registry.json
#
# Requests are JSON lines on stdin; each gets one JSON line on stdout:
# `{"ok":true,...}` or `{"ok":false,"error":{"class":...,"message":...,"backtrace":[...],"status":...}}`.
# Everything RuboCop writes to $stderr/$stdout during a request is captured
# and returned in "output" as [stream, text] pairs in write order, so the
# native side can print it in order.
#
# Requests that can change RuboCop's global state (plugins, requires) return
# that state afterwards, so the native side can mirror it: the default
# configuration (plugins merge their defaults into it), the cop registry and
# the obsoletion rule files. Values are encoded as ruby/dump_config.rb
# encodes them, except that every hash is `{"!h": [[key, value], ...]}`.

PROTO_IN = $stdin.dup
PROTO_OUT = $stdout.dup
PROTO_OUT.sync = true
$stdin.reopen(File::NULL)

require 'json'
require 'stringio'
require 'rubocop'

module RuboCopBloodConfigHelper
  module_function

  def encode(value)
    case value
    when Hash
      if value.keys.all?(String)
        value.to_h { |k, v| [k, encode(v)] }
      else
        { '!hash' => value.map { |k, v| [encode(k), encode(v)] } }
      end
    when Array then value.map { |v| encode(v) }
    when Symbol then { '!sym' => value.to_s }
    when Regexp then { '!regexp' => value.source, 'options' => value.options }
    when Float then value.finite? ? value : { '!float' => value.to_s }
    when String, Integer, true, false, nil then value
    else raise "can't encode #{value.class} in config: #{value.inspect}"
    end
  end

  # The encoding above, but with every hash as `{"!h": [[key, value], ...]}`
  # so that key order survives any JSON parser.
  def encode_ordered(value)
    case value
    when Hash then { '!h' => value.map { |k, v| [encode_ordered(k), encode_ordered(v)] } }
    when Array then value.map { |v| encode_ordered(v) }
    else encode(value)
    end
  end

  def cop_meta(name, klass)
    entry = { 'name' => name }
    return entry unless klass

    min = klass.instance_variable_get(:@minimum_target_ruby_version)
    max = klass.instance_variable_get(:@maximum_target_ruby_version)
    entry['min_ruby'] = min if min
    entry['max_ruby'] = max if max
    entry['gems'] = klass.gem_requirements.transform_values(&:as_list) unless klass.gem_requirements.empty?
    if klass.respond_to?(:minimum_target_rails_version)
      rails = klass.instance_variable_get(:@minimum_target_rails_version)
      entry['min_rails'] = rails if rails
    end
    entry
  end

  # The registry in order. A cop registered for lazy loading is not loaded
  # here (loading it early can fail where upstream would not, e.g. a plugin
  # cop whose mixin comes from a plugin loaded later); it is marked `lazy`
  # and its class is looked at only when asked for (`cop_meta`).
  def registry
    reg = RuboCop::Cop::Registry.global
    names = reg.names
    by_badge = reg.instance_variable_get(:@cops_by_badge)
    cops = names.map do |name|
      cop = by_badge && by_badge[RuboCop::Cop::Badge.parse(name)]
      if cop.is_a?(String)
        { 'name' => name, 'lazy' => true }
      else
        cop_meta(name, cop.is_a?(Class) ? cop : reg.find_by_cop_name(name))
      end
    end
    { 'departments' => reg.departments.map(&:to_s), 'cops' => cops }
  end

  def state
    {
      'default_config' => encode_ordered(RuboCop::ConfigLoader.default_configuration.to_h),
      'registry' => registry,
      'obsoletion_files' => RuboCop::ConfigObsoletion.files.map(&:to_s),
      'loaded_plugins' => RuboCop::ConfigLoader.loaded_plugins.map { |p| p.about.name },
      'bundled_plugins' => @bundled_plugins || {}
    }
  end

  # What `Plugin.integrate_plugins` reads from the configuration it is given.
  TargetRubyOnly = Struct.new(:target_ruby_version)

  def bundled?(name)
    name == 'rubocop-performance' && Gem::Specification.find_all_by_name(name).empty?
  end

  # Resolve once in the project's gem environment. Workers need the same
  # absolute require path, even when they run outside this package.
  def plugin_spec(plugin)
    name, options = plugin.is_a?(Hash) ? plugin.first : [plugin, {}]
    return plugin unless bundled?(name) && options.is_a?(Hash)
    return plugin if options.key?('require_path') || options.key?('plugin_class_name') || !options.fetch('enabled', true)

    @bundled_plugins ||= {}
    @bundled_plugins[name] = {
      name => options.merge(
        'require_path' => File.expand_path('../vendor/rubocop-performance/lib/rubocop-performance', __dir__),
        'plugin_class_name' => 'RuboCop::Performance::Plugin'
      )
    }
  end

  def integrate_plugins(config, plugins)
    plugins = Array(plugins) - RuboCop::ConfigLoader.loaded_plugins.map { |p| p.about.name }
    return if plugins.empty?

    loaded = RuboCop::Plugin.integrate_plugins(config, plugins.map { |plugin| plugin_spec(plugin) })
    RuboCop::ConfigLoader.add_loaded_plugins(loaded)
  end

  def handle(req)
    case req['op']
    when 'init'
      loader = RuboCop::ConfigLoader
      loader.debug = req['debug']
      loader.ignore_parent_exclusion = req['ignore_parent_exclusion']
      loader.ignore_unrecognized_cops = req['ignore_unrecognized_cops']
      loader.disable_pending_cops = req['disable_pending_cops']
      loader.enable_pending_cops = req['enable_pending_cops']
      loader.enabled_by_default = req['enabled_by_default']
      loader.disabled_by_default = req['disabled_by_default']
      loader.preview = req['preview']
      {}
    when 'erb'
      path = req['path_bytes'] ? req['path_bytes'].pack('C*').force_encoding(Encoding::UTF_8) : req['path']
      text = Dir.chdir(File.dirname(path)) { ERB.new(req['text']).result }
      { 'text' => text }
    when 'gem_path'
      { 'path' => gem_path(req['gem']) }
    when 'plugins'
      integrate_plugins(TargetRubyOnly.new(req['target_ruby_version']), req['plugins'])
      state
    when 'require'
      feature = req['feature']
      if bundled?(feature) || RuboCop::Plugin.plugin_capable?(feature)
        warn Rainbow(<<~MESSAGE).yellow
          #{feature} extension supports plugin, specify `plugins: #{feature}` instead of `require: #{feature}` in #{req['path']}.
          For more information, see https://docs.rubocop.org/rubocop/plugin_migration_guide.html.
        MESSAGE
        integrate_plugins(TargetRubyOnly.new(req['target_ruby_version']), [feature])
      else
        RuboCop::FeatureLoader.load(config_directory_path: req['config_dir'], feature: feature)
      end
      state
    when 'cli_require', 'cli_plugin'
      feature = req['feature']
      if bundled?(feature) || (feature == 'rubocop-performance' && req['op'] == 'cli_plugin')
        integrate_plugins(RuboCop::Config.new, [feature])
      else
        method = req['op'] == 'cli_plugin' ? :plugin_feature : :require_feature
        RuboCop::Options.new.send(method, feature)
      end
      state
    when 'state'
      state
    when 'target_finder'
      # TargetFinder methods a loaded plugin or feature redefined (e.g.
      # rubocop-md prepends `ruby_file?`).
      tf = RuboCop::TargetFinder
      names = (tf.instance_methods(false) + tf.private_instance_methods(false)).uniq
      { 'patched' => names.reject { |m| tf.instance_method(m).owner == tf }.map(&:to_s).sort }
    when 'plugin_ruby_files'
      # What a redefined `ruby_file?` says beyond upstream's own checks: the
      # original's checks are stubbed out, so only the plugin's part decides.
      finder = RuboCop::TargetFinder.allocate
      finder.instance_variable_set(:@options, {})
      %i[stdin? ruby_extension? ruby_filename? ruby_executable?].each do |m|
        finder.define_singleton_method(m) { |*| false }
      end
      ruby = req['files'].map do |f|
        finder.send(:ruby_file?, f) ? true : false
      rescue StandardError
        false
      end
      { 'ruby' => ruby }
    when 'cop_meta'
      reg = RuboCop::Cop::Registry.global
      { 'cops' => req['names'].map { |n| cop_meta(n, (reg.find_by_cop_name(n) rescue nil)) } }
    else
      raise ArgumentError, "unknown op #{req['op'].inspect}"
    end
  end

  # ConfigLoaderResolver#gem_config_path, without the relative config path.
  def gem_path(gem_name)
    if defined?(Bundler)
      begin
        gem = Bundler.load.specs[gem_name].first
        gem_path = gem.full_gem_path if gem
      rescue StandardError
        # As upstream: no usable Gemfile.
      end
    end

    gem_path || Gem::Specification.find_by_name(gem_name).gem_dir
  rescue Gem::LoadError => e
    raise Gem::LoadError, "Unable to find gem #{gem_name}; is the gem installed? #{e}"
  end

  # What CLI#run prints of an exception, and the status it leaves. The
  # backtrace stops where this file comes in: from there on upstream's frames
  # are its own.
  def failure(error)
    backtrace = (error.backtrace || []).take_while { |frame| !frame.start_with?("#{__FILE__}:") }
    ending =
      case error
      when StandardError, SyntaxError, LoadError
        { 'message' => text(error.message), 'backtrace' => backtrace.map { |frame| text(frame) } }
      when SystemExit then { 'status' => error.status }
      when Interrupt then { 'message' => "\nExiting...", 'status' => 130 }
      else
        # Nothing rescues it.
        error.set_backtrace(backtrace)
        { 'message' => text(error.full_message(highlight: false, order: :top)), 'status' => 1 }
      end
    { 'class' => error.class.name, **ending }
  end

  # JSON takes only valid UTF-8.
  def text(string)
    string.dup.force_encoding(Encoding::UTF_8).scrub
  end

  # A stream that records each write, tagged with its stream name, in one
  # list shared by $stdout and $stderr, so output keeps its write order.
  class OrderedCapture < StringIO
    def initialize(name, events)
      super()
      @name = name
      @events = events
    end

    def write(*strings)
      text = strings.join
      if (last = @events.last) && last[0] == @name
        last[1] << text
      else
        @events << [@name, +text]
      end
      text.bytesize
    end
  end

  def serve
    while (line = PROTO_IN.gets)
      req = JSON.parse(line)
      events = []
      err = OrderedCapture.new('stderr', events)
      out = OrderedCapture.new('stdout', events)
      saved_err = $stderr
      saved_out = $stdout
      $stderr = err
      $stdout = out
      begin
        resp = { 'ok' => true }.merge(handle(req))
      rescue Exception => e # rubocop:disable Lint/RescueException
        resp = { 'ok' => false, 'error' => failure(e) }
      ensure
        $stderr = saved_err
        $stdout = saved_out
      end
      resp['output'] = events
      PROTO_OUT.write(JSON.generate(resp))
      PROTO_OUT.write("\n")
    end
  end
end

if ARGV.first == '--registry'
  RuboCop::Cop::Registry.global.send(:load_all_lazy_cops)
  PROTO_OUT.write(JSON.pretty_generate(RuboCopBloodConfigHelper.registry))
  PROTO_OUT.write("\n")
else
  RuboCopBloodConfigHelper.serve
end
