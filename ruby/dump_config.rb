# frozen_string_literal: true

# Prints the fully resolved RuboCop config for files in DIR, as JSON, in the
# shape the bridge worker's `config` request takes (docs/bridge-protocol.md).
#
#   ruby ruby/dump_config.rb DIR > config.json
#
# A stand-in for milestone 1's native config resolution. It resolves the config
# exactly as upstream would for a file directly in DIR (ConfigStore#for_dir,
# with DIR as the working directory, since paths in a config that is not a
# `.rubocop*` file are relative to it), then pins every value the worker would
# otherwise derive from the filesystem:
#
# - AllCops/TargetRubyVersion (TargetRuby: .ruby-version, Gemfile.lock, gemspec...)
# - AllCops/ParserEngine, normalised (`default` depends on the Ruby version)
# - the base directory for path parameters (Include/Exclude matching)
# - the target Rails version and the lockfile's gem versions
#
# Values JSON can't express are tagged: {"!sym": name}, {"!regexp": source,
# "options": n}, {"!float": "Infinity"}, and {"!hash": [[key, value], ...]}
# for a hash with non-string keys.
require 'json'
require 'rubocop'

dir = File.expand_path(ARGV.fetch(0) { abort 'usage: dump_config.rb DIR' })
Dir.chdir(dir)

def encode(value)
  case value
  when Hash
    if value.keys.all?(String)
      value.transform_values { |v| encode(v) }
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

config = RuboCop::ConfigStore.new.for_dir(dir)
ruby_version = config.target_ruby_version
parser_engine = RuboCop::AST::ProcessedSource.new('', ruby_version, parser_engine: config.parser_engine).parser_engine

hash = config.to_h.dup
all_cops = hash['AllCops'] = hash.fetch('AllCops', {}).dup
all_cops['TargetRubyVersion'] = ruby_version
all_cops['ParserEngine'] = parser_engine.to_s

registry = RuboCop::Cop::Registry.global.filter_by_badge do |badge|
  badge.department != :Test && !config.missing_default_config_for?(badge)
end

doc = {
  'rubocop_native_config' => 0,
  'rubocop_version' => RuboCop::Version::STRING,
  'dir' => dir,
  'loaded_path' => config.loaded_path,
  'pinned' => {
    'base_dir_for_path_parameters' => config.base_dir_for_path_parameters,
    'target_ruby_version' => ruby_version,
    'parser_engine' => parser_engine.to_s,
    'target_rails_version' => config.target_rails_version,
    'gem_versions_in_target' => config.gem_versions_in_target&.transform_values(&:to_s),
    'path_sourced_gems_in_target' => config.path_sourced_gems_in_target
  },
  # Features and plugins the config loaded; the worker requires them so their
  # cops are registered. (Plugin defaults are already merged into `config`.)
  'requires' => (config.loaded_features.to_a + config.loaded_plugins.to_a.map { |p| p.about.name }).uniq,
  # What a plain `rubocop` run would mobilize: Registry#enabled under this config.
  'enabled_cops' => registry.enabled(config).map(&:cop_name),
  'config' => encode(hash)
}
$stdout.write(JSON.generate(doc))
$stdout.write("\n")
