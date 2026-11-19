# frozen_string_literal: true

# Turns the records written by capture.rb into a corpus directory that
# `rubocop` can run like any repo:
#
#   OUT/SUITE/<department>/<cop>/[gNN/]NNNN.rb     one file per spec example
#   OUT/SUITE/<department>/<cop>/[gNN/].rubocop.yml  DisabledByDefault + that cop
#   OUT/SUITE/<department>/<cop>/[gNN/]Gemfile.lock  the gem versions the spec stubbed
#   OUT/SUITE.manifest.jsonl   one line per corpus file: spec origin, expected offenses, flags
#   OUT/SUITE.skipped.jsonl    records that cannot be expressed as a directory run, with reason
#   OUT/SUITE.summary.json     counts
#
# Examples whose config is identical share a directory (a "group"). A cop with a
# single group keeps its files directly under <department>/<cop>/; otherwise each
# group gets a gNN/ subdirectory, largest group first. An example that sets its
# own file name keeps it (in the group directory when the name is free, else in
# a per-example NNNN/ directory with a copy of the group's config).
#
# Usage: ruby generate.rb SUITE RECORDS.jsonl OUT_ROOT
# Deterministic: the same records produce byte-identical output.

require 'json'
require 'yaml'
require 'base64'
require 'fileutils'
require 'digest'
require 'pathname'

suite, records_path, out_root = ARGV
abort 'usage: generate.rb SUITE RECORDS.jsonl OUT_ROOT' unless out_root

PLUGIN = suite == 'rubocop' ? nil : suite
gem PLUGIN if PLUGIN
require 'rubocop'
require PLUGIN if PLUGIN

module Generate
  RESERVED = %w[.rubocop.yml .rubocop_todo.yml Gemfile.lock gems.locked].freeze
  # Keys a spec's hand-built config may leave out without changing behavior.
  PATH_KEYS = %w[Include Exclude].freeze
  METADATA_KEYS = %w[Description StyleGuide Reference References VersionAdded VersionChanged
                     VersionRemoved Enabled AutoCorrect Safe SafeAutoCorrect Details].freeze
  BUNDLED_WITH = '2.5.22'

  module_function

  def dec(value)
    case value
    when Hash
      if value.key?('$sym') then value['$sym'] # a user config would say the string
      elsif value.key?('$re') then Regexp.new(value['$re'], value['opts'])
      elsif value.key?('$b64') then Base64.strict_decode64(value['$b64']).force_encoding(value['encoding'])
      elsif value.key?('$unsupported') then raise ArgumentError, "unsupported #{value['$unsupported']}"
      else
        value.to_h { |k, v| [k.delete_prefix('$sym:'), dec(v)] }
      end
    when Array then value.map { |v| dec(v) }
    else value
    end
  end

  def bytes(value)
    dec(value).to_s.b
  end

  def snake(name)
    name.split('/').map do |part|
      next 'rspec' if part == 'RSpec'

      part.gsub(/(?<=[A-Z])(?=[A-Z][a-z])/, '_').gsub(/(?<=[a-z\d])(?=[A-Z])/, '_').downcase
    end.join('/')
  end

  def id_key(rec)
    nums = rec['example_id'][/\[([\d:]+)\]\z/, 1].to_s.split(':').map(&:to_i)
    [rec['spec'], nums, rec['seq']]
  end

  def known_section?(key)
    return true if key == 'AllCops'
    return !RuboCop::Cop::Registry.global.find_by_cop_name(key).nil? if key.include?('/')

    RuboCop::Cop::Registry.global.department?(key)
  end

  # Builds the .rubocop.yml hash for one record. Returns [hash, flags].
  # With unset: false, keys the spec's config lacks keep their defaults
  # (the fallback when a config with `Key: ~` entries does not load).
  def config_for(rec, unset: true)
    flags = []
    cfg = dec(rec['config'])
    cop = rec['cop']
    parse = rec['parse'] || {}
    extra = cfg['all_cops'].dup
    ruby = parse['ruby_version'] || extra['TargetRubyVersion']
    if extra.key?('TargetRubyVersion') && parse['ruby_version'] &&
       extra['TargetRubyVersion'].to_f != parse['ruby_version'].to_f
      flags << 'ruby_version_mismatch'
    end
    extra.delete('TargetRubyVersion')
    flags << 'all_cops_by_default' if extra.key?('EnabledByDefault') || extra.key?('DisabledByDefault')
    extra.delete('EnabledByDefault')
    extra.delete('DisabledByDefault')

    all = { 'DisabledByDefault' => true, 'SuggestExtensions' => false, 'TargetRubyVersion' => ruby }
    all['ParserEngine'] = 'parser_prism' if parse['parser_engine'] == 'parser_prism'
    all.merge!(extra)

    hash = {}
    hash['plugins'] = [PLUGIN] if PLUGIN
    hash['AllCops'] = all
    flags << 'symbols_stringified' if rec['config'].to_s.include?('$sym')
    # A nil in the spec's config means "unset"; in a file it would fail
    # validation for styles, so leave the default in place instead.
    # A key the spec's config leaves out (or sets to nil) reads as nil in the
    # spec. In a file, `Key: ~` unsets the default, which reads the same,
    # except for EnforcedStyle* keys, which fail validation when nil: those
    # keep their default and flag the example.
    cop_section = cfg['cop'].reject { |k, v| v.nil? && style_key?(k) }
    flags << 'nil_config_values' if cop_section.size != cfg['cop'].size
    missing = Array(rec['cop_missing_keys']) - METADATA_KEYS
    flags << 'custom_config' if missing.any? { |k| style_key?(k) }
    missing.reject { |k| style_key?(k) }.each { |k| cop_section[k] = nil } if unset
    flags << 'custom_config' if !unset && !missing.empty?
    hash[cop] = { 'Enabled' => true }.merge(cop_section)

    flags << 'hash_param_merged' if hash_merge_changes?(cop_section, default_for(cop))

    # Other cops the cop under test looked up, and whether the spec's config
    # had them enabled. A spec's config does not set DisabledByDefault, so a
    # cop it does not mention counts as enabled there.
    queried = (rec['queried_cops'] || {}).reject { |name, _| name == cop || !name.include?('/') }
    others = cfg['others'].dup
    queried.each { |name, enabled| others[name] ||= {} if enabled && known_section?(name) }

    others.each do |key, section|
      unless known_section?(key)
        flags << "dropped_unknown_section:#{key}"
        next
      end
      unless section.is_a?(Hash)
        flags << "dropped_non_hash_section:#{key}"
        next
      end
      if key.include?('/')
        # The spec saw only the keys its config gave this cop; unset the rest.
        absent = if cfg['others'].key?(key)
                   Array(rec.dig('others_missing_keys', key))
                 else
                   default_for(key).keys
                 end
        absent -= METADATA_KEYS + PATH_KEYS
        flags << 'other_cop_defaults' if absent.any? { |k| style_key?(k) }
        section = section.reject { |k, v| v.nil? && style_key?(k) }
        if unset
          absent.reject { |k| style_key?(k) }.each { |k| section[k] = nil unless section.key?(k) }
        elsif !absent.empty?
          flags << 'other_cop_defaults'
        end
      else
        section = section.compact
      end
      if key.include?('/')
        # Other cops are only data for the cop under test; they never run.
        # Under DisabledByDefault a cop that a config mentions is enabled, so
        # say Enabled: false, or, where the spec had the cop enabled, keep
        # Enabled: true (what the cop under test sees) but exclude every file
        # so it reports nothing.
        enabled = queried.key?(key) ? queried[key] : section['Enabled'] == true
        flags << 'hash_param_merged' if hash_merge_changes?(section, default_for(key))
        if enabled
          section['Enabled'] = true
          section['Exclude'] = ['**/*']
          flags << 'other_cop_enabled'
        else
          next if section.except('Enabled').compact.empty?

          section['Enabled'] = false
        end
      else
        flags << 'department_enabled' if section.delete('Enabled') == true
        next if section.empty?
      end
      hash[key] = section
    end
    [hash, flags]
  end

  def style_key?(key)
    key.start_with?('Enforced', 'Supported')
  end

  def default_for(name)
    RuboCop::ConfigLoader.default_configuration.to_h[name] || {}
  end

  # RuboCop deep-merges hash-valued parameters into the defaults, so a spec
  # value that drops default sub-keys cannot be written as a config file.
  def hash_merge_changes?(section, default)
    section.any? do |key, value|
      value.is_a?(Hash) && default[key].is_a?(Hash) && deep_merge(default[key], value) != value
    end
  end

  def deep_merge(base, derived)
    base.merge(derived) { |_k, a, b| a.is_a?(Hash) && b.is_a?(Hash) ? deep_merge(a, b) : b }
  end

  def lockfile_for(rec)
    gems = rec['gem_versions']
    return nil if gems.nil? || gems.empty?

    specs = gems.sort.map { |name, version| "    #{name} (#{version})\n" }.join
    deps = gems.keys.sort.map { |name| "  #{name}\n" }.join
    "GEM\n  remote: https://rubygems.org/\n  specs:\n#{specs}\n" \
      "PLATFORMS\n  ruby\n\nDEPENDENCIES\n#{deps}\nBUNDLED WITH\n   #{BUNDLED_WITH}\n"
  end

  # Candidate relative paths for an example that names no file, best first:
  # the plain stem, then one synthesized from each Include pattern of the cop.
  def candidates(stem, include_patterns)
    list = ["#{stem}.rb"]
    Array(include_patterns).each do |pattern|
      next unless pattern.is_a?(String)

      path = pattern.gsub('**/', '').gsub('**', 'x').gsub(/\{([^},]*)[^}]*\}/, '\1')
                    .gsub(/\[[^\]]*\]/, 'a').gsub('*', stem).tr('?', 'x')
      path = path.delete_prefix('/')
      path += '.rb' if File.extname(path).empty? && path.end_with?(stem)
      list << path unless path.empty? || path.end_with?('/')
    end
    list.uniq
  end

  def skip_reason(rec)
    case rec['kind']
    when 'inspect_source', 'autocorrect_source'
      return 'smoke_test' if rec['description'].include?('does not crash on smoke test')
      return 'unannotated_example_failed' unless rec['example_status'] == 'passed'
    when 'correction_source'
      return 'unannotated_example_failed' unless rec['example_status'] == 'passed'
    end
    return 'pending_example' if rec['pending']
    return 'inprocess_error' if rec['inprocess'] == 'error'
    return 'inprocess_assertion_failed' if rec['inprocess'] == 'fail'
    return 'no_cop_under_test' if rec['cop'].nil?
    # Development-only cops: `rubocop` loads them only with
    # `require: rubocop/cop/internal_affairs`, and they are not shipped behavior.
    return 'internal_affairs_cop' if rec['cop'].start_with?('InternalAffairs/')
    return 'unregistered_cop' unless rec['registered']
    return 'no_source' if rec['source'].nil?
    return 'no_config' if rec['config'].nil?

    nil
  end
end

include Generate # rubocop:disable Style/MixinUsage

suite_root = File.join(out_root, suite)
FileUtils.rm_rf(suite_root)
FileUtils.mkdir_p(suite_root)
# The suite root holds no examples. Its config only applies to the run as a
# whole (file discovery, and the pending-cops notice, which it silences).
File.write(File.join(suite_root, '.rubocop.yml'),
           "# Generated by bench/specs/generate.rb. Each example dir has its own config.\n" \
           "AllCops:\n  DisabledByDefault: true\n  SuggestExtensions: false\n")

records = File.foreach(records_path).map { |l| JSON.parse(l) }
records.sort_by! { |r| id_key(r) }

skipped = []
kept = []
records.each do |rec|
  reason = skip_reason(rec)
  if reason.nil?
    begin
      rec['_config'], rec['_flags'] = config_for(rec)
      if rec['expected'].nil?
        # inspect_source/autocorrect_source: the example passed with these.
        rec['expected'] = rec['inprocess_offenses'].to_a.map { |o| o.except('cop') }
        rec['_flags'] << 'expected_from_inprocess'
      end
      rec['_yaml'] = YAML.dump(rec['_config'])
      rec['_lock'] = lockfile_for(rec)
      rec['_source'] = bytes(rec['source'])
      if rec['file']
        clean = Pathname.new(rec['file']).cleanpath.to_s
        if clean.start_with?('..') || clean == '.'
          reason = 'file_path_escapes'
        elsif RESERVED.include?(File.basename(clean))
          reason = 'reserved_file_name'
        else
          rec['_file'] = clean
        end
      end
    rescue ArgumentError => e
      reason = 'unserializable_config'
      rec['_error'] = e.message
    end
  end
  if reason
    skipped << rec.merge('_reason' => reason)
  else
    kept << rec
  end
end

# Exact duplicates (same cop, config, file name, source, expectation and
# correction), e.g. from shared examples included twice, are kept once.
seen = {}
duplicates = 0
kept.select! do |rec|
  key = Digest::SHA256.hexdigest(Marshal.dump([rec['cop'], rec['_yaml'], rec['_lock'],
                                               rec['_file'], rec['_source'], rec['expected'],
                                               rec['correction']]))
  if seen[key]
    duplicates += 1
    seen[key]['_duplicates'] = (seen[key]['_duplicates'] || 0) + 1
    false
  else
    seen[key] = rec
  end
end

# Several expect_* calls in one example with different file names share one
# cop instance in the spec (e.g. Lint/DuplicateMethods across files); split
# into separate files of one run they interact with every other file instead.
multi_file = kept.group_by { |r| [r['example_id'], r['cop']] }.select do |_k, rs|
  rs.map { |r| r['_file'] }.uniq.size > 1
end.values.flatten.to_h { |r| [r.object_id, true] }
CROSS_FILE_COPS = %w[Lint/DuplicateMethods].freeze

manifest = []
config_errors = Hash.new(0)

def write_config(dir, yaml, lock)
  FileUtils.mkdir_p(dir)
  File.write(File.join(dir, '.rubocop.yml'), yaml)
  File.write(File.join(dir, 'Gemfile.lock'), lock) if lock
end

# Loads the config as `rubocop` would and builds the team it would run,
# which also runs each enabled cop's own validate_config: a config that
# fails here would abort the whole directory run.
def load_config(dir, cop_class)
  config = RuboCop::ConfigLoader.configuration_from_file(File.join(dir, '.rubocop.yml'), check: true)
  RuboCop::Cop::Team.mobilize(RuboCop::Cop::Registry.global, config, {})
  [config, cop_class.new(config)]
end

header = "# Generated by bench/specs/generate.rb. Runs only the cop under test.\n"

kept.group_by { |r| r['cop'] }.sort.each do |cop_name, recs|
  cop_dir = snake(cop_name)
  cop_class = RuboCop::Cop::Registry.global.find_by_cop_name(cop_name)
  groups = recs.group_by { |r| [r['_yaml'], r['_lock']] }
  ordered = groups.each_with_index.sort_by { |(_k, rs), i| [-rs.size, i] }.map(&:first)
  counter = 0
  ordered.each_with_index do |((yaml_body, lock), group_recs), gi|
    rel_group = ordered.size == 1 ? cop_dir : File.join(cop_dir, format('g%02d', gi + 1))
    group_dir = File.join(suite_root, rel_group)
    yaml = header + yaml_body.delete_prefix("---\n")
    write_config(group_dir, yaml, lock)
    extra_flags = []
    begin
      begin
        config, cop = load_config(group_dir, cop_class)
      rescue StandardError, SystemExit
        conservative, extra_flags = config_for(group_recs.first, unset: false)
        raise if YAML.dump(conservative) == yaml_body

        extra_flags += ['unset_defaults_rejected']
        yaml = header + YAML.dump(conservative).delete_prefix("---\n")
        write_config(group_dir, yaml, lock)
        config, cop = load_config(group_dir, cop_class)
      end
    rescue StandardError, SystemExit => e
      msg = "#{e.class}: #{e.message.lines.first.to_s.strip}"
      config_errors[msg[0, 120]] += group_recs.size
      group_recs.each { |r| skipped << r.merge('_reason' => 'invalid_config', '_error' => msg) }
      FileUtils.rm_rf(group_dir)
      next
    end
    claimed = {}
    claim = lambda do |rel|
      parts = rel.split('/')
      return false if claimed[rel]
      return false if (1...parts.size).any? { |n| claimed[parts.first(n).join('/')] == :file }

      claimed[rel] = :file
      (1...parts.size).each { |n| claimed[parts.first(n).join('/')] = :dir }
      true
    end
    group_recs.each do |rec|
      counter += 1
      stem = format('%04d', counter)
      flags = rec['_flags'] + extra_flags
      own_dir = nil
      if rec['_file']
        rel = rec['_file']
        unless claim.call(rel)
          own_dir = stem
          claim.call("#{stem}/.")
        end
      else
        include = config.for_cop(cop_name)['Include']
        picks = candidates(stem, include)
        rel = picks.find { |c| cop.relevant_file?(File.join(group_dir, c)) }
        unless rel
          rel = picks.first
          flags << 'path_not_relevant'
        end
        unless rel.include?(stem) && claim.call(rel)
          own_dir = stem
          claim.call("#{stem}/.")
        end
      end
      base = own_dir ? File.join(group_dir, own_dir) : group_dir
      config_dir = group_dir
      # A bare file name that collides (e.g. rubocop-rspec's default
      # example_spec.rb) can sit in NNNN/ under the group's config when that
      # does not change whether the cop looks at it; otherwise NNNN/ gets a
      # copy of the config so that paths stay relative to the same base.
      if own_dir && (rel.include?('/') ||
                     cop.relevant_file?(File.join(base, rel)) != cop.relevant_file?(File.join(group_dir, rel)))
        write_config(base, yaml, lock)
        config_dir = base
      end
      path = File.join(base, rel)
      FileUtils.mkdir_p(File.dirname(path))
      File.binwrite(path, rec['_source'])

      flags << 'inprocess_fail' if rec['inprocess'] == 'fail' || rec['example_status'] == 'failed'
      flags << 'stubs' unless rec['stubs'].to_a.empty?
      flags << 'cwd_changed' if rec['cwd']
      flags.concat(rec['meta'].to_a)
      flags << 'cop_options' if rec['cop_options']
      flags << rec['file_flag'] if rec['file_flag']
      flags << 'abbreviated_message' if rec['expected'].to_a.any? { |e| e['abbrev'] }
      flags << 'severity_asserted' if rec['severity']
      flags << 'multi_file_example' if multi_file[rec.object_id]
      flags << 'cross_file_cop' if CROSS_FILE_COPS.include?(cop_name)
      manifest << {
        'path' => path.delete_prefix("#{suite_root}/"),
        'cop' => cop_name,
        'config_dir' => config_dir.delete_prefix("#{suite_root}/"),
        'kind' => rec['kind'],
        'expected' => rec['expected'],
        'correction' => rec['no_corrections'] ? nil : rec['correction'],
        'no_corrections' => rec['no_corrections'] || false,
        'spec' => rec['spec'],
        'example_id' => rec['example_id'],
        'call_site' => rec['call_site'],
        'description' => rec['description'],
        'inprocess' => rec['inprocess'],
        'inprocess_offenses' => rec['inprocess_offenses'],
        'stubs' => rec['stubs'].to_a.empty? ? nil : rec['stubs'],
        'duplicates' => rec['_duplicates'] || 0,
        'flags' => flags.uniq.sort
      }.compact
    end
  end
end

# What a directory run from the suite root would actually inspect.
Dir.chdir(suite_root) do
  RuboCop::PathUtil.reset_pwd
  store = RuboCop::ConfigStore.new
  found = RuboCop::TargetFinder.new(store, {}).find([], :only_recognized_file_types)
                               .to_h { |f| [f.delete_prefix("#{suite_root}/"), true] }
  manifest.reject! do |entry|
    next false if found[entry['path']]

    skipped << { 'cop' => entry['cop'], 'spec' => entry['spec'], 'example_id' => entry['example_id'],
                 'call_site' => entry['call_site'], 'kind' => entry['kind'],
                 'file' => entry['path'], '_reason' => 'not_discoverable' }
    File.delete(File.join(suite_root, entry['path']))
    true
  end
  RuboCop::PathUtil.reset_pwd
end

# Drop directories left with only config in them.
Dir.glob(File.join(suite_root, '**/'), File::FNM_DOTMATCH).sort_by { |d| -d.size }.each do |dir|
  next if dir == "#{suite_root}/"

  entries = Dir.children(dir) - ['.rubocop.yml', 'Gemfile.lock']
  FileUtils.rm_rf(dir) if entries.empty?
end

manifest.sort_by! { |e| e['path'] }
File.open(File.join(out_root, "#{suite}.manifest.jsonl"), 'w') do |f|
  manifest.each { |e| f.puts(JSON.generate(e)) }
end
skipped.sort_by! { |r| [r['spec'].to_s, r['example_id'].to_s, r['seq'].to_i, r['_reason']] }
File.open(File.join(out_root, "#{suite}.skipped.jsonl"), 'w') do |f|
  skipped.each do |r|
    f.puts(JSON.generate({ 'reason' => r['_reason'], 'error' => r['_error'] || r['inprocess_error'],
                           'cop' => r['cop'], 'kind' => r['kind'], 'spec' => r['spec'],
                           'example_id' => r['example_id'], 'call_site' => r['call_site'],
                           'file' => r['file'] }.compact))
  end
end

summary = {
  'suite' => suite,
  'records' => records.size,
  'examples' => manifest.size,
  'duplicates_merged' => duplicates,
  'cops' => manifest.map { |e| e['cop'] }.uniq.size,
  'config_dirs' => manifest.map { |e| e['config_dir'] }.uniq.size,
  'expect_offense' => manifest.count { |e| e['kind'] == 'offense' },
  'expect_no_offenses' => manifest.count { |e| e['kind'] == 'no_offenses' },
  'with_correction' => manifest.count { |e| e['correction'] },
  'skipped' => skipped.group_by { |r| r['_reason'] }.transform_values(&:size).sort.to_h,
  'invalid_config_errors' => config_errors.sort_by { |_k, v| -v }.first(20).to_h,
  'flags' => manifest.flat_map { |e| e['flags'] }.tally.sort.to_h
}
File.write(File.join(out_root, "#{suite}.summary.json"), "#{JSON.pretty_generate(summary)}\n")
puts JSON.pretty_generate(summary.except('flags', 'invalid_config_errors'))
