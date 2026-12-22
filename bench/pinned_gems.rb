# frozen_string_literal: true

# The gems upstream runs with, as pinned in DECISIONS.md. A newer prism or
# rubocop-ast satisfies RuboCop 1.92.3's requirements too, so a plain
# `gem install rubocop` brings in whatever is current, and upstream then
# reports other syntax errors than the pinned release does.
#
#   ruby bench/pinned_gems.rb            check them (exit 1 on a mismatch)
#   ruby bench/pinned_gems.rb --install  install the missing ones first
module PinnedGems
  # In dependency order, so that installing one never pulls in a newer
  # version of the next.
  VERSIONS = {
    'regexp_parser' => '2.13.4',
    'parser' => '3.3.14.0',
    'prism' => '2.1.0',
    'rubocop-ast' => '1.53.0',
    'rubocop' => '1.92.3'
  }.freeze

  module_function

  # RubyGems activates the newest installed version that fits, except
  # rubocop itself, which the harness asks for by version.
  def mismatches
    VERSIONS.filter_map do |name, version|
      installed = Gem::Specification.find_all_by_name(name).map { |s| s.version.to_s }
      active = name == 'rubocop' && installed.include?(version) ? version : installed.max_by { Gem::Version.new(_1) }
      "#{name} #{active || '(none)'} instead of #{version}" unless active == version
    end
  end

  def check!
    wrong = mismatches
    return if wrong.empty?

    abort "upstream would run with #{wrong.join(', ')} (pinned in DECISIONS.md): run " \
          '`ruby bench/pinned_gems.rb --install` and uninstall any newer versions'
  end

  def install
    VERSIONS.each do |name, version|
      next if Gem::Specification.find_all_by_name(name, version).any?

      system('gem', 'install', '--no-document', '--conservative', name, '-v', version, exception: true)
    end
    Gem::Specification.reset
  end
end

if $PROGRAM_NAME == __FILE__
  PinnedGems.install if ARGV.include?('--install')
  PinnedGems.check!
end
