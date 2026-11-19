# Writes the cop list of the installed rubocop 1.92.3, in registry order, with
# each cop's `Enabled` value from config/default.yml (and `Preview: Enabled`).
gem 'rubocop', '1.92.3'
require 'rubocop'
cfg = RuboCop::ConfigLoader.default_configuration
out = RuboCop::Cop::Registry.global.names.reject { |n| n.start_with?('Test/') }.map do |n|
  c = cfg[n] || {}
  prev = c['Preview'].is_a?(Hash) && c['Preview'].key?('Enabled') ? c['Preview']['Enabled'].to_s : '-'
  "#{n}\t#{c['Enabled']}\t#{prev}"
end
File.write(ARGV[0], "# rubocop 1.92.3 cops in registry order: name, Enabled, Preview Enabled\n" + out.join("\n") + "\n")
