# frozen_string_literal: true

# Prints vendor/rubocop/autocorrect.json: what the corrector needs to know
# about core cop classes. `supported` lists the cops whose class
# `support_autocorrect?` (`extend AutoCorrector`); `incompatible` maps a cop
# to its class's `autocorrect_incompatible_with`.
#
#   ruby ruby/gen_autocorrect_meta.rb > vendor/rubocop/autocorrect.json

gem 'rubocop', '1.92.3'
require 'rubocop'
require 'json'

cops = RuboCop::Cop::Registry.global.cops.reject { |c| c.department == :Test }
supported = cops.select(&:support_autocorrect?).map(&:cop_name)
incompatible = cops.filter_map do |c|
  list = c.autocorrect_incompatible_with.map(&:cop_name)
  [c.cop_name, list] unless list.empty?
end.sort.to_h
puts JSON.pretty_generate('rubocop_version' => RuboCop::Version::STRING, 'supported' => supported.sort,
                          'incompatible' => incompatible)
