# frozen_string_literal: true

# Stand-in for RuboCop's own spec/spec_helper.rb (tag v1.92.3), loaded by
# capture.rb in place of it. It sets up the same RSpec environment for cop
# specs, minus what cop specs do not need and the corpus run cannot install:
# webmock, pry, StrictWarnings, the MCP server helper (needs the `mcp` gem),
# and the examples.txt persistence file.

require 'rainbow'
Rainbow.enabled = false

require 'rubocop'
require 'rubocop/cop/internal_affairs'
require 'rubocop/server'

spec_dir = File.join(Dir.pwd, 'spec')
require File.join(spec_dir, 'core_ext/string')

ENV['RUBOCOP_CORE_DEVELOPMENT'] = 'true'

require 'rubocop/rspec/support'

Dir["#{spec_dir}/support/**/*.rb"].sort.each do |f|
  next if %w[mcp_helper.rb strict_warnings.rb].include?(File.basename(f))

  require f
end

RSpec.configure do |config|
  config.expect_with :rspec
  config.mock_with :rspec

  config.before(:suite) { RuboCop::Cop::Registry.global.freeze }
  config.after(:suite) { RuboCop::Cop::Registry.reset! }

  # Same filters as upstream's spec_helper with PARSER_ENGINE unset.
  config.filter_run_excluding broken_on: ->(env) { env == :parser }
end
