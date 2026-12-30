# frozen_string_literal: true

require_relative 'lib/rubocop/blood/version'
require_relative 'ruby/ast_extension'

# Built by script/build_gem.rb, which compiles libexec/rubocop-blood for the
# platform first.
Gem::Specification.new do |spec|
  spec.name = 'rubocop-blood'
  spec.version = RuboCop::Blood::VERSION
  spec.platform = ENV.fetch('GEM_PLATFORM')
  spec.authors = ['Joel Drapper']
  spec.summary = "A fast, compiled replacement for RuboCop's command line."
  spec.description = "Runs RuboCop #{RuboCop::Blood::RUBOCOP_VERSION}'s cops natively: the same configuration, " \
                     'offenses and corrections in a fraction of the time. Cops from plugins still run in Ruby.'
  spec.homepage = 'https://github.com/joeldrapper/rubocop-blood'
  spec.license = 'MIT'
  spec.required_ruby_version = '>= 4.0'
  spec.files = %w[
    LICENSE README.md THIRD-PARTY-NOTICES.md exe/rubocop-blood lib/rubocop-blood.rb
    lib/rubocop/blood/version.rb libexec/rubocop-blood ruby/config_helper.rb ruby/worker.rb
    ruby/ast_extension.rb ruby/shared_ast.rb
  ]
  spec.files.concat(RuboCopBloodAST.files(spec.platform.to_s))
  spec.bindir = 'exe'
  spec.executables = ['rubocop-blood']
  spec.metadata['rubygems_mfa_required'] = 'true'

  spec.add_dependency 'rubocop', RuboCop::Blood::RUBOCOP_VERSION
end
