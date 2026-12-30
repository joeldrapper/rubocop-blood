# frozen_string_literal: true

require 'rbconfig'

# Use the gem platform rather than RUBY_PLATFORM, which includes the
# Darwin kernel version and would tie each Mac build to a single OS.
module RuboCopBloodAST
  def self.platform
    host = Gem::Platform.local
    "#{host.cpu}-#{host.os}"
  end

  def self.files(target = platform)
    config = RbConfig::CONFIG
    dir = "libexec/#{target}/#{config.fetch('ruby_version')}"
    ["#{dir}/rubocop_blood_ast.#{config.fetch('DLEXT')}", "#{dir}/librubocop_blood_tree.#{config.fetch('SOEXT')}"]
  end
end
