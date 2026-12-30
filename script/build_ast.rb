# frozen_string_literal: true

# Build the optional CRuby extension for the current Ruby and host.
require 'fileutils'
require 'rbconfig'
require 'tmpdir'
require 'shellwords'

root = File.expand_path('..', __dir__)
cfg = RbConfig::CONFIG
abort 'This extension requires 64-bit CRuby' unless RUBY_ENGINE == 'ruby' && [0].pack('J').size == 8
Dir.chdir(File.join(root, 'ext/shared_ast'))
destination = File.join(root, 'libexec', RUBY_PLATFORM, cfg.fetch('ruby_version'))
FileUtils.mkdir_p(destination)
Dir.mktmpdir('blood-ast-') do |tmp|
  archive = File.join(tmp, 'libast.a')
  system('blood', 'build', '--release', '--emit', 'staticlib', '--emit-header',
         File.join(tmp, 'exports.h'), '-o', archive, exception: true)
  output = "rubocop_blood_ast.#{cfg.fetch('DLEXT')}"
  flags = RUBY_PLATFORM.include?('darwin') ? %w[-undefined dynamic_lookup] : %w[-fPIC -pthread -ldl -lm]
  system(*Shellwords.split(cfg.fetch('LDSHARED')), '-O3', "-I#{tmp}",
         "-I#{cfg.fetch('rubyhdrdir')}", "-I#{cfg.fetch('rubyarchhdrdir')}",
         'shim.c', archive, *flags, '-o', File.join(tmp, output), exception: true)
  FileUtils.mv(File.join(tmp, output), File.join(destination, output))
end
