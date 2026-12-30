# frozen_string_literal: true

# Build the worker extension for this CRuby ABI. The release job also
# cross-compiles the Intel Mac gem on Apple silicon.
require 'fileutils'
require 'tmpdir'
require 'shellwords'
require_relative '../ruby/ast_extension'

root = File.expand_path('..', __dir__)
cfg = RbConfig::CONFIG
abort 'This extension requires 64-bit CRuby' unless RUBY_ENGINE == 'ruby' && [0].pack('J').size == 8
host = RuboCopBloodAST.platform
platform = ARGV.fetch(0, host)
abort "Cannot build #{platform} on #{host}" unless platform == host ||
  (host == 'arm64-darwin' && platform == 'x86_64-darwin')

target = []
flags = %w[-fPIC -Wl,-rpath,$ORIGIN]
if platform.end_with?('-darwin')
  cpu = platform.split('-').first
  target = ['--target', cpu == 'arm64' ? 'macos-arm64' : 'macos-x64']
  flags = ['-arch', cpu, '-undefined', 'dynamic_lookup', '-Wl,-rpath,@loader_path']
end

Dir.chdir(File.join(root, 'ext/shared_ast'))
extension, library = RuboCopBloodAST.files(platform)
destination = File.join(root, File.dirname(extension))
FileUtils.mkdir_p(destination)
Dir.mktmpdir('blood-ast-') do |tmp|
  # Blood supports cdylib on all four platforms, including Intel Macs.
  # The shim resolves the library relative to itself after gem installation.
  decoder = File.join(tmp, File.basename(library))
  system('blood', 'build', '--release', *target, '--emit', 'cdylib', '--emit-header',
         File.join(tmp, 'exports.h'), '-o', decoder, exception: true)
  output = File.join(tmp, File.basename(extension))
  system(*Shellwords.split(cfg.fetch('LDSHARED')), '-O3', "-I#{tmp}",
         "-I#{cfg.fetch('rubyhdrdir')}", "-I#{cfg.fetch('rubyarchhdrdir')}",
         'shim.c', "-L#{tmp}", '-lrubocop_blood_tree', *flags, '-o', output, exception: true)
  FileUtils.mv([decoder, output], destination)
end
