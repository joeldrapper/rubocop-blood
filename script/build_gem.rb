# frozen_string_literal: true

# Builds the gem for a platform into pkg/.
#
#   ruby script/build_gem.rb arm64-darwin
#
# The macOS platforms build on a Mac. The Linux ones build on Linux with
# clang, lld and the platform's musl-dev, into a static binary that runs on
# any distribution.
require 'fileutils'

ROOT = File.expand_path('..', __dir__)
# The oldest macOS that Blood can target.
MACOS = { 'MACOSX_DEPLOYMENT_TARGET' => '14.4' }.freeze
# Blood's default for x86-64 needs AVX2.
ANY_CPU = { 'BLOOD_CPU' => 'generic' }.freeze
TARGETS = {
  'arm64-darwin' => ['macos-arm64', MACOS],
  'x86_64-darwin' => ['macos-x64', MACOS],
  'aarch64-linux' => ['aarch64-unknown-linux-musl', ANY_CPU],
  'x86_64-linux' => ['x86_64-unknown-linux-musl', ANY_CPU]
}.freeze

platform = ARGV.fetch(0) { abort "usage: ruby script/build_gem.rb #{TARGETS.keys.join('|')}" }
target, env = TARGETS.fetch(platform) { abort "no such platform: #{platform}" }

Dir.chdir(ROOT)
FileUtils.mkdir_p(%w[libexec pkg])
program = 'libexec/rubocop-blood'
FileUtils.rm_f(program)
system(env, 'blood', 'build', '--release', '--target', target, '-o', program, exception: true)
# The CLI is static on Linux. The extension runs inside the host's Ruby
# and links against the host ABI, even when the CLI targets musl.
system(env, RbConfig.ruby, 'script/build_ast.rb', platform, exception: true)
FileUtils.chmod(0o755, [program, 'exe/rubocop-blood'])
load File.join(ROOT, 'lib/rubocop/blood/version.rb')
gem = "pkg/rubocop-blood-#{RuboCop::Blood::VERSION}-#{platform}.gem"
system({ 'GEM_PLATFORM' => platform }, 'gem', 'build', 'rubocop-blood.gemspec', '--output', gem, exception: true)
