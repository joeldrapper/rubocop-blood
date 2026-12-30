# frozen_string_literal: true

# Records what `rubocop _1.92.3_` prints for argument vectors that end before
# any file is inspected, into cases.json next to this script. The test in
# src/cli/difftest_tests.blood replays every case through
# `rn.cli.parse_with` and compares stdout, stderr and the exit status byte
# for byte.
#
#   ruby src/cli/difftest/record.rb          # re-record (about a minute, 2 jobs)
#
# Each case runs in a fresh empty directory (plus the case's `files`), with
# stdin from /dev/null and RUBOCOP_OPTS, POSIXLY_CORRECT and CLICOLOR_FORCE
# cleared unless the case sets them. A case marked `loose` is one where
# upstream prints a Ruby backtrace; only the status and the message line are
# compared.

require 'json'
require 'open3'
require 'tmpdir'

def c(*args, env: {}, files: {}, loose: false)
  { 'args' => args, 'env' => env, 'files' => files, 'loose' => loose }
end

COLOR = { 'CLICOLOR_FORCE' => '1' }.freeze

CASES = [
  # --help and the other officious switches
  c('--help'), c('-h'), c('--he'), c('-he'), c('--help=x'), c('--HELP'),
  c('--help', env: COLOR), c('--no-color', '--help', env: COLOR),
  c('--foo', '--help'), c('--help', '--foo'),
  c('--*-completion-bash=--fo'), c('--*-completion-bash=-'), c('--*-completion-bash=--no-c'),
  c('--*-completion-bash=-l'), c('--*-completion-bash=x'), c('--*-completion-bash'),
  c('--*-completion-zsh'), c('--*-completion-zsh=rubocop'), c('--*'),
  # version
  c('-v'), c('--version'), c('--vers'), c('-V'), c('--verbose-version'), c('--verb'),
  c('-v', '-V'), c('--ver'), c('-v', '--show-cops'), c('--version', '--lsp', '--mcp'),
  c('-v', '--show-docs-url'), c('--explain', 'Foo', '-v'), c('--list-enabled-cops-for', 'x', '--lsp'),
  c('--show-cops', '-v'),
  # invalid and ambiguous options
  c('--foo'), c('--onyl'), c('--excpet'), c('--formt'), c('--foo=bar'), c('--no-lint'),
  c('--verison'), c('--disable-pending', '-v'), c('-z'), c('-e'), c('-m'), c('-p'), c('-i'), c('-n'),
  c('-R'), c('-l3'), c('-lD3'), c('--auto'), c('--d-o-f'), c('--display-only-fail'),
  c('--ONLY'), c('--Lint', '-v'), c('--lint=yes'), c('-F=x'), c('--no-color=x'),
  c('--no-preview=1'), c('--=x'), c('---x'),
  # missing arguments
  c('-f'), c('--format'), c('-fj', '-c'), c('--config'), c('-s'), c('--stdin'), c('-Ff'),
  c('--cache-root'), c('--explain'), c('--fail-level'), c('--exclude-limit'), c('-o'), c('-C'),
  c('--list-enabled-cops-for'), c('--plugin'), c('-r'),
  # invalid argument values
  c('--fail-level=X'), c('--fail-level', 'x'), c('--fail-level='), c('--fail-level', ''),
  c('--fail-level', 'w', '-v'), c('--fail-level', 'A', '-v'), c('--fail-level=Warning'),
  c('--fail-level=autocorrect', '--fail-level=xyz'), c('--fail-level', 'conv', '-v'),
  c('--max-offenses-per-cop', '0'), c('--max-offenses-per-cop=0'),
  c('--max-offenses-per-cop', 'abc'), c('--max-offenses-per-cop', '3', '-v'),
  c('--max-offenses-per-cop=3abc'), c('--max-offenses-per-cop', "x\n4", '-v'),
  c('--exclude-limit', 'x', '--auto-gen-config'), c('--exclude-limit=x', '--auto-gen-config'),
  # OptionsValidator
  c('--only'), c('--except'), c('--only', '-v'), c('--only', 'Lint/RedundantCopDisableDirective'),
  c('--only=RedundantCopDisableDirective'), c('--except', 'Syntax'), c('--except=Lint/Syntax,Style'),
  c('--only=', '-v'), c('--onl=x', '-v'), c('-C', 'maybe'), c('--cache=yes'),
  c('--exclude-limit', '3'), c('--offense-counts'), c('--no-auto-gen-timestamp'),
  c('--auto-gen-only-exclude'), c('-a', '-A'), c('--autocorrect', '--autocorrect-all', env: COLOR),
  c('--diff', '-a', '-A'), c('--disable-uncorrectable'), c('--display-only-failed'),
  c('--display-only-failed', '-f', 'ju'), c('--display-only-failed', '--format', 'junit',
                                             '--display-only-correctable'),
  c('-a', '--display-only-correctable'), c('--diff', '--display-only-safe-correctable'),
  c('--lsp', '--editor-mode'), c('--diff', '--auto-gen-config'), c('--changed', '--stdin', 'x.rb'),
  c('--stdin', 'x.rb', '--changed'), c('--changed=HEAD', '--stdin', 'a.rb'),
  c('--enable-all-cops', '--disable-all-cops'), c('--cache', 'false', '--cache-root', 'x'),
  c('--stdin', 'a.rb', 'b.rb'), c('-sx.rb', '-v'), c('-x', '-A', '-v'),
  c('-P', '--cache', 'false', '-v'), c('-P', '-F', '-v'), c('--memory', '-P', '-v'),
  c('-P', '--no-parallel', '-F', '-v'), c('--only', env: COLOR),
  c('--changed', 'lib', '-v', files: { 'lib/x.rb' => '' }),
  # deprecated spellings
  c('--auto-correct', '-v'), c('--safe-auto-correct', '--auto-correct-all'),
  c('--auto-correct-all', '-v'), c('--auto-correct', '-v', env: COLOR),
  c('--no-color', '--auto-correct', '-v', env: COLOR),
  # server pre-pass
  c('--start-server', '--stop-server'), c('--server', '--no-server'), c('--no-detach'),
  c('--stop-server', 'a', 'b'), c('--server-status', '--no-detach'),
  c('--restart-server', '--cache-root', 'd', 'x', 'y'), c('--no-server', '--no-detach'),
  c('--start-server', '--stop-server', env: COLOR),
  # default arguments, POSIXLY_CORRECT, --
  c(env: { 'RUBOCOP_OPTS' => '--foo' }), c(env: { 'RUBOCOP_OPTS' => '-v' }),
  c('-V', env: { 'RUBOCOP_OPTS' => '-v' }), c(env: { 'RUBOCOP_OPTS' => "-v '" }, loose: true),
  c('-V', files: { '.rubocop' => "-v\n" }), c(files: { '.rubocop' => '--only' }),
  c('-v', files: { '.rubocop' => '--onyl' }, env: { 'RUBOCOP_OPTS' => '--foo' }),
  c('-v', 'foo.rb', '--bar', env: { 'POSIXLY_CORRECT' => '1' }), c('-v', '--', '--bar'),
  # --regenerate-todo reads the command recorded in .rubocop_todo.yml
  c('--regenerate-todo', '--diff'),
  c('--regenerate-todo', '-v',
    files: { '.rubocop_todo.yml' => "# This configuration was generated by\n# `rubocop --exclude-limit 3`\n" }),
  c('--regenerate-todo', '-v',
    files: { '.rubocop_todo.yml' => "# This configuration was generated by\n# `rubocop -a --display-only-correctable`\n" })
].freeze

def run_case(kase)
  Dir.mktmpdir('rubocop-cli-diff') do |dir|
    kase['files'].each do |path, content|
      full = File.join(dir, path)
      FileUtils.mkdir_p(File.dirname(full))
      File.write(full, content)
    end
    env = { 'RUBOCOP_OPTS' => nil, 'POSIXLY_CORRECT' => nil, 'CLICOLOR_FORCE' => nil }
    env.merge!(kase['env'])
    out, err, status = Open3.capture3(env, 'rubocop', '_1.92.3_', *kase['args'],
                                      chdir: dir, stdin_data: '')
    if out.include?('Inspecting ') || out.include?('files inspected')
      abort "case #{kase['args'].inspect} reached inspection; pick another vector"
    end
    kase.merge('stdout' => out, 'stderr' => err, 'status' => status.exitstatus)
  end
end

require 'fileutils'
queue = Queue.new
CASES.each_with_index { |k, i| queue << [k, i] }
results = Array.new(CASES.size)
Array.new(2) do
  Thread.new do
    loop do
      kase, i = queue.pop(true)
      results[i] = run_case(kase)
    rescue ThreadError
      break
    end
  end
end.each(&:join)

File.write(File.join(__dir__, 'cases.json'), "#{JSON.pretty_generate(results)}\n")
puts "recorded #{results.size} cases"
