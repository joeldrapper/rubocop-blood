# frozen_string_literal: true

# Run after script/build_ast.rb and a release build. Exercise the actual
# fork/socket/mapping path and compare the objects visible to a custom cop.
require 'open3'
require 'tmpdir'
require 'json'

ROOT = File.expand_path('..', __dir__)
PROGRAM = File.join(ROOT, 'target/release/rubocop-blood')
CONFIG = <<~YAML
  AllCops:
    TargetRubyVersion: 3.4
    NewCops: enable
  require: ./parity.rb
YAML
COP = <<~'RUBY'
  module RuboCop
    module Cop
      module Example
        class Parity < Base
          extend AutoCorrector
          def on_new_investigation
            ps = processed_source
            ref = RuboCop::ProcessedSource.new(ps.raw_source.dup, 3.4, ps.file_path, parser_engine: :parser_prism)
            a = signature(ps)
            b = signature(ref)
            return if a == b
            diff = a.zip(b).find { |x,y| x != y }
            add_offense(ps.buffer.source_range, message: "Mismatch #{diff.inspect[0,500]}")
          end

          def signature(ps)
            entries = [ps.diagnostics.map(&:message), ps.comments.map { |c| [c.text, range(c.loc.expression)] },
                       ps.tokens.map { |t| [t.type, t.text, range(t.pos)] }]
            ps.ast&.each_node do |n|
              fields = n.loc.instance_variables.reject { |v| v == :@node }.to_h { |v| [v, range(n.loc.instance_variable_get(v))] }
              entries << [n.class, n.type, n.children.map { |c| c.is_a?(::AST::Node) ? [c.type,c.parent.equal?(n)] : [c.class, c, c.frozen?] }, n.loc.class, fields]
            end
            entries
          end

          def range(loc)
            [loc.begin_pos,loc.end_pos] if loc
          end

          def on_send(node)
            return unless node.method?(:puts)
            add_offense(node.loc.selector, message: 'Use warn.') { |c| c.replace(node.loc.selector, 'warn') }
          end
        end
      end
    end
  end
RUBY

# Reuse one mapping. An unsupported file must never see the previous tree,
# even if it has the same length. Include smaller files after larger ones.
FILES = {
  'a.rb' => "puts 123\n",
  'b.rb' => "puts /x/\n",
  'c.rb' => <<~'RUBY',
    # frozen_string_literal: true
    module M
      class C < ::Foo::Bar
        N = 1
        def self.call(a, b=1, *args, x:, y: true, **opts, &block)
          a.b = b
          x[1] = y
          @foo ||= x[1]
          super(a, *args, **opts)
          yield(x)
          puts "hello #{x}" if a && y
          return (a && y) || @foo
        end
        def hello
          f = ->(a) { a ? "one" : nil }
          items = [1, :two, {foo: false}]
          items.map { |i| f.call(i) }.each(&:to_s)
          if foo; puts @foo; else; bar; end
          puts 1 unless a
          super
        end
      end
    end
  RUBY
  'd.rb' => "puts 'é'\r\n",
  'e.rb' => "puts 'line\ntwo'\n",
  'f.rb' => "# check\nputs :ok # comment\n",
  'g.rb' => "puts(\n"
}.freeze

def inspect_files(shared, *args)
  env = {
    'RUBOCOP_BLOOD_CONFIG_HELPER' => File.join(ROOT, 'ruby/config_helper.rb'),
    'RUBOCOP_BLOOD_WORKER' => nil, 'RUBOCOP_BLOOD_RUBY_FLAGS' => nil,
    'RUBOCOP_BLOOD_WORKERS' => '1', 'RUBOCOP_BLOOD_FORK' => '1',
    'RUBOCOP_BLOOD_STATS' => '1', 'RUBOCOP_BLOOD_SHARED_AST' => shared ? '1' : '0'
  }
  out, err, status = Open3.capture3(env, PROGRAM, '-c', 'config.yml', '--only', 'Example/Parity', '-f', 'json', *args)
  abort err unless [0, 1].include?(status.exitstatus)
  abort err if err.include?('occurred while') || (shared && !err.include?('shared AST:'))
  files = JSON.parse(out).fetch('files')
  files.each do |file|
    mismatch = file['offenses'].find { |o| o['message'].start_with?('Mismatch') }
    abort "#{file['path']} #{mismatch['message']}" if mismatch
  end
  [out, status.exitstatus, err]
end

corpus = ARGV.map { |path| File.expand_path(path) }
Dir.mktmpdir('shared-ast') do |dir|
  Dir.chdir(dir) do
    File.write('config.yml', CONFIG)
    File.write('parity.rb', COP)
    FILES.each { |path, text| File.write(path, text) }
    normal = inspect_files(false, *FILES.keys)
    shared = inspect_files(true, *FILES.keys)
    abort shared.last unless shared.last.include?('shared AST: 3/7 inspections')
    abort 'Offenses differ' unless normal.first(2) == shared.first(2)
    corrections = [false, true].map do |sharing|
      FILES.each { |path, text| File.write(path, text) }
      fixed = inspect_files(sharing, '-A', *FILES.keys.reject { |path| path == 'g.rb' })
      abort fixed.last unless fixed[1].zero?
      changed = FILES.keys.to_h { |path| [path, File.binread(path)] }
      [fixed.first(2), changed]
    end
    abort 'Corrections differ' unless corrections.first == corrections.last
    corrections.last.last.each do |path, text|
      next if path == 'g.rb'
      abort "Incorrect correction to #{path}: #{text.inspect}" unless text.include?('warn ') && !text.include?('puts ')
    end
    puts 'Shared trees, fallback, source maps, comments, tokens and autocorrection agree.'
    puts inspect_files(true, *corpus).last.lines.grep(/shared AST/) unless corpus.empty?
  end
end

# Exercise the reader directly as well. The CLI never deliberately sends a
# broken mapping. Force a Ruby exception in the middle of a native build and
# make sure the next one works, even if GC runs at each allocation.
require 'tempfile'
require 'rubocop'
require_relative '../ruby/shared_ast'

Tempfile.create do |file|
  file.binmode
  ast = RuboCopBloodWorker::SharedAST.new(file)
  builder = RuboCop::AST::BuilderPrism.new
  buffer = Parser::Source::Buffer.new('example.rb', source: 'puts')
  # nil, :puts, send(nil, :puts) with a selector and expression
  absent = 0xffffffff
  words = [0, 2, 0, 4, 24, 2, 10, 5, absent, 0, 0, 4, absent, 0, absent, 0, 0, 4]
  file.write([11, 0, 0x41535402, words.size, *words].pack('V*'))
  file.flush
  read = ->(seq) { ast.during(seq, 'example.rb', 'puts') { ast.build(buffer, builder) } }
  abort 'Accepted a stale mapping' if read.call(10)
  builder.define_singleton_method(:n) { |*| raise 'test callback error' }
  abort 'Accepted a failed build' if read.call(11)
  builder.singleton_class.send(:remove_method, :n)
  stress = GC.stress
  begin
    GC.stress = true
    node = read.call(11)&.first
  ensure
    GC.stress = stress
  end
  abort 'Build failed under GC stress' unless node.is_a?(RuboCop::AST::SendNode) && node.method?(:puts) && node.source == 'puts'
  file.truncate(18)
  abort 'Accepted a truncated mapping' if read.call(11)
  puts 'Sequence, error recovery, GC stress and truncation checks passed.'
end
