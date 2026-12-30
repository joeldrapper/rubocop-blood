# frozen_string_literal: true

# Loaded only in a forked worker's parent, before accepting any requests.
require 'rbconfig'
require_relative "../libexec/#{RUBY_PLATFORM}/#{RbConfig::CONFIG.fetch('ruby_version')}/rubocop_blood_ast"

module RuboCopBloodWorker
  class SharedAST
    # Slot numbers are shared with src/bridge/ast.blood and the extension.
    Map = Parser::Source::Map
    MAPS = [Map, Map::Collection, Map::Send, Map::Constant, Map::Variable,
            Map::Operator, Map::Definition, Map::MethodDefinition,
            Map::Keyword, Map::Condition, Map::Ternary].freeze
    TYPES = %i[begin send csend str sym int array hash pair const lvar ivar
               lvasgn ivasgn self nil true false module class def defs args
               arg block block_pass cbase casgn or_asgn optarg restarg kwarg kwoptarg
               kwrestarg blockarg splat kwsplat and or zsuper super yield return if dstr].freeze

    def initialize(file)
      @file = file
      @hits = 0
      @requests = 0
    end

    def during(seq, path, source)
      previous = Thread.current[:rubocop_blood_ast]
      @requests += 1
      @seq, @path, @source = seq, path, source
      Thread.current[:rubocop_blood_ast] = self
      yield
    ensure
      Thread.current[:rubocop_blood_ast] = previous
      @source = @path = nil
    end

    def build(buffer, builder)
      return unless builder.instance_of?(RuboCop::AST::BuilderPrism)
      return unless buffer.name == @path && buffer.source.encoding == Encoding::UTF_8 && buffer.source.ascii_only? && buffer.source == @source

      comments = []
      slots = [nil, buffer, buffer.source, Parser::Source::Range, Array, builder,
               Parser::Source::Comment, comments, *MAPS, :[], :[]=, '=', :lambda, *TYPES]
      ast = RuboCopBloodAST.build(@file.fileno, @seq, slots)
      return unless ast

      @hits += 1
      [ast, comments]
    rescue StandardError
      # Unsupported shapes and construction errors take the normal parser.
      nil
    end

    def report
      warn "rubocop-blood shared AST: #{@hits}/#{@requests} inspections" if ENV['RUBOCOP_BLOOD_STATS'] && @requests.positive?
    end
  end
end
