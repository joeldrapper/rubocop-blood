# frozen_string_literal: true

# Generates tests/fixtures/corrector/cases.json: random corrections run
# through upstream's Corrector (Parser's TreeRewriter with RuboCop's policy),
# for the differential unit test in src/corrector_tests.blood.
#
#   ruby ruby/gen_corrector_cases.rb > tests/fixtures/corrector/cases.json
#
# Each case is a source and a list of correctors (each a list of calls); the
# correctors are merged in order the way Team#collate_corrections does
# (a corrector that clobbers is dropped). Expected: for each corrector
# whether building it raised, and the final rewritten source.

require 'rubocop'
require 'json'

srand(Integer(ENV.fetch('SEED', '20261119')))
TEXTS = ['', 'x', 'yy', '(', ')', ' ', "\n"].freeze

def random_call(len)
  b = rand(0..len)
  e = rand(b..[len, b + rand(0..4)].min)
  case rand(6)
  when 0 then ['replace', b, e, TEXTS.sample]
  when 1 then ['remove', b, e]
  when 2 then ['insert_before', b, e, TEXTS.sample]
  when 3 then ['insert_after', b, e, TEXTS.sample]
  when 4 then ['wrap', b, e, TEXTS.sample, TEXTS.sample]
  else ['replace', b, e, '']
  end
end

def apply_call(corrector, buffer, call)
  kind, b, e, *args = call
  range = Parser::Source::Range.new(buffer, b, e)
  corrector.public_send(kind, range, *args)
end

cases = Array.new(Integer(ENV.fetch('N', '1200'))) do
  len = rand(0..12)
  src = Array.new(len) { ('a'..'z').to_a.sample }.join
  buffer = Parser::Source::Buffer.new('(t)', source: src)
  team = RuboCop::Cop::Corrector.new(buffer)
  correctors = Array.new(rand(1..4)) do
    calls = Array.new(rand(1..5)) { random_call(len) }
    c = RuboCop::Cop::Corrector.new(buffer)
    raised = false
    calls.each do |call|
      apply_call(c, buffer, call)
    rescue Parser::ClobberingError
      raised = true
      break
    end
    merged = false
    unless raised
      begin
        team.merge!(c)
        merged = true
      rescue Parser::ClobberingError
        merged = false
      end
    end
    { 'calls' => calls, 'raised' => raised, 'merged' => merged }
  end
  { 'src' => src, 'correctors' => correctors, 'result' => team.rewrite,
    'replacements' => team.as_replacements.map { |r, t| [r.begin_pos, r.end_pos, t] } }
end
puts JSON.generate(cases)
