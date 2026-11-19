# frozen_string_literal: true

# Measures upstream RuboCop's per-cop cost on a directory.
#
#   ruby bench/cop_cost.rb OUT.json [rubocop args...]
#
# Runs RuboCop in-process (forces --no-parallel --cache false) with
# Commissioner#with_cop_error_handling wrapped, so every callback a cop
# receives (on_* node callbacks, on_new_investigation, on_investigation_end,
# forces' investigate) is timed and charged to that cop or force. Parse time
# (ProcessedSource#parse, i.e. Parser/Prism + rubocop-ast) and whole-file time
# (Runner#process_file) are timed too; "other" is file time minus both.
# The clock calls add overhead per callback, so read shares, not absolutes.
require 'json'
require 'rubocop'

module CopCost
  TIMES = Hash.new(0)
  CALLS = Hash.new(0)
  STATS = Hash.new(0)

  def self.now = Process.clock_gettime(Process::CLOCK_MONOTONIC, :nanosecond)

  module Commissioner
    private

    def with_cop_error_handling(cop, node = nil, &)
      t = CopCost.now
      super
    ensure
      key = cop.is_a?(RuboCop::Cop::Force) ? "force:#{cop.class.name.split('::').last}" : cop.class.cop_name
      CopCost::TIMES[key] += CopCost.now - t
      CopCost::CALLS[key] += 1
    end
  end

  module ProcessedSource
    private

    def parse(...)
      t = CopCost.now
      super
    ensure
      CopCost::STATS['parse_ns'] += CopCost.now - t
    end
  end

  module Runner
    private

    def process_file(file)
      t = CopCost.now
      super
    ensure
      CopCost::STATS['file_ns'] += CopCost.now - t
      CopCost::STATS['files'] += 1
    end
  end
end

RuboCop::Cop::Commissioner.prepend(CopCost::Commissioner)
RuboCop::ProcessedSource.prepend(CopCost::ProcessedSource)
RuboCop::Runner.prepend(CopCost::Runner)

out = ARGV.shift
t0 = CopCost.now
status = RuboCop::CLI.new.run(['--no-parallel', '--cache', 'false', '--format', 'quiet', *ARGV])
wall = CopCost.now - t0
cops_ns = CopCost::TIMES.sum { |k, v| k.start_with?('force:') ? 0 : v }
forces_ns = CopCost::TIMES.sum { |k, v| k.start_with?('force:') ? v : 0 }
File.write(out, JSON.pretty_generate(
  'rubocop_version' => RuboCop::Version::STRING,
  'exit_status' => status,
  'wall_ns' => wall,
  'files' => CopCost::STATS['files'],
  'file_ns' => CopCost::STATS['file_ns'],
  'parse_ns' => CopCost::STATS['parse_ns'],
  'cops_ns' => cops_ns,
  'forces_ns' => forces_ns,
  'per_cop' => CopCost::TIMES.sort_by { |_, v| -v }.to_h { |k, v| [k, { 'ns' => v, 'calls' => CopCost::CALLS[k] }] }
))
