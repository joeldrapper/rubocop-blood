# Dumps upstream's directive state for each file listed in ARGV[0] as JSON
# lines into ARGV[1]. MODE=bounds only dumps comment-only lines and
# statement bounds (no cops run).
gem 'rubocop', '1.92.3'
require 'rubocop'
require 'json'

MODE = ENV.fetch('MODE', 'full')
VERSION = ENV.fetch('TARGET', '2.7').to_f
config = RuboCop::ConfigLoader.default_configuration
registry = RuboCop::Cop::Registry.global.filter_by_badge({}) { |b| b.department != :Test }
INF = ->(x) { x.is_a?(Float) && x.infinite? ? (x.positive? ? 'inf' : '-inf') : x }

def pos(ps, p)
  b = ps.buffer
  [b.line_for_position(p), b.column_for_position(p)]
end

out = File.open(ARGV[1], 'w')
File.readlines(ARGV[0], chomp: true).each do |path|
  src = File.binread(path).force_encoding('UTF-8')
  rec = { path: path }
  begin
    ps = RuboCop::ProcessedSource.new(src, VERSION, path)
    ps.config = config
    ps.registry = registry
    cc = ps.comment_config
    rec[:valid] = ps.valid_syntax?
    rec[:comments] = ps.comments.map { |c| [c.loc.line, c.loc.column, c.text] }
    only = (1..ps.lines.size).select { |l| cc.comment_only_line?(l) }
    rec[:comment_only] = only
    rec[:lines] = ps.lines.size
    if ps.ast
      rec[:bounds] = (1..ps.lines.size).filter_map do |l|
        next unless only.include?(l - 1) && !only.include?(l)
        b = cc.statement_scope_after(l - 1)
        b && [l, b.begin, b.end]
      end
    end
    if MODE == 'full'
      rec[:ranges] = cc.cop_disabled_line_ranges.map { |cop, rs| [cop, rs.map { |r| [INF[r.begin], INF[r.end]] }] }
      rec[:detached] = cc.detached_next_directives.map(&:line_number)
      rec[:opt_in] = cc.opt_in_cops.to_a.sort
      rec[:extra] = cc.extra_enabled_comments.map { |c, names| [c.loc.line, names] }
      team = RuboCop::Cop::Team.mobilize(registry, config, ignore_disable_comments: true)
      raw = team.investigate(ps).offenses
      rec[:raw] = raw.map do |o|
        [o.cop_name, *pos(ps, o.location.begin_pos), *pos(ps, o.location.end_pos),
         !cc.cop_enabled_at_lines?(o.cop_name, o.location.first_line, o.location.last_line)]
      end
      cop = RuboCop::Cop::Lint::RedundantCopDisableDirective.new(config, { autocorrect: true }, raw)
      comm = RuboCop::Cop::Commissioner.new([cop], [], raise_error: true)
      report = comm.investigate(ps)
      rec[:redundant] = report.offenses.map do |o|
        [o.message, *pos(ps, o.location.begin_pos), *pos(ps, o.location.end_pos), o.status.to_s]
      end
      corrector = report.correctors.compact.first
      rec[:corrected] = corrector.rewrite if corrector && !corrector.empty?
    end
  rescue StandardError, SyntaxError => e
    rec[:error] = "#{e.class}: #{e.message}"
  end
  out.puts JSON.generate(rec)
end
out.close
