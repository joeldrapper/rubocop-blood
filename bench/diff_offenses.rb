# frozen_string_literal: true

# Compares two RuboCop `--format json` outputs offense by offense.
#
#   ruby bench/diff_offenses.rb EXPECTED.json ACTUAL.json [--cop NAME] [--root DIR] [--show N]
#
# EXPECTED is usually upstream rubocop, ACTUAL rubocop-native. Paths are
# resolved against --root (default: cwd) so relative and absolute paths
# compare equal. Compared fields: cop_name, severity, message, correctable,
# and the whole location hash. With --cop, only that cop's offenses count.
# Exits 0 when there are no diffs, 1 otherwise.
require 'json'

args = ARGV.dup
opts = { show: 20, root: Dir.pwd }
files = []
until args.empty?
  a = args.shift
  case a
  when '--cop' then opts[:cop] = args.shift
  when '--root' then opts[:root] = args.shift
  when '--show' then opts[:show] = Integer(args.shift)
  else files << a
  end
end
abort 'usage: diff_offenses.rb EXPECTED.json ACTUAL.json [--cop NAME] [--root DIR] [--show N]' unless files.size == 2

def load(path, opts)
  JSON.parse(File.read(path))['files'].each_with_object({}) do |f, h|
    key = File.expand_path(f['path'], opts[:root])
    offs = f['offenses']
    offs = offs.select { |o| o['cop_name'] == opts[:cop] } if opts[:cop]
    h[key] = offs.map do |o|
      loc = o['location']
      [loc['start_line'], loc['start_column'], loc['last_line'], loc['last_column'], loc['length'],
       o['cop_name'], o['severity'], o['message'], o['correctable']]
    end.sort
  end
end

expected = load(files[0], opts)
actual = load(files[1], opts)
missing = []
extra = []
(expected.keys | actual.keys).sort.each do |path|
  e = expected.fetch(path, [])
  a = actual.fetch(path, [])
  next if e == a

  (e - a).each { |o| missing << [path, o] }
  (a - e).each { |o| extra << [path, o] }
  # Duplicates differing only in count.
  if (e - a).empty? && (a - e).empty?
    missing << [path, [:count_mismatch, e.size, a.size]]
  end
end
total = expected.values.sum(&:size)
puts "expected offenses: #{total}, actual: #{actual.values.sum(&:size)}, " \
     "files: #{expected.size}/#{actual.size}"
puts "missing (in expected, not actual): #{missing.size}"
missing.first(opts[:show]).each { |p, o| puts "  - #{p}: #{o.inspect}" }
puts "extra (in actual, not expected): #{extra.size}"
extra.first(opts[:show]).each { |p, o| puts "  + #{p}: #{o.inspect}" }
exit(missing.empty? && extra.empty? ? 0 : 1)
