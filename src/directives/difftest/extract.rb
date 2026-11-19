# Extracts <<~RUBY heredoc bodies from spec files into numbered .rb files.
out = ARGV.shift
Dir.mkdir(out) unless Dir.exist?(out)
n = 0
ARGV.each do |spec|
  lines = File.readlines(spec)
  i = 0
  while i < lines.size
    if lines[i] =~ /<<~(RUBY|SOURCE)\b/
      tag = Regexp.last_match(1)
      body = []
      i += 1
      while i < lines.size && lines[i].strip != tag
        body << lines[i]
        i += 1
      end
      indent = body.reject { |l| l.strip.empty? }.map { |l| l[/\A */].size }.min || 0
      text = body.map { |l| l.strip.empty? ? "\n" : l[indent..] }
      text = text.reject { |l| l =~ /\A\s*\^/ || l =~ /\A\s*_\{/ }
      text = text.join.gsub(/%\{\w+\}/, 'x')
      n += 1
      File.write(File.join(out, format('s%04d_%s.rb', n, File.basename(spec, '_spec.rb'))), text)
    end
    i += 1
  end
end
puts n
