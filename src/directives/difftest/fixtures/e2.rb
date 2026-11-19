# rubocop:disable Style/FrozenStringLiteralComment

# rubocop:push -Style/For +Style/Copyright
for x in [1] do puts x end
# rubocop:pop

# rubocop:disable-next Style/For, Lint/Void -- loops are fine here
for y in [2] do puts y end

# rubocop:todo-next Style/NumericLiterals
z = 100000

# rubocop:next -Style/For +Style/NumericLiterals
for w in [3] do puts w end
q = 1 # rubocop:disable-next Style/For

# rubocop:disable Style/NumericLiterals
# rubocop:enable-next Style/NumericLiterals
a = 2000000
b = 3000000
# rubocop:enable Style/NumericLiterals

# rubocop:disable-next Layout/LineLength

c = 1

def foo
  bar
  # rubocop:disable-next Style/RescueStandardError
rescue
  nil
end

def baz
  # rubocop:disable-next Lint/UselessAssignment
  v = 1
rescue StandardError => e
  raise e
ensure
  puts v
end

x = <<~EOS
  text
EOS
# rubocop:disable-next Style/StringLiterals
y = foo(<<~A, "b")
  heredoc
A
puts x, y, z, q, a, b, c
# rubocop:disable-next Style/For
