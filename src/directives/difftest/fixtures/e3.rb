# rubocop:disable Lint/RedundantCopDisableDirective
x = 1 # rubocop:disable Style/For
# rubocop:enable Lint/RedundantCopDisableDirective
y = 2 # rubocop:disable Style/For
# rubocop:disable Style, Layout/LineLength
z = "a"
# rubocop:enable Style, Layout/LineLength

# rubocop:disable all
w = 1
# rubocop:enable all
# rubocop:disable all
# rubocop:disable Style/NumericLiterals
v = 1
# rubocop:enable all
# rubocop:disable Style/StringLiterals
# rubocop:disable Style/StringLiterals
u = 'a'
# rubocop:enable Style/StringLiterals
t = 1 # rubocop:disable Style/NumericLiterals, Style/StringLiterals, Lint/UselessAssignment
s = 1 # rubocop:disable Style/NumericLiterals,Style/StringLiterals   -- reason
r = 1 # rubocop:disable Style/StringLiterals some free text
# rubocop:disable Style/StringLiterals, Layout/LineLength free text
p x, y, z, w, v, u, t, s, r
# rubocop:enable Style/StringLiterals, Layout/LineLength
puts 1 # rubocop:disable Lint/Debugger, Style/For
puts 2 # rubocop:disable Metrics
puts 3 # rubocop:disable Lint
q = "x" # rubocop:todo Style/StringLiterals
# rubocop:disable Style/Copyright
p q
