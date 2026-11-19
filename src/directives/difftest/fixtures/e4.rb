x = 1 # rubocop:disable LineLength, line_length
# rubocop:disable Lint/LineLength
y = 2
# rubocop:enable Lint/LineLength
#rubocop:disable Style/For
z = 3
#  rubocop : enable   Style/For
# note # rubocop:disable Style/NumericLiterals
w = 100000
=begin
# rubocop:disable Style/NumericLiterals
=end
v = 200000
# # rubocop:disable Style/For
# rubocop:disable Style/RedundantCopDisableDirectiveTypo
# rubocop:disable Syntax
# rubocop:enable Syntax
# rubocop:disable Foo/Bar, Style/For
puts x, y, z, w, v
