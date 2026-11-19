# rubocop:disable Style/For
x = 1 # rubocop:disable Style/NumericLiterals

# rubocop:disable Layout/LineLength, Style/StringLiterals
y = "a"
# rubocop:enable Layout/LineLength, Style/StringLiterals
puts x, y # rubocop:disable Style/For, Lint/Debugger, Style/NumericLiterals
