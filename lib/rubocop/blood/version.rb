# frozen_string_literal: true

module RuboCop
  module Blood
    # The RuboCop whose output this reproduces, and which runs the cops of plugins.
    RUBOCOP_VERSION = '1.92.3'
    # RuboCop's version, and a number for the releases that reproduce it.
    VERSION = "#{RUBOCOP_VERSION}.1"
  end
end
