# frozen_string_literal: true

module RuboCop
  module Cop
    module Custom
      class Thing < Base
        def on_send(node); end
      end
    end
  end
end
