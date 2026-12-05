//! Mixins shared by native cops (upstream `RuboCop::Cop::<Mixin>`).

pub mod alignment;
pub mod allowed_identifiers;
pub mod allowed_methods;
pub mod code_length;
pub mod configurable_formatting;
pub mod configurable_naming;
pub mod configurable_numbering;
pub mod empty_lines_around_body;
pub mod first_element_line_break;
pub mod forbidden_pattern;
pub mod method_complexity;
pub mod multiline_element_indentation;
pub mod multiline_element_line_breaks;
pub mod multiline_expression_indentation;
pub mod multiline_literal_brace_layout;
pub mod preceding_following_alignment;
pub mod reparsed_equivalence;
pub mod space_after_punctuation;
pub mod space_before_punctuation;
pub mod surrounding_space;
pub mod variable_force;
