// Generated alongside `kind.rs`: one `Visit` method per node type, each
// recording the node in its own `visit_*` (so the nodes ruby-prism's
// visitor reaches through a typed field, which skip
// `visit_branch_node_enter`, are recorded too) and then walking its children
// in ruby-prism's own order. The enter hooks only note that `Visit::visit`
// (not a typed field) is about to reach the next node.

use super::Recorder;

impl<'pr> ruby_prism::Visit<'pr> for Recorder<'pr> {
    fn visit_branch_node_enter(&mut self, _node: ruby_prism::Node<'pr>) {
        self.generic = true;
    }

    fn visit_leaf_node_enter(&mut self, _node: ruby_prism::Node<'pr>) {
        self.generic = true;
    }

    fn visit_alias_global_variable_node(
        &mut self,
        node: &ruby_prism::AliasGlobalVariableNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_alias_global_variable_node(self, node);
        self.leave();
    }
    fn visit_alias_method_node(&mut self, node: &ruby_prism::AliasMethodNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_alias_method_node(self, node);
        self.leave();
    }
    fn visit_alternation_pattern_node(&mut self, node: &ruby_prism::AlternationPatternNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_alternation_pattern_node(self, node);
        self.leave();
    }
    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_and_node(self, node);
        self.leave();
    }
    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_arguments_node(self, node);
        self.leave();
    }
    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_array_node(self, node);
        self.leave();
    }
    fn visit_array_pattern_node(&mut self, node: &ruby_prism::ArrayPatternNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_array_pattern_node(self, node);
        self.leave();
    }
    fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_assoc_node(self, node);
        self.leave();
    }
    fn visit_assoc_splat_node(&mut self, node: &ruby_prism::AssocSplatNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_assoc_splat_node(self, node);
        self.leave();
    }
    fn visit_back_reference_read_node(&mut self, node: &ruby_prism::BackReferenceReadNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_back_reference_read_node(self, node);
        self.leave();
    }
    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_begin_node(self, node);
        self.leave();
    }
    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_block_argument_node(self, node);
        self.leave();
    }
    fn visit_block_local_variable_node(&mut self, node: &ruby_prism::BlockLocalVariableNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_block_local_variable_node(self, node);
        self.leave();
    }
    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_block_node(self, node);
        self.leave();
    }
    fn visit_block_parameter_node(&mut self, node: &ruby_prism::BlockParameterNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_block_parameter_node(self, node);
        self.leave();
    }
    fn visit_block_parameters_node(&mut self, node: &ruby_prism::BlockParametersNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_block_parameters_node(self, node);
        self.leave();
    }
    fn visit_break_node(&mut self, node: &ruby_prism::BreakNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_break_node(self, node);
        self.leave();
    }
    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_call_and_write_node(self, node);
        self.leave();
    }
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_call_node(self, node);
        self.leave();
    }
    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_call_operator_write_node(self, node);
        self.leave();
    }
    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_call_or_write_node(self, node);
        self.leave();
    }
    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_call_target_node(self, node);
        self.leave();
    }
    fn visit_capture_pattern_node(&mut self, node: &ruby_prism::CapturePatternNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_capture_pattern_node(self, node);
        self.leave();
    }
    fn visit_case_match_node(&mut self, node: &ruby_prism::CaseMatchNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_case_match_node(self, node);
        self.leave();
    }
    fn visit_case_node(&mut self, node: &ruby_prism::CaseNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_case_node(self, node);
        self.leave();
    }
    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_class_node(self, node);
        self.leave();
    }
    fn visit_class_variable_and_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableAndWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_class_variable_and_write_node(self, node);
        self.leave();
    }
    fn visit_class_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOperatorWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_class_variable_operator_write_node(self, node);
        self.leave();
    }
    fn visit_class_variable_or_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOrWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_class_variable_or_write_node(self, node);
        self.leave();
    }
    fn visit_class_variable_read_node(&mut self, node: &ruby_prism::ClassVariableReadNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_class_variable_read_node(self, node);
        self.leave();
    }
    fn visit_class_variable_target_node(
        &mut self,
        node: &ruby_prism::ClassVariableTargetNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_class_variable_target_node(self, node);
        self.leave();
    }
    fn visit_class_variable_write_node(&mut self, node: &ruby_prism::ClassVariableWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_class_variable_write_node(self, node);
        self.leave();
    }
    fn visit_constant_and_write_node(&mut self, node: &ruby_prism::ConstantAndWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_and_write_node(self, node);
        self.leave();
    }
    fn visit_constant_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantOperatorWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_operator_write_node(self, node);
        self.leave();
    }
    fn visit_constant_or_write_node(&mut self, node: &ruby_prism::ConstantOrWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_or_write_node(self, node);
        self.leave();
    }
    fn visit_constant_path_and_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathAndWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_path_and_write_node(self, node);
        self.leave();
    }
    fn visit_constant_path_node(&mut self, node: &ruby_prism::ConstantPathNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_path_node(self, node);
        self.leave();
    }
    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathOperatorWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_path_operator_write_node(self, node);
        self.leave();
    }
    fn visit_constant_path_or_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathOrWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_path_or_write_node(self, node);
        self.leave();
    }
    fn visit_constant_path_target_node(&mut self, node: &ruby_prism::ConstantPathTargetNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_path_target_node(self, node);
        self.leave();
    }
    fn visit_constant_path_write_node(&mut self, node: &ruby_prism::ConstantPathWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_path_write_node(self, node);
        self.leave();
    }
    fn visit_constant_read_node(&mut self, node: &ruby_prism::ConstantReadNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_read_node(self, node);
        self.leave();
    }
    fn visit_constant_target_node(&mut self, node: &ruby_prism::ConstantTargetNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_target_node(self, node);
        self.leave();
    }
    fn visit_constant_write_node(&mut self, node: &ruby_prism::ConstantWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_constant_write_node(self, node);
        self.leave();
    }
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_def_node(self, node);
        self.leave();
    }
    fn visit_defined_node(&mut self, node: &ruby_prism::DefinedNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_defined_node(self, node);
        self.leave();
    }
    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_else_node(self, node);
        self.leave();
    }
    fn visit_embedded_statements_node(&mut self, node: &ruby_prism::EmbeddedStatementsNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_embedded_statements_node(self, node);
        self.leave();
    }
    fn visit_embedded_variable_node(&mut self, node: &ruby_prism::EmbeddedVariableNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_embedded_variable_node(self, node);
        self.leave();
    }
    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_ensure_node(self, node);
        self.leave();
    }
    fn visit_error_recovery_node(&mut self, node: &ruby_prism::ErrorRecoveryNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_error_recovery_node(self, node);
        self.leave();
    }
    fn visit_false_node(&mut self, node: &ruby_prism::FalseNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_false_node(self, node);
        self.leave();
    }
    fn visit_find_pattern_node(&mut self, node: &ruby_prism::FindPatternNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_find_pattern_node(self, node);
        self.leave();
    }
    fn visit_flip_flop_node(&mut self, node: &ruby_prism::FlipFlopNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_flip_flop_node(self, node);
        self.leave();
    }
    fn visit_float_node(&mut self, node: &ruby_prism::FloatNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_float_node(self, node);
        self.leave();
    }
    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_for_node(self, node);
        self.leave();
    }
    fn visit_forwarding_arguments_node(&mut self, node: &ruby_prism::ForwardingArgumentsNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_forwarding_arguments_node(self, node);
        self.leave();
    }
    fn visit_forwarding_parameter_node(&mut self, node: &ruby_prism::ForwardingParameterNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_forwarding_parameter_node(self, node);
        self.leave();
    }
    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_forwarding_super_node(self, node);
        self.leave();
    }
    fn visit_global_variable_and_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableAndWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_global_variable_and_write_node(self, node);
        self.leave();
    }
    fn visit_global_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOperatorWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_global_variable_operator_write_node(self, node);
        self.leave();
    }
    fn visit_global_variable_or_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOrWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_global_variable_or_write_node(self, node);
        self.leave();
    }
    fn visit_global_variable_read_node(&mut self, node: &ruby_prism::GlobalVariableReadNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_global_variable_read_node(self, node);
        self.leave();
    }
    fn visit_global_variable_target_node(
        &mut self,
        node: &ruby_prism::GlobalVariableTargetNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_global_variable_target_node(self, node);
        self.leave();
    }
    fn visit_global_variable_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_global_variable_write_node(self, node);
        self.leave();
    }
    fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_hash_node(self, node);
        self.leave();
    }
    fn visit_hash_pattern_node(&mut self, node: &ruby_prism::HashPatternNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_hash_pattern_node(self, node);
        self.leave();
    }
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_if_node(self, node);
        self.leave();
    }
    fn visit_imaginary_node(&mut self, node: &ruby_prism::ImaginaryNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_imaginary_node(self, node);
        self.leave();
    }
    fn visit_implicit_node(&mut self, node: &ruby_prism::ImplicitNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_implicit_node(self, node);
        self.leave();
    }
    fn visit_implicit_rest_node(&mut self, node: &ruby_prism::ImplicitRestNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_implicit_rest_node(self, node);
        self.leave();
    }
    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_in_node(self, node);
        self.leave();
    }
    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_index_and_write_node(self, node);
        self.leave();
    }
    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_index_operator_write_node(self, node);
        self.leave();
    }
    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_index_or_write_node(self, node);
        self.leave();
    }
    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_index_target_node(self, node);
        self.leave();
    }
    fn visit_instance_variable_and_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableAndWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_instance_variable_and_write_node(self, node);
        self.leave();
    }
    fn visit_instance_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOperatorWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_instance_variable_operator_write_node(self, node);
        self.leave();
    }
    fn visit_instance_variable_or_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOrWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_instance_variable_or_write_node(self, node);
        self.leave();
    }
    fn visit_instance_variable_read_node(
        &mut self,
        node: &ruby_prism::InstanceVariableReadNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_instance_variable_read_node(self, node);
        self.leave();
    }
    fn visit_instance_variable_target_node(
        &mut self,
        node: &ruby_prism::InstanceVariableTargetNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_instance_variable_target_node(self, node);
        self.leave();
    }
    fn visit_instance_variable_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_instance_variable_write_node(self, node);
        self.leave();
    }
    fn visit_integer_node(&mut self, node: &ruby_prism::IntegerNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_integer_node(self, node);
        self.leave();
    }
    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
        self.leave();
    }
    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
        self.leave();
    }
    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_interpolated_string_node(self, node);
        self.leave();
    }
    fn visit_interpolated_symbol_node(&mut self, node: &ruby_prism::InterpolatedSymbolNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_interpolated_symbol_node(self, node);
        self.leave();
    }
    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_interpolated_x_string_node(self, node);
        self.leave();
    }
    fn visit_it_local_variable_read_node(
        &mut self,
        node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_it_local_variable_read_node(self, node);
        self.leave();
    }
    fn visit_it_parameters_node(&mut self, node: &ruby_prism::ItParametersNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_it_parameters_node(self, node);
        self.leave();
    }
    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_keyword_hash_node(self, node);
        self.leave();
    }
    fn visit_keyword_rest_parameter_node(
        &mut self,
        node: &ruby_prism::KeywordRestParameterNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_keyword_rest_parameter_node(self, node);
        self.leave();
    }
    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_lambda_node(self, node);
        self.leave();
    }
    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_local_variable_and_write_node(self, node);
        self.leave();
    }
    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
        self.leave();
    }
    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_local_variable_or_write_node(self, node);
        self.leave();
    }
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_local_variable_read_node(self, node);
        self.leave();
    }
    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_local_variable_target_node(self, node);
        self.leave();
    }
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_local_variable_write_node(self, node);
        self.leave();
    }
    fn visit_match_last_line_node(&mut self, node: &ruby_prism::MatchLastLineNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_match_last_line_node(self, node);
        self.leave();
    }
    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_match_predicate_node(self, node);
        self.leave();
    }
    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_match_required_node(self, node);
        self.leave();
    }
    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_match_write_node(self, node);
        self.leave();
    }
    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_module_node(self, node);
        self.leave();
    }
    fn visit_multi_target_node(&mut self, node: &ruby_prism::MultiTargetNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_multi_target_node(self, node);
        self.leave();
    }
    fn visit_multi_write_node(&mut self, node: &ruby_prism::MultiWriteNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_multi_write_node(self, node);
        self.leave();
    }
    fn visit_next_node(&mut self, node: &ruby_prism::NextNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_next_node(self, node);
        self.leave();
    }
    fn visit_nil_node(&mut self, node: &ruby_prism::NilNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_nil_node(self, node);
        self.leave();
    }
    fn visit_no_block_parameter_node(&mut self, node: &ruby_prism::NoBlockParameterNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_no_block_parameter_node(self, node);
        self.leave();
    }
    fn visit_no_keywords_parameter_node(
        &mut self,
        node: &ruby_prism::NoKeywordsParameterNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_no_keywords_parameter_node(self, node);
        self.leave();
    }
    fn visit_numbered_parameters_node(&mut self, node: &ruby_prism::NumberedParametersNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_numbered_parameters_node(self, node);
        self.leave();
    }
    fn visit_numbered_reference_read_node(
        &mut self,
        node: &ruby_prism::NumberedReferenceReadNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_numbered_reference_read_node(self, node);
        self.leave();
    }
    fn visit_optional_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_optional_keyword_parameter_node(self, node);
        self.leave();
    }
    fn visit_optional_parameter_node(&mut self, node: &ruby_prism::OptionalParameterNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_optional_parameter_node(self, node);
        self.leave();
    }
    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_or_node(self, node);
        self.leave();
    }
    fn visit_parameters_node(&mut self, node: &ruby_prism::ParametersNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_parameters_node(self, node);
        self.leave();
    }
    fn visit_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_parentheses_node(self, node);
        self.leave();
    }
    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_pinned_expression_node(self, node);
        self.leave();
    }
    fn visit_pinned_variable_node(&mut self, node: &ruby_prism::PinnedVariableNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_pinned_variable_node(self, node);
        self.leave();
    }
    fn visit_post_execution_node(&mut self, node: &ruby_prism::PostExecutionNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_post_execution_node(self, node);
        self.leave();
    }
    fn visit_pre_execution_node(&mut self, node: &ruby_prism::PreExecutionNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_pre_execution_node(self, node);
        self.leave();
    }
    fn visit_program_node(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_program_node(self, node);
        self.leave();
    }
    fn visit_range_node(&mut self, node: &ruby_prism::RangeNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_range_node(self, node);
        self.leave();
    }
    fn visit_rational_node(&mut self, node: &ruby_prism::RationalNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_rational_node(self, node);
        self.leave();
    }
    fn visit_redo_node(&mut self, node: &ruby_prism::RedoNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_redo_node(self, node);
        self.leave();
    }
    fn visit_regular_expression_node(&mut self, node: &ruby_prism::RegularExpressionNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_regular_expression_node(self, node);
        self.leave();
    }
    fn visit_required_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::RequiredKeywordParameterNode<'pr>,
    ) {
        self.enter(node.as_node());
        ruby_prism::visit_required_keyword_parameter_node(self, node);
        self.leave();
    }
    fn visit_required_parameter_node(&mut self, node: &ruby_prism::RequiredParameterNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_required_parameter_node(self, node);
        self.leave();
    }
    fn visit_rescue_modifier_node(&mut self, node: &ruby_prism::RescueModifierNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_rescue_modifier_node(self, node);
        self.leave();
    }
    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_rescue_node(self, node);
        self.leave();
    }
    fn visit_rest_parameter_node(&mut self, node: &ruby_prism::RestParameterNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_rest_parameter_node(self, node);
        self.leave();
    }
    fn visit_retry_node(&mut self, node: &ruby_prism::RetryNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_retry_node(self, node);
        self.leave();
    }
    fn visit_return_node(&mut self, node: &ruby_prism::ReturnNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_return_node(self, node);
        self.leave();
    }
    fn visit_self_node(&mut self, node: &ruby_prism::SelfNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_self_node(self, node);
        self.leave();
    }
    fn visit_shareable_constant_node(&mut self, node: &ruby_prism::ShareableConstantNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_shareable_constant_node(self, node);
        self.leave();
    }
    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_singleton_class_node(self, node);
        self.leave();
    }
    fn visit_source_encoding_node(&mut self, node: &ruby_prism::SourceEncodingNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_source_encoding_node(self, node);
        self.leave();
    }
    fn visit_source_file_node(&mut self, node: &ruby_prism::SourceFileNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_source_file_node(self, node);
        self.leave();
    }
    fn visit_source_line_node(&mut self, node: &ruby_prism::SourceLineNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_source_line_node(self, node);
        self.leave();
    }
    fn visit_splat_node(&mut self, node: &ruby_prism::SplatNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_splat_node(self, node);
        self.leave();
    }
    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_statements_node(self, node);
        self.leave();
    }
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_string_node(self, node);
        self.leave();
    }
    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_super_node(self, node);
        self.leave();
    }
    fn visit_symbol_node(&mut self, node: &ruby_prism::SymbolNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_symbol_node(self, node);
        self.leave();
    }
    fn visit_true_node(&mut self, node: &ruby_prism::TrueNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_true_node(self, node);
        self.leave();
    }
    fn visit_undef_node(&mut self, node: &ruby_prism::UndefNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_undef_node(self, node);
        self.leave();
    }
    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_unless_node(self, node);
        self.leave();
    }
    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_until_node(self, node);
        self.leave();
    }
    fn visit_when_node(&mut self, node: &ruby_prism::WhenNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_when_node(self, node);
        self.leave();
    }
    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_while_node(self, node);
        self.leave();
    }
    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_x_string_node(self, node);
        self.leave();
    }
    fn visit_yield_node(&mut self, node: &ruby_prism::YieldNode<'pr>) {
        self.enter(node.as_node());
        ruby_prism::visit_yield_node(self, node);
        self.leave();
    }
}
