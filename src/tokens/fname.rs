//! Lexer states of the Parser gem that Prism's tokens do not show, read off
//! the AST: `expr_fname` (the method names of `def`, `alias` and `undef`)
//! and local variable reads (`expr_end` rather than `expr_arg`).

use ruby_prism::{AliasMethodNode, DefNode, LocalVariableReadNode, Node, UndefNode, Visit};

struct Names(Vec<usize>);

impl Names {
    fn symbol(&mut self, n: &Node<'_>) {
        if let Some(sym) = n.as_symbol_node() {
            if sym.opening_loc().is_none() {
                self.0.push(sym.content_loc().start() as usize);
            }
        }
    }
}

impl<'pr> Visit<'pr> for Names {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.0.push(node.name_loc().start() as usize);
        ruby_prism::visit_def_node(self, node);
    }
    fn visit_alias_method_node(&mut self, node: &AliasMethodNode<'pr>) {
        self.symbol(&node.new_name());
        self.symbol(&node.old_name());
        ruby_prism::visit_alias_method_node(self, node);
    }
    fn visit_undef_node(&mut self, node: &UndefNode<'pr>) {
        for n in node.names().iter() {
            self.symbol(&n);
        }
        ruby_prism::visit_undef_node(self, node);
    }
}

/// Sorted byte offsets of those names in the parsed source.
pub fn positions(root: &Node<'_>) -> Vec<usize> {
    let mut v = Names(Vec::new());
    v.visit(root);
    v.0.sort_unstable();
    v.0
}

struct Lvars(Vec<usize>);

impl<'pr> Visit<'pr> for Lvars {
    fn visit_local_variable_read_node(&mut self, node: &LocalVariableReadNode<'pr>) {
        self.0.push(node.location().start() as usize);
    }
}

/// Sorted byte offsets of the local variable reads in the parsed source.
pub fn lvar_reads(root: &Node<'_>) -> Vec<usize> {
    let mut v = Lvars(Vec::new());
    v.visit(root);
    v.0.sort_unstable();
    v.0
}
