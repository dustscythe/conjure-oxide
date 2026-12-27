use crate::passes::comprehensions::membership::lower_guarded_membership_generator;
use crate::types::function::graph::defined;
use crate::types::matrix::bubble::entry_exists;
use conjure_cp::ast::{
    AbstractLiteral, Expression as Expr, Metadata, Moo, ReturnType, SymbolTable, Typeable,
};
use conjure_cp::rule_engine::{ApplicationResult, register_rule};
use conjure_cp::{essence_expr, into_matrix_expr};

/// Lower iteration over a set to finite-domain iteration guarded by membership.
///
/// Applies equally when the source is a compile-time constant (e.g. `i <- {1,2}`): the
/// `in`-membership condition this produces is exactly as correct there as for a decision-variable
/// source, and no other rule actually constant-folds a comprehension whose `ExpressionGenerator`
/// source is constant but whose return expression is not (every native/via-solver comprehension
/// expander explicitly declines to run at all while an `ExpressionGenerator` qualifier remains,
/// so a constant-sourced one that never reaches this rule would otherwise be stuck permanently,
/// surfacing much later as "top-level and must be flattened" once it reaches the solver adaptor
/// unexpanded -- this is exactly what `A subsetEq B` desugars into, `and([ i in B | i <- A ])`).
#[register_rule("Base", 8600, [Comprehension])]
fn lower_set_expression_generator(expr: &Expr, _: &SymbolTable) -> ApplicationResult {
    lower_guarded_membership_generator(
        expr,
        |source| matches!(source.return_type(), ReturnType::Set(_)),
        // Nothing encloses a generator source to expand it first. Without this check,
        // `i <- {1 / x}` would generate no values when `x` is 0, instead of being undefined.
        source_defined,
    )
}

/// When the set a generator iterates over is defined, or nothing if no check is known to be needed.
///
/// `source = source` would say the same, but comparing two sets iterates over them, which asks for
/// this check again without end. Each check here is about a smaller expression than its source.
fn source_defined(source: &Expr) -> Option<Expr> {
    if source.is_safe_resolving_lettings() {
        return None;
    }
    let all = |checks: Vec<Expr>| match checks.len() {
        0 | 1 => checks.into_iter().next(),
        _ => Some(Expr::And(
            Metadata::new(),
            Moo::new(into_matrix_expr![checks]),
        )),
    };
    source.with_resolved(|source| match source {
        Expr::AbstractLiteral(_, AbstractLiteral::Set(members)) => all(members
            .iter()
            .filter(|member| !member.is_safe_resolving_lettings())
            .filter_map(|member| match member.return_type() {
                ReturnType::Set(_) => source_defined(member),
                _ => Some(essence_expr!(&member = &member)),
            })
            .collect()),
        Expr::Union(_, a, b) | Expr::Intersect(_, a, b) | Expr::Difference(_, a, b) => all([a, b]
            .into_iter()
            .filter_map(|set| source_defined(set))
            .collect()),
        Expr::Image(_, function, argument)
            if matches!(
                function.return_type(),
                ReturnType::Function(..) | ReturnType::Sequence(_)
            ) =>
        {
            Some(defined(function, argument))
        }
        Expr::UnsafeIndex(_, matrix, indices) => entry_exists(matrix, indices),
        _ => None,
    })?
}

#[cfg(test)]
mod tests {
    use super::*;
    use conjure_cp::ast::{
        Atom, DeclarationPtr, Domain, Metadata, Moo, Reference, SetAttr, SymbolTablePtr,
        comprehension::{ComprehensionBuilder, ComprehensionQualifier},
    };
    use conjure_cp::{domain_int, range};

    #[test]
    fn set_generator_becomes_domain_generator_with_membership_guard() {
        let parent = SymbolTablePtr::new();
        let set = DeclarationPtr::new_find(
            "set".into(),
            Domain::set(SetAttr::new_max_size(2), domain_int!(1..2)),
        );
        parent.write().insert(set.clone());

        let mut builder = ComprehensionBuilder::new(parent);
        builder =
            builder.expression_generator("element".into(), Expr::from(Reference::new(set.clone())));
        let old_ptr = builder
            .generator_symboltable()
            .read()
            .lookup_local(&"element".into())
            .unwrap();
        let comprehension = builder.with_return_value(Expr::from(Reference::new(old_ptr)));
        let rewritten = lower_set_expression_generator(
            &Expr::Comprehension(Metadata::new(), Moo::new(comprehension)),
            &SymbolTable::new(),
        )
        .unwrap()
        .new_expression;

        let Expr::Comprehension(_, rewritten) = rewritten else {
            panic!("expected a comprehension");
        };
        let [
            ComprehensionQualifier::Generator { ptr },
            ComprehensionQualifier::Condition(Expr::In(_, member, source)),
        ] = rewritten.qualifiers.as_slice()
        else {
            panic!("expected a domain generator followed by membership");
        };
        assert_eq!(ptr.domain(), Some(domain_int!(1..2)));
        assert_eq!(member.as_ref(), &Expr::from(Reference::new(ptr.clone())));
        assert_eq!(source.as_ref(), &Expr::from(Reference::new(set)));
        assert_eq!(
            rewritten.return_expression,
            Expr::from(Reference::new(ptr.clone()))
        );
    }

    #[test]
    fn constant_set_generator_becomes_domain_generator_with_membership_guard() {
        use conjure_cp::ast::{AbstractLiteral, Literal};

        let constant_set = Expr::Atomic(
            Metadata::new(),
            Atom::Literal(Literal::AbstractLiteral(AbstractLiteral::Set(vec![
                Literal::Int(1),
                Literal::Int(2),
            ]))),
        );

        let mut builder = ComprehensionBuilder::new(SymbolTablePtr::new());
        builder = builder.expression_generator("element".into(), constant_set.clone());
        let old_ptr = builder
            .generator_symboltable()
            .read()
            .lookup_local(&"element".into())
            .unwrap();
        let comprehension = builder.with_return_value(Expr::from(Reference::new(old_ptr)));
        let rewritten = lower_set_expression_generator(
            &Expr::Comprehension(Metadata::new(), Moo::new(comprehension)),
            &SymbolTable::new(),
        )
        .expect("should lower a constant-sourced expression generator too")
        .new_expression;

        let Expr::Comprehension(_, rewritten) = rewritten else {
            panic!("expected a comprehension");
        };
        let [
            ComprehensionQualifier::Generator { .. },
            ComprehensionQualifier::Condition(Expr::In(_, _, source)),
        ] = rewritten.qualifiers.as_slice()
        else {
            panic!("expected a domain generator followed by membership");
        };
        assert_eq!(source.as_ref(), &constant_set);
    }

    #[test]
    fn or_skip_operator_with_a_constant_source_preserves_membership() {
        use conjure_cp::ast::{AbstractLiteral, Literal, ac_operators::ACOperatorKind};

        let constant_set = Expr::Atomic(
            Metadata::new(),
            Atom::Literal(Literal::AbstractLiteral(AbstractLiteral::Set(vec![
                Literal::Int(1),
                Literal::Int(2),
            ]))),
        );

        let mut builder = ComprehensionBuilder::new(SymbolTablePtr::new());
        builder = builder.expression_generator("element".into(), constant_set);
        let old_ptr = builder
            .generator_symboltable()
            .read()
            .lookup_local(&"element".into())
            .unwrap();
        let mut comprehension = builder.with_return_value(Expr::from(Reference::new(old_ptr)));
        comprehension.skip_operator = Some(ACOperatorKind::Or);

        assert!(
            lower_set_expression_generator(
                &Expr::Comprehension(Metadata::new(), Moo::new(comprehension)),
                &SymbolTable::new(),
            )
            .is_ok()
        );
    }
}
