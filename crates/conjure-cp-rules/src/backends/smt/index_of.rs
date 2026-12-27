//! Positions of a value within a constant matrix, for representations that store a collection by
//! position. Z3 has no inverse lookup, so spell it out with arithmetic.

use conjure_cp::ast::{Expression as Expr, Literal, Metadata, Moo, SymbolTable, eval_constant};
use conjure_cp::rule_engine::{
    ApplicationError::RuleNotApplicable, ApplicationResult, RuleEffect, register_rule,
};
use conjure_cp::{essence_expr, into_matrix_expr};
use itertools::Itertools as _;

/// Compute the position of a value among distinct constants.
///
/// ```text
/// indexOf([4,5,6], x) ~~> x + -3
/// indexOf([2,5], x)   ~~> sum([toInt(x = 2) * 1, toInt(x = 5) * 2])
/// ```
///
/// The result for a value that is not in the matrix is never used: the rule that introduces
/// `indexOf` guards the lookup with membership in the matrix.
#[register_rule("Smt", 4000, [IndexOf])]
fn index_of_as_arithmetic(expr: &Expr, _: &SymbolTable) -> ApplicationResult {
    let Expr::IndexOf(_, list, value) = expr else {
        return Err(RuleNotApplicable);
    };
    let (entries, axis) = list
        .as_ref()
        .clone()
        .unwrap_matrix_unchecked()
        .ok_or(RuleNotApplicable)?;
    let labels = if list.is_list() {
        (1..).take(entries.len()).collect()
    } else {
        axis.resolve()
            .ok()
            .and_then(|axis| axis.values_i32().ok())
            .ok_or(RuleNotApplicable)?
    };
    let entries = entries
        .iter()
        .map(eval_constant)
        .collect::<Option<Vec<_>>>()
        .ok_or(RuleNotApplicable)?;
    if labels.len() != entries.len() || !entries.iter().all_unique() {
        return Err(RuleNotApplicable);
    }

    if let Some(offset) = constant_offset(&entries, &labels) {
        return Ok(RuleEffect::pure(essence_expr!(&value + &offset)));
    }

    let terms = entries
        .into_iter()
        .zip(labels)
        .map(|(entry, label)| {
            let entry = Expr::from(entry);
            essence_expr!(toInt(&value = &entry) * &label)
        })
        .collect_vec();
    Ok(RuleEffect::pure(Expr::Sum(
        Metadata::new(),
        Moo::new(into_matrix_expr![terms]),
    )))
}

/// The amount to add to each entry to reach its label, if it is the same for all of them.
fn constant_offset(entries: &[Literal], labels: &[i32]) -> Option<i32> {
    entries
        .iter()
        .zip(labels)
        .map(|(entry, label)| match entry {
            Literal::Int(entry) => label.checked_sub(*entry),
            _ => None,
        })
        .all_equal_value()
        .ok()
        .flatten()
}
