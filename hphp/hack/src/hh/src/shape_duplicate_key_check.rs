// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// This source code is licensed under the MIT license found in the
// LICENSE file in the "hack" directory of this source tree.

//! Port of `typing/tast_check/shape_duplicate_key_check.ml`. See
//! `hh/PORTING.md`.

use std::collections::BTreeMap;
use std::collections::BTreeSet;

use bstr::BString;
use oxidized::aast;
use oxidized::aast_visitor::Node;
use oxidized::aast_visitor::Visitor;
use oxidized::ast_defs;
use oxidized::ast_defs::ShapeFieldName;
use oxidized::custom_error_config::CustomErrorConfig;
use oxidized::message::Message;
use oxidized::naming_error::NamingError;
use oxidized::pos::Pos;
use oxidized::shape_map::ShapeField;
use oxidized::typing_defs_core::ShapeKeyValue;

use crate::diagnostics;
use crate::naming_error_utils;
use crate::pos_or_decl;
use crate::tast;
use crate::tast_env;
use crate::tast_env::Env;
use crate::tast_visitor;
use crate::typechecker_options;
use crate::typing_defs_core::t_shape_field;

/// `Runtime_value_map`
type RuntimeValueMap<V> = BTreeMap<ShapeKeyValue, V>;

fn symbolic_name_pos(symbolic_name: &ShapeFieldName) -> &Pos {
    match symbolic_name {
        ShapeFieldName::SFlitStr((pos, _))
        | ShapeFieldName::SFclassname(ast_defs::Id(pos, _))
        | ShapeFieldName::SFclassConst(_, (pos, _)) => pos,
    }
}

fn symbolic_name_span(symbolic_name: &ShapeFieldName) -> Pos {
    match symbolic_name {
        ShapeFieldName::SFlitStr((pos, _)) | ShapeFieldName::SFclassname(ast_defs::Id(pos, _)) => {
            pos.clone()
        }
        ShapeFieldName::SFclassConst(ast_defs::Id(class_pos, _), (member_pos, _)) => {
            crate::pos::btw(class_pos, member_pos)
        }
    }
}

fn resolve_runtime_value(env: &Env, name: &ShapeFieldName) -> Option<ShapeKeyValue> {
    // The parser keeps the invalid C::class in the AST. Its typed key would
    // be indistinguishable from the valid nameof C.
    if matches!(name, ShapeFieldName::SFclassConst(_, (_, member)) if member == "class") {
        return None;
    }
    crate::typing_shape_key::runtime_value(
        env,
        &t_shape_field::of_ast(|p| pos_or_decl::of_raw_pos(p.clone()), name),
    )
}

fn report_duplicate_symbolic_name(
    _custom_err_config: &CustomErrorConfig,
    symbolic_name: &ShapeFieldName,
    first_symbolic_name: &ShapeFieldName,
) {
    let mut diagnostic = naming_error_utils::to_user_diagnostic(NamingError::FieldNameAlreadyBound(
        symbolic_name_pos(symbolic_name).clone(),
    ));
    diagnostic.reasons = vec![Message(
        pos_or_decl::of_raw_pos(symbolic_name_pos(first_symbolic_name).clone()),
        BString::from("The conflicting shape field is here"),
    )];
    diagnostics::add_diagnostic(diagnostic)
}

fn report_duplicate_runtime_value(
    custom_err_config: &CustomErrorConfig,
    symbolic_name: &ShapeFieldName,
    first_symbolic_name: &ShapeFieldName,
    runtime_value: &ShapeKeyValue,
) {
    if ShapeField(symbolic_name.clone()) == ShapeField(first_symbolic_name.clone()) {
        report_duplicate_symbolic_name(custom_err_config, symbolic_name, first_symbolic_name)
    } else {
        let mut reason = BString::from("This field has the same runtime key `");
        match runtime_value {
            ShapeKeyValue::SKVInt(value) => {
                reason.extend_from_slice(value.0.to_string().as_bytes())
            }
            ShapeKeyValue::SKVString(value) => reason.extend_from_slice(value),
        }
        reason.push(b'`');
        let mut diagnostic = naming_error_utils::to_user_diagnostic(
            NamingError::FieldNameAlreadyBound(symbolic_name_span(symbolic_name)),
        );
        diagnostic.reasons = vec![Message(
            pos_or_decl::of_raw_pos(symbolic_name_span(first_symbolic_name)),
            reason,
        )];
        diagnostics::add_diagnostic(diagnostic)
    }
}

fn check_duplicates(env: &Env, symbolic_names: Vec<&ShapeFieldName>) {
    let tcopt = tast_env::get_tcopt(env);
    let custom_err_config = typechecker_options::custom_error_config(tcopt);
    let mut seen_symbolic_names: BTreeSet<ShapeField> = BTreeSet::new();
    let mut seen_runtime_values: RuntimeValueMap<&ShapeFieldName> = RuntimeValueMap::new();
    for symbolic_name in symbolic_names {
        let runtime_value = resolve_runtime_value(env, symbolic_name);
        match runtime_value {
            None => {
                if let Some(first) = seen_symbolic_names.get(&ShapeField(symbolic_name.clone())) {
                    report_duplicate_symbolic_name(&custom_err_config, symbolic_name, &first.0)
                }
            }
            Some(runtime_value) => match seen_runtime_values.get(&runtime_value) {
                None => {
                    seen_runtime_values.insert(runtime_value, symbolic_name);
                }
                Some(first_symbolic_name) => report_duplicate_runtime_value(
                    &custom_err_config,
                    symbolic_name,
                    first_symbolic_name,
                    &runtime_value,
                ),
            },
        }
        seen_symbolic_names.insert(ShapeField(symbolic_name.clone()));
    }
}

struct DestructureVisitor;

impl<'a> Visitor<'a> for DestructureVisitor {
    type Params = tast_visitor::IterParams;

    fn object(&mut self) -> &mut dyn Visitor<'a, Params = Self::Params> {
        self
    }

    crate::tast_visitor::iter_methods!('a);

    fn visit_destructure_shape(
        &mut self,
        env: &mut Env,
        shape_pat: &'a tast::DestructureShape,
    ) -> tast_visitor::Res {
        check_duplicates(
            env,
            shape_pat.fields.iter().map(|field| &field.name).collect(),
        );
        shape_pat.recurse(env, self)
    }
}

struct Handler;

impl<'a> tast_visitor::Handler<'a> for Handler {
    fn at_expr(&mut self, env: &Env, expr: &'a tast::Expr) {
        match expr {
            aast::Expr(_, _, aast::Expr_::Shape(fields)) => {
                let symbolic_names = fields
                    .iter()
                    .filter_map(|field| match field {
                        aast::ShapeExprField::SFField(symbolic_name, _) => Some(symbolic_name),
                        aast::ShapeExprField::SFSplat(_) => None,
                    })
                    .collect();
                check_duplicates(env, symbolic_names)
            }
            aast::Expr(_, _, aast::Expr_::DestructureShape(shape)) => {
                DestructureVisitor.visit_destructure_shape(&mut env.clone(), shape).unwrap()
            }
            aast::Expr(_, _, aast::Expr_::DestructureTuple(tuple)) => {
                DestructureVisitor.visit_destructure_tuple(&mut env.clone(), tuple).unwrap()
            }
            _ => {}
        }
    }

    fn at_hint(&mut self, env: &Env, aast::Hint(_, hint): &'a tast::Hint) {
        match &**hint {
            aast::Hint_::Hshape(aast::NastShapeInfo { field_map, .. }) => {
                let symbolic_names = field_map
                    .iter()
                    .filter_map(|elem| match elem {
                        aast::ShapeElement::SEField(aast::ShapeFieldInfo { name, .. }) => {
                            Some(name)
                        }
                        aast::ShapeElement::SESplat(_) => None,
                    })
                    .collect();
                check_duplicates(env, symbolic_names)
            }
            _ => {}
        }
    }
}

/// `val handler : Tast_visitor.handler`
pub fn handler() -> Box<dyn for<'a> tast_visitor::Handler<'a>> {
    Box::new(Handler)
}
