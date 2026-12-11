// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// This source code is licensed under the MIT license found in the
// LICENSE file in the "hack" directory of this source tree.

//! Runtime values of shape keys, as in `typing/env/typing_shape_key.ml`.

use oxidized::typing_defs::ClassConstKind;
use oxidized::typing_defs_core::PosByteString;
use oxidized::typing_defs_core::PosString;
use oxidized::typing_defs_core::ShapeKeyValue;
use oxidized::typing_defs_core::TshapeFieldName;
use pos::ToOxidized;

use crate::decl_entry;
use crate::hhbc_string_utils::mangle_class_name as runtime_class_name;
use crate::typing_defs::const_value;
pub use crate::typing_defs_core::t_shape_field::make;
pub use crate::typing_defs_core::t_shape_field::of_ast;
use crate::typing_env::get_class;
use crate::typing_env::get_const;
use crate::typing_env_types::Env;

pub fn make_with_ctx(
    ctx: &crate::provider_context::T,
    declared: TshapeFieldName,
) -> TshapeFieldName {
    let env = crate::typing_env_types::empty(
        None,
        None,
        ctx.clone(),
        std::sync::Arc::new(crate::relative_path::DEFAULT),
        None,
    );
    make(&env, declared)
}

pub fn is_hhi_enum_member(env: &Env, constant: &ty::decl::ClassConst<crate::ctx::R>) -> bool {
    crate::pos_or_decl::is_hhi(&constant.pos.clone().to_oxidized())
        && matches!(get_class(env, constant.origin.as_str()), decl_entry::T::Found(cls)
            if crate::ast_defs::is_c_enum(crate::folded_class::kind(&cls))
                || crate::ast_defs::is_c_enum_class(crate::folded_class::kind(&cls)))
}

pub fn runtime_value(env: &Env, field: &TshapeFieldName) -> Option<ShapeKeyValue> {
    match crate::typing_defs_core::t_shape_field::declaration(field) {
        TshapeFieldName::TSFregexGroup(PosString(_, value)) => {
            crate::hhbc_string_utils::parse_int_literal(value).map(ShapeKeyValue::SKVInt)
        }
        TshapeFieldName::TSFlitStr(PosByteString(_, value)) => {
            Some(ShapeKeyValue::SKVString(value.clone()))
        }
        TshapeFieldName::TSFclassConst((_, name), PosString(_, member)) => {
            let class = get_class(env, name);
            if member == "class" {
                return Some(ShapeKeyValue::SKVString(runtime_class_name(name).into()));
            }
            let decl_entry::T::Found(class) = class else {
                return None;
            };
            let constant = get_const(env, &class, member)?;
            match constant.kind {
                ClassConstKind::CCAbstract(_) => None,
                ClassConstKind::CCConcrete if is_hhi_enum_member(env, &constant) => None,
                ClassConstKind::CCConcrete => const_value::concrete_value(member, &constant.value),
            }
        }
    }
}
