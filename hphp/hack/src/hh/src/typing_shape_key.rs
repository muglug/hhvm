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

use crate::decl_entry;
use crate::hhbc_string_utils::mangle_class_name as runtime_class_name;
use crate::typing_defs::const_value;
use crate::typing_env::get_class;
use crate::typing_env::get_const;
use crate::typing_env_types::Env;

pub fn runtime_value(env: &Env, field: &TshapeFieldName) -> Option<ShapeKeyValue> {
    match field {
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
                ClassConstKind::CCConcrete => const_value::concrete_value(member, &constant.value),
            }
        }
    }
}
