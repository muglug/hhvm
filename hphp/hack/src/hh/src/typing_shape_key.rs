// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// This source code is licensed under the MIT license found in the
// LICENSE file in the "hack" directory of this source tree.

//! Runtime values of shape keys, as in `typing/env/typing_shape_key.ml`.

use oxidized::file_info::Int64;
use oxidized::typing_defs::ClassConstKind;
use oxidized::typing_defs_core::PosByteString;
use oxidized::typing_defs_core::PosString;
use oxidized::typing_defs_core::ShapeKeyValue;
use oxidized::typing_defs_core::TshapeFieldName;

use crate::decl_entry;
use crate::typing_defs::const_value;
use crate::typing_env::get_class;
use crate::typing_env::get_const;
use crate::typing_env_types::Env;

pub fn runtime_value(env: &Env, field: &TshapeFieldName) -> Option<ShapeKeyValue> {
    match field {
        TshapeFieldName::TSFregexGroup(PosString(_, value)) => ocaml_helper::parse_int(value)
            .ok()
            .map(|n| ShapeKeyValue::SKVInt(Int64(n))),
        TshapeFieldName::TSFlitStr(PosByteString(_, value)) => {
            Some(ShapeKeyValue::SKVString(value.clone()))
        }
        TshapeFieldName::TSFclassConst((_, name), PosString(_, member)) => {
            let class = get_class(env, name);
            if member == "class" {
                let mangled = hhbc_string_utils::mangle(name.clone());
                return Some(ShapeKeyValue::SKVString(
                    hhbc_string_utils::strip_global_ns(&mangled).into(),
                ));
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
