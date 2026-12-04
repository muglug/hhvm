// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// This source code is licensed under the MIT license found in the
// LICENSE file in the "hack" directory of this source tree.

//! Rust entry points corresponding to `utils/hhbc_string_utils.ml`.

use oxidized::file_info::Int64;

pub fn mangle_class_name(name: &str) -> String {
    let mangled = ::hhbc_string_utils::mangle(name.to_owned());
    ::hhbc_string_utils::strip_global_ns(&mangled).to_owned()
}

pub fn parse_int_literal(literal: impl AsRef<[u8]>) -> Option<Int64> {
    ocaml_helper::parse_int(literal).ok().map(Int64)
}
