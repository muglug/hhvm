// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// This source code is licensed under the MIT license found in the
// LICENSE file in the "hack" directory of this source tree.

//! The flags of `hh_single_type_check.ml` that make its options (the `ref`s
//! of its `parse_options`), apart from `crate::hh_single_type_check` (a
//! `port` module) so that `main.rs` can parse them in every configuration.

use oxidized::i_set::ISet;

/// The `ref`s of `parse_options` that the options are made of, as the
/// command line leaves them (`Default` is their initial values). `main.rs`
/// parses the command line into this; `crate::hh_single_type_check::make_tcopt` is
/// what `parse_options` does with them.
#[derive(Clone, Debug)]
pub struct Flags {
    /// `--config`, in the order of the command line
    pub config_overrides: Vec<String>,
    pub auto_namespace_map: Option<Vec<(String, String)>>,
    pub log_inference_constraints: Option<bool>,
    pub skip_hierarchy_checks: bool,
    pub skip_tast_checks: bool,
    pub strict_contexts: bool,
    pub enable_supportdyn_hint: bool,
    pub allowed_fixme_codes_strict: Option<ISet>,
    pub enable_global_access_check: bool,
    pub custom_error_config_path: Option<String>,
    pub allow_all_files_for_module_declarations: bool,
    pub loop_iteration_upper_bound: Option<isize>,
}

impl Default for Flags {
    fn default() -> Self {
        Flags {
            config_overrides: vec![],
            auto_namespace_map: None,
            log_inference_constraints: None,
            skip_hierarchy_checks: false,
            skip_tast_checks: false,
            strict_contexts: true,
            enable_supportdyn_hint: false,
            allowed_fixme_codes_strict: None,
            enable_global_access_check: false,
            custom_error_config_path: None,
            allow_all_files_for_module_declarations: true,
            loop_iteration_upper_bound: None,
        }
    }
}
