// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// This source code is licensed under the MIT license found in the
// LICENSE file in the "hack" directory of this source tree.

//! Port of `providers/old_decl_provider.ml`. See `hh/PORTING.md`.
//!
//! The "old" decls: those that `Decl_redecl_service` set aside ("oldified")
//! before declaring the changed files again, so that `Shallow_decl_compare`
//! and `Decl_compare` can compare them with the new ones.
//!
//! # Backends
//!
//! Each function matches on `Provider_context.get_backend ctx`. The
//! `Shared_memory` and `Rust_provider_backend` backends are the same stores
//! here: `Shallow_classes_heap.Classes`, the heap of shallow classes, is the
//! store of shallow classes of the `Ctx`, and `Decl_heap.Funs`, `Typedefs`,
//! `GConsts` and `Modules` are `crate::decl_heap`. The old entries are the
//! side map of old decls of the `Ctx`: `Shallow_classes_heap.Classes`
//! `get_old_batch`, `oldify_batch`, `remove_old_batch` are
//! `Ctx::get_old_defs`, `Ctx::oldify_defs`, `Ctx::remove_old_defs` on the
//! class names only (with the semantics of `Shared_mem`'s batch functions:
//! oldify moves a live entry to the old ones, or deletes the old entry of a
//! name that has no live one).
//!
//! Fetching old decls remotely is `crate::remote_old_decl_client` (as the
//! open-source build has it: its FFI fails).

use std::sync::Arc;

use ty::decl::ShallowClass;
use ty::decl::shallow::NamedDecl;

use crate::ctx::R;
use crate::decl_heap;
use crate::decl_provider::FunDecl;
use crate::decl_provider::GconstDecl;
use crate::decl_provider::ModuleDecl;
use crate::decl_provider::TypedefDecl;
use crate::file_info;
use crate::provider_backend;
use crate::provider_context;
use crate::remote_old_decl_client;
use crate::s_map;
use crate::s_set;
use crate::typing_deps::dep;

/// `Shallow_decl_defs.shallow_class`, as the decl stores hold it.
type ShallowClassDecl = Arc<ShallowClass<R>>;

fn fetch_remote_old_decl_flag(ctx: &provider_context::T) -> bool {
    provider_context::get_tcopt(ctx).tco_fetch_remote_old_decls
}

fn only_fetch_remote_old_decl_during_init(ctx: &provider_context::T) -> bool {
    provider_context::get_tcopt(ctx).tco_only_fetch_remote_old_decl_during_init
}

fn fetch_remote_old_decls(ctx: &provider_context::T, during_init: bool) -> bool {
    fetch_remote_old_decl_flag(ctx) && (!only_fetch_remote_old_decl_during_init(ctx) || during_init)
}

#[derive(Clone, Debug)]
enum OldDecl<T> {
    Available(T),
    Missing,
    Rejected,
}

impl<T> OldDecl<T> {
    fn into_option(self) -> Option<T> {
        match self {
            Self::Available(decl) => Some(decl),
            Self::Rejected | Self::Missing => None,
        }
    }
}

fn validate_old_decls<T>(
    validate: bool,
    expected_hashes: &s_map::T<Option<file_info::decl_hash::T>>,
    decls: std::collections::BTreeMap<String, Option<crate::ctx::StoredDecl<T>>>,
) -> s_map::T<OldDecl<Arc<T>>> {
    decls
        .into_iter()
        .map(|(name, stored)| {
            let result = match stored {
                None => OldDecl::Missing,
                Some(stored)
                    if !validate
                        || expected_hashes
                            .get(&name)
                            .copied()
                            .flatten()
                            .map(file_info::decl_hash_short::of_decl_hash)
                            == Some(stored.hash) =>
                {
                    OldDecl::Available(stored.decl)
                }
                Some(_) => OldDecl::Rejected,
            };
            (name, result)
        })
        .collect()
}

fn fetch_missing_old_classes_remotely(
    ctx: &provider_context::T,
    during_init: bool,
    old_names: &file_info::old_names::T,
    old_classes: s_map::T<OldDecl<ShallowClassDecl>>,
) -> s_map::T<Option<ShallowClassDecl>> {
    let mut old_classes = old_classes;
    if fetch_remote_old_decls(ctx, during_init) {
        let deps = old_classes.iter().filter_map(|(name, decl)| {
            let dep = dep::Variant::Type(name.clone());
            match decl {
                OldDecl::Available(_) => None,
                OldDecl::Missing => Some(dep),
                OldDecl::Rejected => can_use_saved_state_decl(ctx, &dep,
                    old_names.classes.get(name).copied().flatten()).then_some(dep),
            }
        }).collect::<Vec<_>>();
        for decl in remote_old_decl_client::fetch_old_decls(ctx, &deps) {
            if let NamedDecl::Class(name, class) = decl {
                let name = name.as_str();
                if !matches!(old_classes.get(name), Some(OldDecl::Available(_))) {
                    old_classes.insert(name.to_string(), OldDecl::Available(Arc::new(class)));
                }
            }
        }
    }
    old_classes
        .into_iter()
        .map(|(n, d)| (n, d.into_option()))
        .collect()
}

fn classes_only(names: &s_set::T) -> file_info::Names {
    file_info::Names {
        classes: names.iter().cloned().collect(),
        ..file_info::empty_names()
    }
}

pub fn get_old_classes_batch(
    ctx: &provider_context::T,
    during_init: bool,
    old_names: &file_info::old_names::T,
    names: &s_set::T,
) -> s_map::T<Option<ShallowClassDecl>> {
    match ctx.get_backend() {
        // TODO(sf, 2022-10-20): Reduce duplication between the following two cases.
        provider_backend::T::RustProviderBackend | provider_backend::T::SharedMemory => {
            let validate = matches!(ctx.get_backend(), provider_backend::T::RustProviderBackend)
                && provider_context::get_tcopt(ctx).tco_validate_old_decl_hashes;
            let old_classes = validate_old_decls(validate, &old_names.classes, ctx.get_old_defs(&classes_only(names)).classes);
            fetch_missing_old_classes_remotely(ctx, during_init, old_names, old_classes)
        }
        provider_backend::T::LocalMemory(_) => {
            panic!("get_old_classes_batch not implemented for Local_memory")
        }
    }
}

/// We only load a decl remotely if the hash we are expecting to have (per
/// [VersionedNames]) matches the hash of the decl in the saved state. That's
/// how we know that the old decl is indeed equivalent to the saved state
/// version. This rules out the case where we didn't find an old decl in the
/// heap because it was evicted, but the decl had changed w.r.t. the saved state
/// prior to being evicted.
fn can_use_saved_state_decl(
    ctx: &provider_context::T,
    dep: &dep::Variant,
    expected_hash: Option<file_info::decl_hash::T>,
) -> bool {
    match (expected_hash, remote_old_decl_client::utils::db_path_of_ctx(ctx)) {
        (Some(expected_hash), Some(db_path)) => {
            match remote_old_decl_client::utils::dep_to_decl_hash_opt(dep, &db_path) {
                None => false,
                Some(saved_hash) => file_info::decl_hash::equal(
                    &expected_hash,
                    &file_info::decl_hash::from_naming_table(
                        crate::rt::ocaml_stdlib::int64_of_string(&saved_hash),
                    ),
                ),
            }
        }
        (None, _) => {
            // We have no reference hash. Conservatively reject fetching an old version
            // for the decl.
            false
        }
        _ => false,
    }
}

/// `fun_decl option S_map.t * typedef_decl option S_map.t * const_decl option
/// S_map.t * module_decl option S_map.t`
type OldNonClasses = (
    s_map::T<Option<FunDecl>>,
    s_map::T<Option<TypedefDecl>>,
    s_map::T<Option<GconstDecl>>,
    s_map::T<Option<ModuleDecl>>,
);

fn fetch_missing_old_non_classes_remotely(
    ctx: &provider_context::T,
    during_init: bool,
    old_names: &file_info::old_names::T,
    old_decls: OldNonClasses,
) -> OldNonClasses {
    if provider_context::get_tcopt(ctx).tco_remote_old_decl_fetching_include_non_class
        && fetch_remote_old_decls(ctx, during_init)
    {
        let (old_funs, old_types, old_consts, old_modules) = &old_decls;
        // `S_map.fold add_missing old_decls deps`: `deps` is a list that is
        // consed to; here the missing deps are pushed, and reversed at the end.
        fn add_missing_deps<A>(
            ctx: &provider_context::T,
            make_dep: impl Fn(String) -> dep::Variant,
            old_hashes: &s_map::T<Option<file_info::decl_hash::T>>,
            old_decls: &s_map::T<Option<A>>,
            deps: &mut Vec<dep::Variant>,
        ) {
            for (name, decl) in old_decls.iter() {
                let expected_hash = old_hashes.get(name).copied().flatten();
                let dep = make_dep(name.clone());
                if decl.is_none() && can_use_saved_state_decl(ctx, &dep, expected_hash) {
                    deps.push(dep)
                }
            }
        }
        let missing_deps = {
            let mut deps = vec![];
            add_missing_deps(ctx, dep::Variant::Fun, &old_names.funs, old_funs, &mut deps);
            add_missing_deps(ctx, dep::Variant::Type, &old_names.types, old_types, &mut deps);
            add_missing_deps(ctx, dep::Variant::GConst, &old_names.consts, old_consts, &mut deps);
            add_missing_deps(ctx, dep::Variant::Module, &old_names.modules, old_modules, &mut deps);
            deps.reverse();
            deps
        };
        let add_remote_old_decl =
            |(mut funs, mut types, mut consts, mut modules): OldNonClasses, decl: NamedDecl<R>| {
                match decl {
                    NamedDecl::Fun(name, decl) => {
                        funs.insert(name.as_str().to_string(), Some(Arc::new(decl)));
                    }
                    NamedDecl::Typedef(name, decl) => {
                        types.insert(name.as_str().to_string(), Some(Arc::new(decl)));
                    }
                    NamedDecl::Const(name, decl) => {
                        consts.insert(name.as_str().to_string(), Some(Arc::new(decl)));
                    }
                    NamedDecl::Module(name, decl) => {
                        modules.insert(name.as_str().to_string(), Some(Arc::new(decl)));
                    }
                    NamedDecl::Class(..) => {}
                }
                (funs, types, consts, modules)
            };
        let remote_old_decls = remote_old_decl_client::fetch_old_decls(ctx, &missing_deps);
        remote_old_decls
            .into_iter()
            .fold(old_decls, add_remote_old_decl)
    } else {
        old_decls
    }
}

/// Remote fallback, when enabled, requires the expected old hash to match
/// the saved-state hash.
pub fn get_old_non_classes_batch(
    ctx: &provider_context::T,
    during_init: bool,
    old_names: &file_info::old_names::T,
    funs: &s_set::T,
    types: &s_set::T,
    consts: &s_set::T,
    modules: &s_set::T,
) -> OldNonClasses {
    let old_decls = if matches!(ctx.get_backend(), provider_backend::T::RustProviderBackend) {
        let old = ctx.get_old_defs(&file_info::Names {
            funs: funs.iter().cloned().collect(),
            types: types.iter().cloned().collect(),
            consts: consts.iter().cloned().collect(),
            modules: modules.iter().cloned().collect(),
            ..file_info::empty_names()
        });
        let validate = provider_context::get_tcopt(ctx).tco_validate_old_decl_hashes;
        fn values<T: Clone>(m: s_map::T<OldDecl<T>>) -> s_map::T<Option<T>> {
            m.into_iter().map(|(n, d)| (n, d.into_option())).collect()
        }
        (
            values(validate_old_decls(validate, &old_names.funs, old.funs)),
            values(validate_old_decls(validate, &old_names.types, old.typedefs)),
            values(validate_old_decls(validate, &old_names.consts, old.consts)),
            values(validate_old_decls(
                validate,
                &old_names.modules,
                old.modules,
            )),
        )
    } else {
        // `match Provider_backend.get () with Provider_backend.Rust_provider_backend
        // be -> Rust_provider_backend.Decl.get_old_defs be non_class_defs | _ ->`:
        // the same stores (see the module documentation).
        let names = |names: &s_set::T| names.iter().cloned().collect();
        // The components of the tuple are evaluated from right to left.
        let old_modules = decl_heap::modules::get_old_batch(ctx, &names(modules));
        let old_consts = decl_heap::gconsts::get_old_batch(ctx, &names(consts));
        let old_types = decl_heap::typedefs::get_old_batch(ctx, &names(types));
        let old_funs = decl_heap::funs::get_old_batch(ctx, &names(funs));
        (old_funs, old_types, old_consts, old_modules)
    };
    fetch_missing_old_non_classes_remotely(ctx, during_init, old_names, old_decls)
}

pub fn oldify_classes_batch(ctx: &provider_context::T, names: &s_set::T) {
    match ctx.get_backend() {
        provider_backend::T::RustProviderBackend | provider_backend::T::SharedMemory => {
            // `Shallow_classes_heap.Classes.oldify_batch names`
            ctx.oldify_defs(&classes_only(names))
        }
        provider_backend::T::LocalMemory(_) => {
            panic!("oldify_classes_batch not implemented for Local_memory")
        }
    }
}

pub fn remove_old_classes_batch(ctx: &provider_context::T, names: &s_set::T) {
    match ctx.get_backend() {
        provider_backend::T::RustProviderBackend | provider_backend::T::SharedMemory => {
            // `Shallow_classes_heap.Classes.remove_old_batch names`
            ctx.remove_old_defs(&classes_only(names))
        }
        provider_backend::T::LocalMemory(_) => {
            panic!("remove_old_classes_batch not implemented for Local_memory")
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use oxidized::typechecker_options::TypecheckerOptions;

    use super::*;
    use crate::ctx::Ctx;

    fn ctx(fetch: bool, only_during_init: bool) -> provider_context::T {
        let tco = TypecheckerOptions {
            tco_fetch_remote_old_decls: fetch,
            tco_only_fetch_remote_old_decl_during_init: only_during_init,
            ..TypecheckerOptions::default()
        };
        Arc::new(Ctx::new(Path::new("/"), tco).unwrap())
    }

    #[test]
    fn oldification_preserves_the_parser_hash_across_redeclaration() {
        let ctx = ctx(false, false);
        let path = pos::RelativePath::new(pos::Prefix::Root, "decl.php");
        let name = "\\f";
        let cache = |source: &[u8]| {
            let decls = ctx.decl_parser.parse_with_text(path, source).unwrap();
            let hash = decls[0].hash.into();
            ctx.add_shallow_decls(path, decls);
            hash
        };
        let current = || ctx.shallow_decls.get_fun_with_hash(name.into()).unwrap().unwrap().hash;
        let names = file_info::Names {
            funs: [name.to_string()].into_iter().collect(),
            ..file_info::empty_names()
        };
        let old = || ctx.get_old_defs(&names).funs[name].as_ref().map(|stored| stored.hash);

        let initial: hh24_types::DeclHashShort = cache(b"<?hh function f(): int { return 1; }");
        assert_eq!(current(), initial);
        assert_eq!(old(), None);
        ctx.oldify_defs(&names);
        let updated = cache(b"<?hh function f(): string { return 'a'; }");
        assert_ne!(initial, updated);
        assert_eq!(current(), updated);
        assert_eq!(old(), Some(initial));
        ctx.remove_old_defs(&names);
        assert_eq!(old(), None);
        assert_eq!(current(), updated);
    }

    #[test]
    fn cached_old_decls_require_the_expected_short_hash_when_validation_is_enabled() {
        let stored = crate::ctx::stored_decl(42, hh24_types::DeclHash::from_u64(0xff));
        let cached = [("decl".to_owned(), Some(stored))]
            .into_iter()
            .collect::<std::collections::BTreeMap<_, _>>();
        let expected = |hash| [("decl".to_owned(), hash)].into_iter().collect();
        // The low two bits of the full hash are absent from the heap.
        assert!(matches!(
            validate_old_decls(true, &expected(Some(0xfc)), cached.clone()).get("decl"),
            Some(OldDecl::Available(_))
        ));
        for hashes in [expected(Some(0xf8)), expected(None), s_map::T::new()] {
            assert!(matches!(
                validate_old_decls(true, &hashes, cached.clone()).get("decl"),
                Some(OldDecl::Rejected)
            ));
            assert!(matches!(
                validate_old_decls(false, &hashes, cached.clone()).get("decl"),
                Some(OldDecl::Available(_))
            ));
        }
        let missing = [("decl".to_owned(), None)].into_iter().collect();
        assert!(matches!(
            validate_old_decls::<i32>(true, &expected(Some(0xff)), missing).get("decl"),
            Some(OldDecl::Missing)
        ));
    }

    #[test]
    fn when_old_decls_are_fetched_remotely() {
        assert!(!fetch_remote_old_decls(&ctx(false, false), false));
        assert!(!fetch_remote_old_decls(&ctx(false, true), true));
        assert!(fetch_remote_old_decls(&ctx(true, false), false));
        assert!(fetch_remote_old_decls(&ctx(true, false), true));
        assert!(!fetch_remote_old_decls(&ctx(true, true), false));
        assert!(fetch_remote_old_decls(&ctx(true, true), true));
        // Without remote fetching, the old classes are what the store gave.
        let old_classes: s_map::T<OldDecl<ShallowClassDecl>> =
            [("\\C".to_string(), OldDecl::Missing)]
                .into_iter()
                .collect();
        let classes = fetch_missing_old_classes_remotely(
            &ctx(true, true),
            false,
            &file_info::old_names::empty(),
            old_classes,
        );
        assert_eq!(s_map::ordered_keys(&classes), vec!["\\C".to_string()]);
        assert!(classes.get("\\C").unwrap().is_none());
    }
}
