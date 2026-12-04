// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// This source code is licensed under the MIT license found in the
// LICENSE file in the "hack" directory of this source tree.

//! Port of `client/client_agent_help.ml`. See `hh/PORTING.md`.

use std::fmt::Write as _;
use std::io;
use std::io::Write as _;

use crate::rt::ocaml_filename;
use crate::sys_utils;
use crate::sys_utils::TouchMode;

const CONTENT: &str = r####"# Type-checking
1. **Start with `hh --single`** for localized error signals (paths relative to
   `www/`); iterate until it passes:
   `cd "$(sl root)/www" && hh --single path/to/file.php`. For several files, repeat
   the flag (`hh --single a.php --single b.php`) or use `hh --multi <listfile>`
   (one path per line); extra bare paths are read as the www root, not as files.
2. **Never stop there** — once edits are final, run full `hh` (no file args) to
   catch cross-file breakage: `cd "$(sl root)/www" && hh`
3. **Pass `--reason` with a concise explanation** for any non-trivial `hh`
   command. It is unnecessary for plain `hh`, `hh --single`, and `hh --multi`.

# Locating a symbol's definition

Facts-based autoloading means file paths need not match symbol names, so don't
guess or glob for `<SymbolName>.php`; ask the typechecker:

```bash
cd "$(sl root)/www" && hh --identify <SymbolName> --json --reason '<why>'
```

It prints each declaration's file, line, and kind; `--json` is mandatory. Qualify
methods as `'<Class>::<method>'`; bare method names return `[]`. For unknown names,
search `www` for `class <Name>`, `interface <Name>`, or `function <method>`.
"####;

fn injected_content() -> String {
    format!(
        "\nNo hh --agent-help call was observed for this session, inlining below:\n<content of hh --agent-help>\n{CONTENT}</content of hh --agent-help>\n"
    )
}

fn run_best_effort(f: impl FnOnce() -> io::Result<()>) {
    if let Err(e) = f() {
        crate::hh_logger::log(&format!("Agent help operation failed: {e}"));
    }
}

fn session_file_prefix(session_id: &str) -> String {
    let mut buffer = String::with_capacity(session_id.len());
    for ch in session_id.bytes() {
        if ch.is_ascii_alphanumeric() || matches!(ch, b'.' | b'-' | b'_') {
            buffer.push(char::from(ch));
        } else {
            write!(&mut buffer, "%{ch:02X}").unwrap();
        }
    }
    let dir = ocaml_filename::concat(&crate::tmp::hh_server_tmp_dir(), "agent_sessions");
    ocaml_filename::concat(&dir, &buffer)
}

fn requested_marker_path(session_id: &str) -> String {
    format!("{}.requested", session_file_prefix(session_id))
}

fn injected_marker_path(session_id: &str) -> String {
    format!("{}.injected", session_file_prefix(session_id))
}

fn touch_existing_marker(path: &str) -> io::Result<bool> {
    match sys_utils::touch(
        TouchMode::TouchExisting {
            follow_symlinks: true,
        },
        path,
    ) {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}

fn create_marker(path: &str) -> io::Result<()> {
    sys_utils::mkdir_p(&ocaml_filename::dirname(path))?;
    sys_utils::touch(
        TouchMode::TouchExistingFileOrCreateNew {
            mkdir_if_new: false,
            perm_if_new: 0o600,
        },
        path,
    )
}

pub fn show_explicit_help() {
    run_best_effort(|| {
        let mut stdout = io::stdout().lock();
        stdout.write_all(CONTENT.as_bytes())?;
        stdout.flush()?;
        if let Some(session_id) = crate::agent_session_id::get() {
            let requested_path = requested_marker_path(&session_id);
            let requested = touch_existing_marker(&requested_path)?;
            touch_existing_marker(&injected_marker_path(&session_id))?;
            if !requested {
                create_marker(&requested_path)?;
            }
        }
        Ok(())
    });
    crate::hack_event_logger::agent_help(false);
}

pub fn inject_if_needed() {
    if let Some(session_id) = crate::agent_session_id::get() {
        run_best_effort(|| {
            let requested = touch_existing_marker(&requested_marker_path(&session_id))?;
            let injected_path = injected_marker_path(&session_id);
            let injected = touch_existing_marker(&injected_path)?;
            if !requested && !injected {
                let _ = io::stdout().flush();
                let mut stderr = io::stderr().lock();
                stderr.write_all(injected_content().as_bytes())?;
                stderr.flush()?;
                run_best_effort(|| create_marker(&injected_path));
                crate::hack_event_logger::agent_help(true);
            }
            Ok(())
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn marker_names_and_creation() {
        use std::os::unix::fs::PermissionsExt;

        assert!(
            requested_marker_path("a/b%é._-")
                .ends_with("/agent_sessions/a%2Fb%25%C3%A9._-.requested")
        );
        assert!(injected_marker_path("a/b").ends_with("/agent_sessions/a%2Fb.injected"));

        let dir = crate::tmp::temp_dir(std::env::temp_dir().to_str().unwrap(), "hh-agent-help");
        let path = ocaml_filename::concat(&dir, "markers/test.requested");
        assert!(!touch_existing_marker(&path).unwrap());
        create_marker(&path).unwrap();
        assert!(touch_existing_marker(&path).unwrap());
        assert_eq!(
            std::fs::metadata(&path).unwrap().permissions().mode() & 0o777,
            0o600
        );
        std::fs::remove_dir_all(dir).unwrap();
    }
}
