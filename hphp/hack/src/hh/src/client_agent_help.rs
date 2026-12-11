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

const CONTENT: &str = r####"# General guidance
- `hh` uses a background server to recheck files and their fanout as they
  change on disk. The server starts automatically when you run `hh`.
- Only run `hh` from your checkout’s `www/` root, e.g.
  `cd "$(sl root)/www" && hh`. Never pass a directory as an argument.

# Getting type-checking results
- For results across all Hack files, run plain `hh`
  (e.g. `cd "$(sl root)/www" && hh`).
  + `hh foo.php`, `hh foo.php bar.php`, and `hh status` are invalid.
    Do not use `hh check`.
- Use `hh --single path/to/file.php` for results for individual files
  + Pass paths relative to the current directory
  + Repeat `--single` for multiple files, e.g.
    `hh --single path/to/file.php --single path/to/other_file.php`.
- Run `hh --multi list.txt` to check the listed files. One path per line,
  relative to the current directory.

## Workflow

1. **Start with `hh --single path/to/file.php`** for edited files. Fix errors
   and rerun until it passes.
2. **Never stop there**:  Once edits are final, run plain `hh` to catch
   cross-file breakages

# Other features

For queries such as `hh --identify`, pass `--reason 'brief explanation'`.

## Locating a symbol's definition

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
