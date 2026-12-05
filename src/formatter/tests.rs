use super::*;
use crate::offense::Edit;
use std::collections::HashMap;

fn opts(pwd: &str) -> FormatterOptions {
    FormatterOptions {
        global_color: false,
        pwd: PathBuf::from(pwd),
        ..FormatterOptions::default()
    }
}

fn src(raw: &[u8]) -> SourceFile {
    SourceFile::from_bytes(PathBuf::from("/p/a.rb"), raw.to_vec())
}

fn offense(cop: &str, sev: Severity, msg: &str, begin: usize, end: usize) -> Offense {
    Offense {
        cop_name: cop.into(),
        severity: sev,
        message: msg.into(),
        begin,
        end,
        correctable: true,
        ..Offense::default()
    }
}

/// Runs one formatter over `files` and returns its output.
fn run(key: &str, opts: &FormatterOptions, files: &[(&str, &SourceFile, Vec<Offense>)]) -> String {
    let buf = SharedBuffer::default();
    let mut f = create(key, Output::buffer(buf.clone()), opts).unwrap();
    let paths: Vec<PathBuf> = files.iter().map(|(p, _, _)| PathBuf::from(p)).collect();
    f.started(&paths).unwrap();
    for (p, s, o) in files {
        f.file_started(Path::new(p)).unwrap();
        f.file_finished(Path::new(p), s, o).unwrap();
    }
    f.finished(&paths).unwrap();
    String::from_utf8(buf.take()).unwrap()
}

#[test]
fn names() {
    assert_eq!(resolve_name("p"), Ok("progress"));
    assert_eq!(resolve_name("progress"), Ok("progress"));
    assert_eq!(resolve_name("pa"), Ok("pacman"));
    assert_eq!(resolve_name("j"), Ok("json"));
    assert_eq!(resolve_name("ju"), Ok("junit"));
    assert_eq!(resolve_name("fi"), Ok("files"));
    assert_eq!(
        resolve_name("jsno").unwrap_err().to_string(),
        "Formatter \"jsno\" not found. Did you mean? \"json\""
    );
    // Upstream's NameSimilarity.find_similar_name answers.
    for (typo, want) in [
        ("prog", None),
        ("progres", Some("progress")),
        ("simpel", Some("simple")),
        ("jason", Some("json")),
        ("emac", Some("emacs")),
        ("fils", Some("files")),
        ("clan", Some("clang")),
        ("git", None),
        ("offense", Some("offenses")),
        ("worse", Some("worst")),
        ("tapp", Some("tap")),
        ("f", None),
    ] {
        match resolve_name(typo) {
            Err(FormatterError::NotFound { suggestion, .. }) => {
                assert_eq!(suggestion, want, "{typo}")
            }
            other => panic!("{typo}: {other:?}"),
        }
    }
    assert_eq!(
        resolve_name("x").unwrap_err().to_string(),
        "Formatter \"x\" not found."
    );
    assert!(matches!(
        resolve_name("MyFormatter"),
        Err(FormatterError::NotImplemented(_))
    ));
    assert!(matches!(
        create("html", Output::buffer(SharedBuffer::default()), &opts("/p")),
        Err(FormatterError::NotImplemented(_))
    ));
}

#[test]
fn progress_no_files() {
    assert_eq!(
        run("progress", &opts("/p"), &[]),
        "Inspecting 0 files\n\n\n0 files inspected, no offenses detected\n"
    );
}

#[test]
fn progress_listing() {
    let s = src("x = \"日本\"\t; y\ndef m\n  1\nend\n".as_bytes());
    let o = vec![
        offense(
            "Style/StringLiterals",
            Severity::Convention,
            "Prefer `'`.",
            4,
            12,
        ),
        offense("Lint/Foo", Severity::Warning, "Multi.", 17, 30),
    ];
    let clean = src(b"x\n");
    let out = run(
        "progress",
        &opts("/p"),
        &[("/p/a.rb", &s, o), ("/p/b.rb", &clean, vec![])],
    );
    assert_eq!(
        out,
        "Inspecting 2 files\nW.\n\nOffenses:\n\n\
         a.rb:1:5: C: [Correctable] Prefer '.\nx = \"日本\"\t; y\n    ^^^^^^\n\
         a.rb:2:1: W: [Correctable] Multi.\ndef m ...\n^^^^^\n\n\
         2 files inspected, 2 offenses detected, 2 offenses autocorrectable\n"
    );
}

#[test]
fn clang_tabs_and_colors() {
    let s = src("\t\tx = 'é'\n".as_bytes());
    let mut o = offense("Style/X", Severity::Convention, "Use `y`.", 6, 10);
    o.corrected = true;
    let mut opt = opts("/p");
    opt.color = Some(true);
    let out = run("clang", &opt, &[("/p/a.rb", &s, vec![o])]);
    assert_eq!(
        out,
        "\x1b[36ma.rb\x1b[0m:1:7: \x1b[33mC\x1b[0m: \x1b[32m[Corrected] \x1b[0mUse \x1b[33my\x1b[0m.\n\
         \t\tx = 'é'\n\t\t    ^^^\n\n\
         1 file inspected, \x1b[31m1 offense\x1b[0m detected, \x1b[32m1 offense\x1b[0m corrected\n"
    );
}

#[test]
fn simple_and_quiet() {
    let s = src(b"x = 1\n");
    let o = vec![offense("Lint/X", Severity::Warning, "Bad.", 0, 1)];
    let out = run("simple", &opts("/p"), &[("/p/a.rb", &s, o.clone())]);
    assert_eq!(
        out,
        "== a.rb ==\nW:  1:  1: [Correctable] Bad.\n\n1 file inspected, 1 offense detected, 1 offense autocorrectable\n"
    );
    assert_eq!(run("quiet", &opts("/p"), &[("/p/a.rb", &s, vec![])]), "");
    let mut opt = opts("/p");
    opt.safe_autocorrect = true;
    let out = run("quiet", &opt, &[("/p/a.rb", &s, o)]);
    assert!(
        out.ends_with("1 more offense can be corrected with `rubocop -A`\n"),
        "{out}"
    );
}

#[test]
fn global_offense_has_no_source_line() {
    let s = src(b"x = \"\xff\"\n");
    let mut o = offense(
        "Lint/Syntax",
        Severity::Fatal,
        "Invalid byte sequence in utf-8.",
        0,
        0,
    );
    o.global = true;
    o.correctable = false;
    let out = run("clang", &opts("/p"), &[("/p/a.rb", &s, vec![o.clone()])]);
    assert_eq!(
        out,
        "a.rb:1:1: F: Invalid byte sequence in utf-8.\n\n1 file inspected, 1 offense detected\n"
    );
    let json = run("json", &opts("/p"), &[("/p/a.rb", &s, vec![o])]);
    assert!(json.contains(
        "\"location\":{\"start_line\":1,\"start_column\":1,\"last_line\":1,\"last_column\":1,\"length\":0,\"line\":1,\"column\":1}"
    ));
}

#[test]
fn json_document() {
    let s = src("é = \"x\\\"\"\n".as_bytes());
    let mut o = offense("Style/X", Severity::Convention, "Say \"hi\"\t\u{1}", 5, 10);
    o.edits = vec![Edit {
        begin: 5,
        end: 10,
        replacement: "'x\"'".into(),
        replacement_json: None,
    }];
    o.correction_safe = false;
    let out = run("json", &opts("/p"), &[("/p/a.rb", &s, vec![o])]);
    assert_eq!(
        out,
        "{\"metadata\":{\"rubocop_version\":\"1.92.3\",\"ruby_engine\":\"ruby\",\"ruby_version\":\"3.3.6\",\
         \"ruby_patchlevel\":\"108\",\"ruby_platform\":\"x86_64-linux\"},\"files\":[{\"path\":\"a.rb\",\
         \"offenses\":[{\"severity\":\"convention\",\"message\":\"Say \\\"hi\\\"\\t\\u0001\",\
         \"cop_name\":\"Style/X\",\"corrected\":false,\"correctable\":true,\"location\":{\"start_line\":1,\
         \"start_column\":5,\"last_line\":1,\"last_column\":9,\"length\":5,\"line\":1,\"column\":5},\
         \"correction\":{\"safe\":false,\"edits\":[{\"start_line\":1,\"start_column\":5,\"last_line\":1,\
         \"last_column\":9,\"begin_pos\":4,\"end_pos\":9,\"replacement\":\"'x\\\"'\"}]}}]}],\
         \"summary\":{\"offense_count\":1,\"target_file_count\":1,\"inspected_file_count\":1}}"
    );
}

#[test]
fn json_problems() {
    let s = src(b"x\n");
    let buf = SharedBuffer::default();
    let mut f = create("json", Output::buffer(buf.clone()), &opts("/p")).unwrap();
    let path = Path::new("/p/a.rb");
    f.started(&[path.to_path_buf()]).unwrap();
    let errors = vec![
        "An error occurred while X cop was inspecting /p/a.rb:1:2.".to_string(),
        "An error occurred while X cop was inspecting /p/a.rb:3:4.".to_string(),
    ];
    f.file_problems(path, &errors, &[]).unwrap();
    f.file_finished(path, &s, &[]).unwrap();
    f.finished(&[path.to_path_buf()]).unwrap();
    let out = String::from_utf8(buf.take()).unwrap();
    assert!(
        out.contains(
            "{\"path\":\"a.rb\",\"offenses\":[],\"errors\":[\"An error occurred while X cop was inspecting a.rb:1:2.\"]}"
        ),
        "{out}"
    );
    assert!(
        out.ends_with("\"inspected_file_count\":1,\"error_count\":1}}"),
        "{out}"
    );
}

#[test]
fn emacs_files_github_worst_offenses() {
    let s = src(b"x = 1\ny = 2\n");
    let o = vec![
        offense("Lint/X", Severity::Warning, "Bad\nthing.", 0, 1),
        offense("Style/Y", Severity::Convention, "100% `y`.", 6, 7),
    ];
    let files = [
        ("/p/a.rb", &s, o.clone()),
        ("/p/b.rb", &s, vec![]),
        ("/p/c.rb", &s, o[..1].to_vec()),
    ];
    assert_eq!(
        run("emacs", &opts("/p"), &files),
        "/p/a.rb:1:1: W: [Correctable] Bad thing.\n/p/a.rb:2:1: C: [Correctable] 100% `y`.\n\
         /p/c.rb:1:1: W: [Correctable] Bad thing.\n"
    );
    assert_eq!(run("files", &opts("/p"), &files), "/p/a.rb\n/p/c.rb\n");
    let mut opt = opts("/p");
    opt.minimum_severity_to_fail = Severity::Warning;
    assert_eq!(
        run("github", &opt, &files),
        "\n::error file=a.rb,line=1,col=1::Bad%0Athing.\n::warning file=a.rb,line=2,col=1::100%25 `y`.\
         \n::error file=c.rb,line=1,col=1::Bad%0Athing.\n"
    );
    assert_eq!(
        run("worst", &opts("/p"), &files),
        "\n2  a.rb\n1  c.rb\n--\n3  Total in 2 files\n\n"
    );
    let mut opt = opts("/p");
    opt.cop_autocorrect = Some(Arc::new(|c: &str| (c == "Lint/X").then_some(false)));
    assert_eq!(
        run("offenses", &opt, &files),
        "\n2  Lint/X [Unsafe Correctable]\n1  Style/Y\n--\n3  Total in 2 files\n\n"
    );
}

#[test]
fn shared_stream_keeps_order() {
    let buf = SharedBuffer::default();
    let mut set = FormatterSet::new();
    let o = opts("/p");
    set.add(create("json", Output::new(Box::new(buf.clone()), false, false), &o).unwrap());
    set.add(
        create(
            "files",
            Output::new(Box::new(buf.clone()), false, false),
            &o,
        )
        .unwrap(),
    );
    let s = src(b"x\n");
    let path = Path::new("/p/a.rb");
    set.started(&[path.to_path_buf()]).unwrap();
    set.file_finished(path, &s, &[offense("A/B", Severity::Warning, "m", 0, 1)])
        .unwrap();
    set.finished(&[path.to_path_buf()]).unwrap();
    let out = String::from_utf8(buf.take()).unwrap();
    assert!(out.starts_with("/p/a.rb\n{\"metadata\""), "{out}");
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap() {
        let e = e.unwrap();
        let target = to.join(e.file_name());
        if e.file_type().unwrap().is_dir() {
            copy_dir(&e.path(), &target);
        } else {
            std::fs::copy(e.path(), target).unwrap();
        }
    }
}

/// First differing line of two outputs, with context.
fn diff(name: &str, got: &[u8], want: &[u8]) -> String {
    let g: Vec<&[u8]> = got.split(|&b| b == b'\n').collect();
    let w: Vec<&[u8]> = want.split(|&b| b == b'\n').collect();
    let i = g.iter().zip(&w).take_while(|(a, b)| a == b).count();
    let show = |v: &[&[u8]]| {
        v[i.saturating_sub(2)..(i + 3).min(v.len())]
            .iter()
            .map(|l| format!("{:?}", String::from_utf8_lossy(l)))
            .collect::<Vec<_>>()
            .join("\n")
    };
    format!(
        "{name}: line {i} differs\n--- ours\n{}\n--- upstream\n{}",
        show(&g),
        show(&w)
    )
}

/// Differential check against `rubocop _1.92.3_` on the project
/// ruby/formatter_fixture.rb writes: offenses come from upstream's JSON,
/// every formatter's output must equal upstream's byte for byte, plain, with
/// `--color`, with style guide links and details, and after `-a` / `-A`.
/// Needs Ruby with RuboCop 1.92.3:
/// `cargo test -- --ignored upstream_formatters`.
#[test]
#[ignore]
fn upstream_formatters() {
    use std::process::Command;
    let base = std::env::temp_dir().join(format!("rubocop-native-fmt-{}", std::process::id()));
    let fixture_dir = base.join("fixture");
    std::fs::create_dir_all(&fixture_dir).unwrap();
    let base = base.canonicalize().unwrap();
    let fixture_dir = base.join("fixture");
    // Every upstream run gets a fresh copy here (autocorrect changes files).
    let dir = base.join("run");
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/ruby/formatter_fixture.rb");
    let fixture = Command::new("ruby")
        .arg(script)
        .arg(&fixture_dir)
        .output()
        .unwrap();
    assert!(
        fixture.status.success(),
        "{}",
        String::from_utf8_lossy(&fixture.stderr)
    );
    let cops: serde_json::Value = serde_json::from_slice(&fixture.stdout).unwrap();
    let autocorrect: Arc<HashMap<String, Option<bool>>> = Arc::new(
        cops.as_object()
            .unwrap()
            .iter()
            .map(|(k, v)| (k.clone(), v.as_bool()))
            .collect(),
    );
    let rubocop = |args: &[&str]| -> Vec<u8> {
        let _ = std::fs::remove_dir_all(&dir);
        copy_dir(&fixture_dir, &dir);
        let out = Command::new("rubocop")
            .arg("_1.92.3_")
            .args(args)
            .current_dir(&dir)
            .env_remove("CI")
            .output()
            .unwrap();
        assert!(
            out.status.code().unwrap_or(9) <= 1,
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        out.stdout
    };

    // (upstream flags, formatters to compare, safe_autocorrect, display_style_guide)
    let scenarios: [(&[&str], &[&str], bool, bool); 5] = [
        (
            &["--display-suppressed"],
            &["progress", "emacs"],
            false,
            false,
        ),
        (
            &[],
            &[
                "progress", "simple", "clang", "emacs", "files", "quiet", "offenses", "worst",
                "github", "pacman",
            ],
            false,
            false,
        ),
        (&["-S", "-E"], &["clang", "offenses"], false, true),
        (
            &["-a"],
            &["progress", "simple", "emacs", "quiet"],
            true,
            false,
        ),
        (&["-A"], &["progress", "clang"], false, false),
    ];
    let mut failures = Vec::new();
    for (flags, keys, safe_autocorrect, display_style_guide) in scenarios {
        // What upstream's formatters are given, with cop names (-D) as every
        // formatter but json shows them.
        let dump_script = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/ruby/dump_offenses_formatter.rb"
        );
        let mut args = vec![
            "-D",
            "-r",
            dump_script,
            "--format",
            "RuboCopNative::DumpFormatter",
        ];
        args.extend_from_slice(flags);
        // SAFETY: tests in this binary don't read PRISTINE_DIR concurrently.
        unsafe { std::env::set_var("PRISTINE_DIR", &fixture_dir) };
        let dump: serde_json::Value = serde_json::from_slice(&rubocop(&args)).unwrap();
        let mut files: Vec<(PathBuf, SourceFile, Vec<Offense>)> = Vec::new();
        for f in dump.as_array().unwrap() {
            let path = PathBuf::from(f["path"].as_str().unwrap());
            let rel = path.strip_prefix(&dir).unwrap();
            let source = SourceFile::read(&fixture_dir.join(rel)).unwrap();
            let offenses = offenses_from_dump(f, &source);
            files.push((path, source, offenses));
        }
        let paths: Vec<PathBuf> = files.iter().map(|f| f.0.clone()).collect();
        let ours = |key: &str, color: Option<bool>, strip_names: bool| -> Vec<u8> {
            let buf = SharedBuffer::default();
            let ac = autocorrect.clone();
            let opts = FormatterOptions {
                color,
                global_color: color.unwrap_or(false),
                pwd: dir.clone(),
                safe_autocorrect,
                display_style_guide,
                cop_autocorrect: Some(Arc::new(move |c: &str| ac.get(c).copied().flatten())),
                ..FormatterOptions::default()
            };
            let mut f =
                create(key, Output::new(Box::new(buf.clone()), false, true), &opts).unwrap();
            f.started(&paths).unwrap();
            for (p, s, o) in &files {
                let mut o = o.clone();
                if strip_names {
                    for x in &mut o {
                        let prefix = format!("{}: ", x.cop_name);
                        if let Some(m) = x.message.strip_prefix(&prefix) {
                            x.message = m.to_string();
                        }
                    }
                }
                f.file_started(p).unwrap();
                f.file_finished(p, s, &o).unwrap();
            }
            f.finished(&paths).unwrap();
            buf.take()
        };
        let mut check = |name: String, got: Vec<u8>, args: Vec<&str>| {
            let want = rubocop(&args);
            if got != want {
                failures.push(diff(&format!("{name} {flags:?}"), &got, &want));
            }
        };
        let with = |extra: &[&'static str]| -> Vec<&str> {
            let mut a: Vec<&str> = flags.to_vec();
            a.extend_from_slice(extra);
            a
        };
        check(
            "json -D".into(),
            ours("json", None, false),
            with(&["-D", "--format", "json"]),
        );
        if flags.is_empty() {
            check(
                "json".into(),
                ours("json", None, true),
                with(&["--format", "json"]),
            );
        }
        for key in keys {
            let mut a = with(&["-D", "--no-color", "--format"]);
            a.push(key);
            // In parallel mode upstream calls file_started for files ahead of
            // their file_finished as workers pick them up; pacman shows it.
            if *key == "pacman" {
                a.push("--no-parallel");
            }
            check(key.to_string(), ours(key, Some(false), false), a);
        }
        for key in ["progress", "simple", "offenses", "pacman"]
            .iter()
            .filter(|k| keys.contains(k))
        {
            let mut a = with(&["-D", "--color", "--format"]);
            a.push(key);
            if *key == "pacman" {
                a.push("--no-parallel");
            }
            check(format!("{key} --color"), ours(key, Some(true), false), a);
        }
    }
    let _ = std::fs::remove_dir_all(&base);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The offenses ruby/dump_offenses_formatter.rb dumped for one file.
/// Offenses located in another source than the pristine file (later
/// autocorrect iterations) carry that source.
fn offenses_from_dump(f: &serde_json::Value, original: &SourceFile) -> Vec<Offense> {
    let n = |v: &serde_json::Value| v.as_u64().unwrap() as usize;
    let buffers: Vec<Option<Arc<SourceFile>>> = f["buffers"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| {
            if b["original"].as_bool().unwrap() {
                return None;
            }
            let bytes = b["source"]
                .as_array()
                .unwrap()
                .iter()
                .map(|x| n(x) as u8)
                .collect();
            Some(Arc::new(SourceFile::from_decoded(
                original.path.clone(),
                bytes,
                b["binary"].as_bool().unwrap(),
            )))
        })
        .collect();
    f["offenses"]
        .as_array()
        .unwrap()
        .iter()
        .map(|o| {
            let global = o["global"].as_bool().unwrap();
            let source = if global {
                None
            } else {
                buffers[n(&o["buffer"])].clone()
            };
            let src = source.as_deref().unwrap_or(original);
            let at = |p: &serde_json::Value| src.byte_at(n(&p[0]) - 1, n(&p[1]));
            let (begin, end) = if global {
                (0, 0)
            } else {
                (at(&o["begin"]), at(&o["end"]))
            };
            let edits = o["edits"]
                .as_array()
                .unwrap()
                .iter()
                .map(|e| Edit {
                    begin: at(&e[0]),
                    end: at(&e[1]),
                    replacement: e[2].as_str().unwrap().into(),
                    replacement_json: None,
                })
                .collect();
            Offense {
                cop_name: o["cop"].as_str().unwrap().into(),
                severity: Severity::parse(o["severity"].as_str().unwrap()).unwrap(),
                message: o["message"].as_str().unwrap().into(),
                message_state: None,
                begin,
                end,
                correctable: o["correctable"].as_bool().unwrap(),
                corrected: o["corrected"].as_bool().unwrap(),
                corrected_with_todo: o["corrected_with_todo"].as_bool().unwrap(),
                disabled: o["disabled"].as_bool().unwrap(),
                justification: o["justification"].as_str().map(String::from),
                correction_safe: o["safe"].as_bool().unwrap(),
                edits,
                corrector: None,
                global,
                source,
                visited_at: None,
                effect: None,
            }
        })
        .collect()
}

/// Throughput of the json and progress formatters on 100k offenses
/// (`cargo test --release -- --ignored formatter_throughput --nocapture`).
#[test]
#[ignore]
fn formatter_throughput() {
    let line = "  x = \"héllo wörld\" + y # a comment\n";
    let raw = line.repeat(100);
    let s = src(raw.as_bytes());
    let offenses: Vec<Offense> = (0..100)
        .map(|i| {
            let b = i * line.len() + 6;
            let mut o = offense(
                "Style/StringLiterals",
                Severity::Convention,
                "Prefer `'`.",
                b,
                b + 15,
            );
            o.edits = vec![Edit {
                begin: b,
                end: b + 15,
                replacement: "'héllo wörld'".into(),
                replacement_json: None,
            }];
            o
        })
        .collect();
    let paths: Vec<PathBuf> = (0..1000)
        .map(|i| PathBuf::from(format!("/p/f{i}.rb")))
        .collect();
    for key in ["json", "progress"] {
        let t = std::time::Instant::now();
        let mut f = create(
            key,
            Output::new(Box::new(io::sink()), false, true),
            &opts("/p"),
        )
        .unwrap();
        f.started(&paths).unwrap();
        for p in &paths {
            f.file_finished(p, &s, &offenses).unwrap();
        }
        f.finished(&paths).unwrap();
        eprintln!("{key}: 100k offenses in {:?}", t.elapsed());
    }
}

#[test]
fn from_specs_writes_files() {
    let dir = std::env::temp_dir().join(format!("rubocop-native-specs-{}", std::process::id()));
    let out = dir.join("nested/dir/out.txt");
    let specs = vec![
        ("files".to_string(), Some(out.clone())),
        ("q".to_string(), Some(dir.join("q.txt"))),
    ];
    let mut set = FormatterSet::from_specs(&specs, &opts("/p"), StdStream::stdout()).unwrap();
    let s = src(b"x\n");
    let path = Path::new("/p/a.rb");
    set.started(&[path.to_path_buf()]).unwrap();
    set.file_started(path).unwrap();
    set.file_finished(path, &s, &[offense("A/B", Severity::Warning, "m", 0, 1)])
        .unwrap();
    set.finished(&[path.to_path_buf()]).unwrap();
    set.close().unwrap();
    assert_eq!(std::fs::read_to_string(&out).unwrap(), "/p/a.rb\n");
    assert!(
        std::fs::read_to_string(dir.join("q.txt"))
            .unwrap()
            .starts_with("== a.rb ==\n")
    );
    let err = FormatterSet::from_specs(
        &[("nope".into(), Some(dir.join("x")))],
        &opts("/p"),
        StdStream::stdout(),
    );
    assert!(matches!(err, Err(FormatterError::NotFound { .. })));
    assert!(!dir.join("x").exists());
    let _ = std::fs::remove_dir_all(&dir);
}

/// Runs one formatter as the runner does after a formatter raises: no more
/// files, then `finished`. Returns the output and the exception, if any.
fn run_raising(
    key: &str,
    opts: &FormatterOptions,
    files: &[(&str, &SourceFile, Vec<Offense>)],
) -> (Vec<u8>, Option<String>) {
    let buf = SharedBuffer::default();
    let mut f = create(key, Output::buffer(buf.clone()), opts).unwrap();
    let paths: Vec<PathBuf> = files.iter().map(|(p, _, _)| PathBuf::from(p)).collect();
    f.started(&paths).unwrap();
    let mut error = None;
    for (p, s, o) in files {
        f.file_started(Path::new(p)).unwrap();
        if let Err(e) = f.file_finished(Path::new(p), s, o) {
            error = crate::rstring::RubyError::from_io(&e).map(|r| r.message.clone());
            break;
        }
    }
    if let Err(e) = f.finished(&paths) {
        error = crate::rstring::RubyError::from_io(&e).map(|r| r.message.clone());
    }
    (buf.take(), error)
}

/// An offense of `Style/RedundantStringEscape` in a binary source, whose
/// message `format` built from the byte 0xE9, annotated or not.
fn binary_offense(annotated: bool) -> Offense {
    use crate::rstring::{RStr, State};
    let mut o = offense(
        "Style/RedundantStringEscape",
        Severity::Convention,
        "",
        25,
        27,
    );
    let m = RStr::new(
        b"Redundant escape of \xE9 inside string literal.".to_vec(),
        State::FORMATTED_BINARY,
    );
    let m = if annotated {
        RStr::interp(&[
            &RStr::utf8("Style/RedundantStringEscape"),
            &RStr::utf8(": "),
            &m,
        ])
        .unwrap()
    } else {
        m
    };
    o.set_message_rstr(m);
    o
}

// The outputs and exceptions below are upstream's (1.92.3, Ruby 3.3.6).
#[test]
fn messages_with_raw_bytes() {
    let o = opts("/p");
    let s = SourceFile::from_bytes(
        PathBuf::from("/p/a.rb"),
        b"# encoding: binary\nx = \"\xE9\\\xE9\"\n".to_vec(),
    );
    let files = |off: Offense| vec![("/p/a.rb", &s, vec![off])];

    // Annotated: a broken UTF-8 string, which `gsub` and `tr` raise on.
    for key in ["progress", "clang", "simple", "emacs", "github"] {
        let (_, e) = run_raising(key, &o, &files(binary_offense(true)));
        assert_eq!(
            e.as_deref(),
            Some("invalid byte sequence in UTF-8"),
            "{key}"
        );
    }
    let (out, e) = run_raising("clang", &o, &files(binary_offense(true)));
    assert_eq!(e.as_deref(), Some("invalid byte sequence in UTF-8"));
    assert_eq!(
        out,
        b"\n1 file inspected, 1 offense detected, 1 offense autocorrectable\n"
    );
    let (out, _) = run_raising("progress", &o, &files(binary_offense(true)));
    assert_eq!(out, b"Inspecting 1 file\nC\n\nOffenses:\n\n");
    let (_, e) = run_raising("json", &o, &files(binary_offense(true)));
    assert_eq!(
        e.as_deref(),
        Some("source sequence is illegal/malformed utf-8")
    );

    // Bare (`-f json`, `DisplayCopNames: false`): the byte is written.
    let (out, e) = run_raising("json", &o, &files(binary_offense(false)));
    assert_eq!(e, None);
    assert!(
        out.windows(27)
            .any(|w| w == b"\"Redundant escape of \xE9 insi"),
        "{}",
        String::from_utf8_lossy(&out)
    );
    let (out, e) = run_raising("clang", &o, &files(binary_offense(false)));
    assert_eq!(e, None);
    assert_eq!(
        out,
        b"a.rb:2:7: C: [Correctable] Redundant escape of \xE9 inside string literal.\nx = \"\xE9\\\xE9\"\n      ^^\n\n1 file inspected, 1 offense detected, 1 offense autocorrectable\n"
    );
    // `emacs` interpolates the status into a UTF-8 literal first.
    let (_, e) = run_raising("emacs", &o, &files(binary_offense(false)));
    assert_eq!(e.as_deref(), Some("invalid byte sequence in UTF-8"));

    // After a `Marshal` round trip (a parallel run) the coderange is right:
    // `json` raises, `emacs` writes the byte.
    let mut m = binary_offense(false);
    m.forget_message_coderange();
    let (_, e) = run_raising("json", &o, &files(m.clone()));
    assert_eq!(
        e.as_deref(),
        Some("source sequence is illegal/malformed utf-8")
    );
    let (out, e) = run_raising("emacs", &o, &files(m));
    assert_eq!(e, None);
    assert_eq!(
        out,
        b"/p/a.rb:2:7: C: [Correctable] Redundant escape of \xE9 inside string literal.\n"
    );
}
