//! Proved `Standalone` CLI runner for `heather run <fn> <args...>`.
//!
//! Instead of baking CLI arguments into a single-use ELF executable and decoding results in Rust,
//! this builds and caches one argument-independent `Native::Standalone` binary per function using
//! `lib/native/cli/runner.hthr` (`runner_part` + `runner_keeps` + `whole.made_so`).
use super::{program::{Options, StackMode, emit_program, proof_tail}, *};

/// Library modules needed to read a function, build its CLI runner, and check `Standalone::MadeSo`.
/// `&["native", "guard"]` matches `OBJECT[0]`, so `Questions::new` imports `Guard` automatically.
const RUNNER: [&[&str]; 10] = [
    &["native", "guard"],
    &["native", "paged"],
    &["native", "whole"],
    &["native", "object", "format"],
    &["native", "object", "outcome"],
    &["native", "object", "placed"],
    &["native", "object", "program"],
    &["native", "cli"],
    &["native", "cli", "format"],
    &["native", "cli", "runner"],
];

/// Indices in [`Code::called`] of the CLI helpers loaded for a particular function signature.
struct HelperIds {
    stack_from: usize,
    arg_count: usize,
    wrong_count: usize,
    out_init: usize,
    finish_out: usize,
    arg_get: Option<usize>,
    wrong_arg: Option<usize>,
    err: Option<usize>,
    parse_bit: Option<usize>,
    parse_u8: Option<usize>,
    parse_u16: Option<usize>,
    parse_u32: Option<usize>,
    parse_u64: Option<usize>,
    parse_list8: Option<usize>,
    parse_list16: Option<usize>,
    parse_list32: Option<usize>,
    parse_list64: Option<usize>,
    write_text: Option<usize>,
    write_bit: Option<usize>,
    write_word: Option<usize>,
    write_list8: Option<usize>,
    write_list16: Option<usize>,
    write_list32: Option<usize>,
    write_list64: Option<usize>,
    all: Vec<usize>,
}

/// Human-readable description of a CLI argument type (matches `run.rs` / `RunnerSpec` messages).
fn wants_text(ty: Type) -> String {
    let below = |bits: u32| if bits < 64 { format!(" up to {}", (1u64 << bits) - 1) } else { String::new() };
    match ty {
        Type::Bit => "true or false".into(),
        Type::Word(bits) => format!("a number{}", below(bits)),
        Type::Buffer(bits) => format!(
            "a list such as 10,20,12{}",
            if bits < 64 { format!(", with numbers{}", below(bits)) } else { String::new() },
        ),
    }
}

/// Matches `Native::Cli::way_uses_text` in `lib/native/cli/format.hthr`.
fn way_uses_text(name: &str, tys: &[Type]) -> bool {
    !name.is_empty() || tys.len() != 1
}

/// Compile and cache the proved `Standalone` CLI runner for `export` (independent of CLI arguments).
pub(crate) fn make(workspace: &Workspace, roots: &files::Roots, export: &Export<'_>, label: &str) -> Result<Vec<u8>, String> {
    let exports = std::slice::from_ref(export);
    let wanted = format!("runner {label}");
    let [file] = once(
        workspace,
        exports,
        &wanted,
        |choice| Questions::new(roots, exports, &[], false, &RUNNER, None, choice, false),
        |questions| anew(workspace, export, label, questions).map(|file| [file]),
    )?;
    Ok(file)
}

fn anew(
    workspace: &Workspace,
    export: &Export<'_>,
    label: &str,
    questions: &dyn Fn(&Choice) -> Result<Questions, String>,
) -> Result<Vec<u8>, String> {
    let exports = std::slice::from_ref(export);
    let probe = |questions: &Questions| -> Option<String> {
        let module = &questions.modules[0];
        let (signature, _) = questions.source(export, module).ok()?;
        let path = format!("{module}::{}", export.name);
        let term = asked(&path, &signature);
        Some(format!("    fn probe_0 → {term} = {term} {{ Refl() }}\n"))
    };
    routines::choosing(workspace, questions, probe, |questions, client| {
        let mut code = Code::default();
        let f = questions.read(client, export, &questions.modules[0], &mut code)?;
        // Refuse untested preconditions immediately before loading CLI helpers or compiling x86.
        if let Some((p, why)) = f.params.iter().find_map(|p| match &p.proofs {
            Proofs::Assumed(why) => Some((p, why)),
            _ => None,
        }) {
            let cannot = if p.passed.is_empty() {
                format!("{label} needs a proof, `{}`. The command line has no way to give one, and the code can't test it.", p.text)
            } else {
                format!("{label} takes `{}`, and the code can't test whether the arguments make one: {why}.", p.text)
            };
            return Err(io::Error::other(format!("{cannot}\nWrite a function that takes the other arguments and calls it.")));
        }

        let param_types: Vec<Type> = f.params.iter().flat_map(|p| p.passed.iter().copied()).collect();
        let wants: Vec<String> = param_types.iter().map(|&t| wants_text(t)).collect();
        let wants_joined = if wants.is_empty() { "no arguments".to_owned() } else { wants.join(", then ") };
        let count_prefix = format!("{label} takes {wants_joined}. You gave ");
        let arg_suffixes: Vec<String> = wants
            .iter()
            .enumerate()
            .map(|(i, w)| {
                format!(
                    "` is not {w}, which {label} takes{}.\n",
                    if wants.len() == 1 { String::new() } else { format!(" as argument {}", i + 1) },
                )
            })
            .collect();
        let buf_full_msg = format!("cannot run {label}: list arguments exceed the 4 MiB scratch buffer.\n");
        let guard_msg = if f.guard.is_some() {
            let tested: Vec<_> = f.params.iter().filter(|p| matches!(p.proofs, Proofs::Tested)).map(|p| format!("`{}`", p.text)).collect();
            format!(
                "{label} stopped, because {} not hold for these arguments.\n",
                match &tested[..] {
                    [one] => format!("{one} does"),
                    all => format!("one of {} does", all.join(", ")),
                },
            )
        } else {
            String::new()
        };
        if param_types.len() > 65_536
            || count_prefix.len() > 65_536
            || buf_full_msg.len() > 65_536
            || guard_msg.len() > 65_536
            || arg_suffixes.iter().any(|s| s.len() > 65_536)
            || f.ways.iter().any(|(n, _)| n.len() > 65_536)
        {
            return Err(refusal(export, "its CLI runner specification exceeds the 65536-byte limit"));
        }

        // Load only the `Native::Cli::*` helpers actually needed for this function's signature.
        let helpers = load_helpers(questions, client, &mut code, &param_types, &f)?;

        // Pick a fresh routine number for the generated runner entry routine.
        let mut start = 9000u64;
        while code.called.iter().any(|c| c.number == Some(start))
            || f.number == Some(start)
            || f.guard.as_ref().and_then(|g| g.number) == Some(start)
        {
            start += 1;
        }

        let guard_opt = if f.guard.is_some() { format!("Some({}::tests.name)", f.name) } else { "None".into() };
        let spec_def = render_spec(&count_prefix, &arg_suffixes, &buf_full_msg, &guard_msg, &f.ways);
        let term = asked(&f.path, &f.signature);
        let natives_src = format!(
            "{}    fn {name}::tests → Guard({name}::native) {{ by read }}\n\n{spec_def}    fn start_part → Native::Part {{ Native::Cli::runner_part({start}, {name}::native.routine, {guard_opt}, runner_spec, Refl()) }}\n\n",
            native_of(f.name, "", &term, code.native(&f)),
            name = f.name,
        );
        questions.begin(client, natives_src)?;

        // Collect all routines in dependency order: CLI helpers, target callees, target, guard, runner.
        let mut all: Vec<Routine> = Vec::new();
        for &h in &helpers.all {
            code.add_called(&mut all, &[h], 0, "");
        }
        code.add_called(&mut all, &f.calls, 0, CALLS);
        let target_c = if let Some(c) = code.registered(&f) {
            code.add_called(&mut all, &[c], 0, "");
            c
        } else {
            all.push(Routine {
                name: f.path.clone(),
                part: f.part(),
                about: format!("The code of `{}`.", f.path),
                number: f.number,
                calls: f.calls.clone(),
                of: 0,
                ..Routine::default()
            });
            let idx = code.called.len();
            code.called.push(Called {
                id: MAIN,
                name: format!("{}::native", f.name),
                of: f.path.clone(),
                number: f.number,
                is_on: false,
                calls: f.calls.clone(),
                direct_needs: vec![],
                leaves: false,
                enters: false,
            });
            idx
        };
        let guard_c = if let Some(guard) = &f.guard {
            code.add_called(&mut all, &guard.calls, 0, "its preconditions can't be tested: it calls a function without machine code: ");
            all.push(Routine {
                name: format!("{}::preconditions", f.path),
                part: format!("Native::guard_part({}::tests)", f.name),
                about: format!("Tests the preconditions of `{}`.", f.path),
                number: guard.number,
                calls: guard.calls.clone(),
                of: 0,
                trouble: "its preconditions can't be tested: ",
                guard: false,
                ..Routine::default()
            });
            let idx = code.called.len();
            code.called.push(Called {
                id: MAIN,
                name: format!("{}::tests", f.name),
                of: format!("{}::preconditions", f.path),
                number: guard.number,
                is_on: false,
                calls: guard.calls.clone(),
                direct_needs: vec![],
                leaves: false,
                enters: false,
            });
            Some(idx)
        } else {
            None
        };

        let mut runner_calls = helpers.all.clone();
        if !runner_calls.contains(&target_c) {
            runner_calls.push(target_c);
        }
        if let Some(gc) = guard_c && !runner_calls.contains(&gc) {
            runner_calls.push(gc);
        }
        all.push(Routine {
            name: "start".into(),
            part: "start_part".into(),
            about: format!("CLI runner for `{label}`."),
            number: Some(start),
            calls: runner_calls,
            of: 0,
            ..Routine::default()
        });
        for r in &mut all {
            r.name = questions.known(&r.name);
        }

        questions.front(client, &mut code, &all)?;
        questions.compile(client, exports, &mut code, all)?;

        let whole_defs = format!(
            "{rules}\n{}    // The standalone CLI runner program for `{label}`.\n    fn whole → Native::Standalone {{\n        Native::Standalone {{\n            parts: Native::routines(all),\n            code: all.compiled(),\n            name: {start},\n            room: Native::Cli::runner_room,\n            lent: Native::Cli::runner_lent,\n            status: true,\n            stack: {},\n        }}\n    }}\n\n",
            routines(&code),
            StackMode::System.written(),
            rules = questions.rules,
        );
        let options = Options::default();
        let emitted = emit_program(questions, client, export, &whole_defs, options)?;
        let proof = build_proof(questions, &whole_defs, &f, &code, &helpers, target_c, guard_c, start, &guard_opt, &emitted);
        ask(client, "check the proof", &proof).map_err(|e| code.unproved(questions, exports, &e))?;
        Ok(emitted.file)
    })
}

fn load_helpers(
    questions: &Questions,
    client: &Client<'_>,
    code: &mut Code,
    param_types: &[Type],
    f: &Compiled<'_>,
) -> io::Result<HelperIds> {
    let mut names: Vec<&'static str> = vec![
        "Native::stack_from",
        "Native::Cli::arg_count",
        "Native::Cli::write_wrong_count",
        "Native::Cli::out_init",
        "Native::Cli::finish_out",
    ];
    let mut slot = |cond: bool, name: &'static str| -> Option<usize> {
        if !cond { return None }
        let idx = names.len();
        names.push(name);
        Some(idx)
    };
    let has_args = !param_types.is_empty();
    let has_buf = param_types.iter().any(|t| matches!(t, Type::Buffer(_)));
    let s_arg_get = slot(has_args, "Native::Cli::arg_get");
    let s_wrong_arg = slot(has_args, "Native::Cli::write_wrong_arg");
    let s_err = slot(has_buf || f.guard.is_some(), "Native::Cli::write_err");
    let s_pbit = slot(param_types.contains(&Type::Bit), "Native::Cli::parse_bool");
    let s_pu8 = slot(param_types.contains(&Type::Word(8)), "Native::Cli::parse_u8");
    let s_pu16 = slot(param_types.contains(&Type::Word(16)), "Native::Cli::parse_u16");
    let s_pu32 = slot(param_types.contains(&Type::Word(32)), "Native::Cli::parse_u32");
    let s_pu64 = slot(param_types.contains(&Type::Word(64)), "Native::Cli::parse_u64");
    let s_pl8 = slot(param_types.contains(&Type::Buffer(8)), "Native::Cli::parse_list_u8");
    let s_pl16 = slot(param_types.contains(&Type::Buffer(16)), "Native::Cli::parse_list_u16");
    let s_pl32 = slot(param_types.contains(&Type::Buffer(32)), "Native::Cli::parse_list_u32");
    let s_pl64 = slot(param_types.contains(&Type::Buffer(64)), "Native::Cli::parse_list_u64");
    let s_wtext = slot(f.ways.iter().any(|(n, ts)| way_uses_text(n, ts)), "Native::Cli::write_text");
    let s_wbit = slot(f.ways.iter().any(|(_, ts)| ts.contains(&Type::Bit)), "Native::Cli::write_bool");
    let s_wword = slot(f.ways.iter().any(|(_, ts)| ts.iter().any(|t| matches!(t, Type::Word(_)))), "Native::Cli::write_u64");
    let s_wl8 = slot(f.ways.iter().any(|(_, ts)| ts.contains(&Type::Buffer(8))), "Native::Cli::write_list_u8");
    let s_wl16 = slot(f.ways.iter().any(|(_, ts)| ts.contains(&Type::Buffer(16))), "Native::Cli::write_list_u16");
    let s_wl32 = slot(f.ways.iter().any(|(_, ts)| ts.contains(&Type::Buffer(32))), "Native::Cli::write_list_u32");
    let s_wl64 = slot(f.ways.iter().any(|(_, ts)| ts.contains(&Type::Buffer(64))), "Native::Cli::write_list_u64");

    let ids = with_memory::natives_of(questions, client, code, &names).map_err(io::Error::other)?;
    let at = |s: Option<usize>| s.map(|i| ids[i]);
    let mut all = Vec::new();
    for &id in &ids {
        if !all.contains(&id) {
            all.push(id);
        }
    }
    Ok(HelperIds {
        stack_from: ids[0],
        arg_count: ids[1],
        wrong_count: ids[2],
        out_init: ids[3],
        finish_out: ids[4],
        arg_get: at(s_arg_get),
        wrong_arg: at(s_wrong_arg),
        err: at(s_err),
        parse_bit: at(s_pbit),
        parse_u8: at(s_pu8),
        parse_u16: at(s_pu16),
        parse_u32: at(s_pu32),
        parse_u64: at(s_pu64),
        parse_list8: at(s_pl8),
        parse_list16: at(s_pl16),
        parse_list32: at(s_pl32),
        parse_list64: at(s_pl64),
        write_text: at(s_wtext),
        write_bit: at(s_wbit),
        write_word: at(s_wword),
        write_list8: at(s_wl8),
        write_list16: at(s_wl16),
        write_list32: at(s_wl32),
        write_list64: at(s_wl64),
        all,
    })
}

fn render_spec(
    count_prefix: &str,
    arg_suffixes: &[String],
    buf_full_msg: &str,
    guard_msg: &str,
    ways: &[(String, Vec<Type>)],
) -> String {
    let suffixes: Vec<_> = arg_suffixes.iter().map(|s| text_literal(s)).collect();
    let ways_rendered: Vec<_> = ways
        .iter()
        .map(|(name, tys)| {
            let ts: Vec<_> = tys.iter().map(|t| t.written()).collect();
            format!("Native::Cli::WaySpec::mk({}, [{}])", text_literal(name), ts.join(", "))
        })
        .collect();
    format!(
        "    fn runner_spec → Native::Cli::RunnerSpec {{\n        Native::Cli::RunnerSpec::mk(\n            {},\n            [{}],\n            {},\n            {},\n            [{}],\n        )\n    }}\n\n",
        text_literal(count_prefix),
        suffixes.join(", "),
        text_literal(buf_full_msg),
        text_literal(guard_msg),
        ways_rendered.join(", "),
    )
}

#[allow(clippy::too_many_arguments)]
fn build_proof(
    questions: &Questions,
    whole_defs: &str,
    f: &Compiled<'_>,
    code: &Code,
    helpers: &HelperIds,
    target_c: usize,
    guard_c: Option<usize>,
    start: u64,
    guard_opt: &str,
    emitted: &program::Emitted,
) -> String {
    let name = f.name;
    let opt = |c: Option<usize>| c.map_or_else(|| "()".to_owned(), |k| format!("called_{k}"));
    let called_links: String = code
        .called
        .iter()
        .enumerate()
        .filter(|&(k, _)| Some(k) != guard_c)
        .map(|(k, Called { name, calls, leaves, enters, .. })| {
            let needs = if *leaves {
                "Refl()".into()
            } else if *enters {
                format!("(Refl(), called_{})", calls[0])
            } else {
                linked(calls)
            };
            format!("\n    theorem called_{k}: Native::LinkedCode(_, _, {name}, program) {{ Native::link({name}, program, Refl(), {needs}) }}\n")
        })
        .collect();
    let parse_links = format!(
        "Native::Cli::ParseLinks::mk({}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
        opt(helpers.arg_get),
        opt(helpers.wrong_arg),
        opt(helpers.err),
        opt(helpers.parse_bit),
        opt(helpers.parse_u8),
        opt(helpers.parse_u16),
        opt(helpers.parse_u32),
        opt(helpers.parse_u64),
        opt(helpers.parse_list8),
        opt(helpers.parse_list16),
        opt(helpers.parse_list32),
        opt(helpers.parse_list64),
    );
    let format_links = format!(
        "Native::Cli::FormatLinks::mk(called_{}, called_{}, {}, {}, {}, {}, {}, {}, {})",
        helpers.out_init,
        helpers.finish_out,
        opt(helpers.write_text),
        opt(helpers.write_bit),
        opt(helpers.write_word),
        opt(helpers.write_list8),
        opt(helpers.write_list16),
        opt(helpers.write_list32),
        opt(helpers.write_list64),
    );
    let guard_link = match &f.guard {
        None => "λ _ => Refl()".to_owned(),
        Some(g) => format!("(Refl(), (Refl(), {}))", linked(&g.calls)),
    };
    let k = f.params.len();
    let all_checked = format!("{0}(){1}", "(Refl(), λ _ => ".repeat(k), ")".repeat(k));
    let (each, made) = made(code, true);
    let tail = proof_tail(questions, emitted, Options::default(), true);
    format!(
        "// `heather run` wrote this proof for a standalone CLI runner.
{}
namespace Proof {{
{}{whole_defs}    fn program → Native::Program {{ Native::program_of(whole.parts) }}
{called_links}
    theorem runner_links: Native::Cli::RunnerLinks(_, _, {name}::native, {name}::tests, {guard_opt}, runner_spec, program) {{
        Native::Cli::RunnerLinks::mk(
            called_{},
            called_{},
            called_{},
            {parse_links},
            {format_links},
            called_{target_c},
            {guard_link},
            {all_checked},
        )
    }}

    fn promise → whole.Promise() {{ Native::Cli::runner_promise({name}::native, {name}::tests, runner_spec, Refl()) }}

    theorem keeps: whole.Keeps(promise) {{
        Native::Cli::runner_keeps(
            {name}::native,
            {name}::tests,
            Native::routines(all),
            all.compiled(),
            {start},
            Native::StackMode::system,
            {guard_opt},
            runner_spec,
            Refl(),
            Refl(),
            ⟨_, Refl()⟩,
            runner_links,
        )
    }}

    // The compiler makes this code.
{each}    theorem tested(ok: whole.code.ok = true): all.compiled().ok = true {{ ok }}

    theorem right: whole.Right() {{ λ ok => Native::pieces_compile(rules, all, {made}, tested(ok)) }}

{tail}}}
",
        questions.head,
        questions.natives.borrow(),
        helpers.stack_from,
        helpers.arg_count,
        helpers.wrong_count,
    )
}
