//! `compile-x86` through the verified lowering
//! (issues/function-ir-verified-lowering.md, round 4).
//!
//! The function and the functions it calls are reflected into a FunctionIR
//! program. Word exports and spans with a checked completion proof can
//! use `Program::lower` with a placement and stack table checked one
//! routine at a time. See `shared` and `spans`.
//!
//! The remaining programs use `function_ir_compile`. The program is
//! lowered by `lower_program` with the heuristic's placement,
//! evaluable (checked by `program_scan_at`, one pass over each function
//! against a table of the functions' arities, and
//! `program_scan_at_evaluable`; issues/function-ir-evaluable-quadratic.md),
//! evaluating to the source function, and so returning the
//! source's value at the function's label. Nothing in it is about this
//! program's code beyond equations the kernel checks by evaluation. The
//! bytes and the entry offset are evaluated here, from the same
//! definitions, and stated in the certificate as literals.
//!
//! Everything is a function at a time: the placement, the emission and the
//! scan are each read and each stated per function, and the layout and the
//! bytes by a table of the labels (`labels.rs`), so what a certificate
//! costs to make and to check follows the program's size and its largest
//! function, never their product
//! (issues/compile-x86-certificate-memory.md).

use std::collections::BTreeSet;

use heather_elab::{Elaborator, function_ir_source};

use super::answers::{Answers, Reading};

mod entry;
mod emission;
mod indirect;
mod levels;
mod shared;
mod spans;
mod translation;

/// Describe the same checked certificate on fresh and memoized builds.
pub(super) fn backend(certificate: &str) -> &'static str {
    if certificate.contains(shared::IMPORTS) { "bytes_level_routines" } else { "function_ir_compile" }
}

pub(super) struct Compiled {
    /// The certificate's source.
    pub text: String,
    /// The whole program's code, every function in it.
    pub bytes: Vec<u8>,
    /// Where the exported function starts.
    pub entry: usize,
    /// Where each of the program's other exported functions starts, as the
    /// shape lists them.
    pub entries: Vec<usize>,
    /// The stack the exported function's theorem asks for below its return
    /// address (its row of the room table, `program_rooms_by`: its frame,
    /// sized by what it saves and whether it calls, and the deepest
    /// callee's room with a call's 24 bytes below it), and each other
    /// exported function's, as `entries` lists them.
    pub room: u64,
    pub rooms: Vec<u64>,
}

const IMPORTS: &[&str] = &["function_ir", "function_ir_eval", "function_ir_lower", "function_ir_lower_structured",
    "function_ir_lower_calls", "function_ir_compile", "x86_64", "x86_64_block", "x86_64_fetch", "x86_64_data_read",
    "x86_64_fetched_code", "x86_64_stack", "x86_64_asm", "x86_64_asm_runs", "x86_64_asm_table", "x86_64_stack_runs", "bitvec", "bool", "list",
    "logic", "nat", "option", "function_ir_correct", "function_ir_sysv"];

/// What a program that is lent buffers needs besides: that it stores into
/// none, and the laws its buffers are lent under.
const LENT_IMPORTS: &[&str] = &["function_ir_writes", "function_ir_lower_reads", "x86_64_memory_contract", "function_ir_state", "function_ir_borrows", "function_ir_sysv_spans"];

/// And what one that stores into them needs: the run of a program over a
/// file, and the ending the generator states it with.
const WRITTEN_IMPORTS: &[&str] = &["function_ir_run", "rt_file_loop", "rt_file_returns"];

/// What a program and its agreement need (`heather reflect`'s module).
pub(super) const PROGRAM_IMPORTS: &[&str] = &["function_ir", "function_ir_eval", "function_ir_compile", "bitvec", "bool", "list", "logic", "nat", "option"];

/// The program for `source` when the verified lowering's fragment covers it.
pub(super) fn reflect(elab: &Elaborator, source: &str) -> Result<function_ir_source::ReflectedProgram, String> {
    function_ir_source::reflect_program(elab, source).map_err(|e| e.to_string())
}

/// What the certificate is about: a FunctionIR program, its functions
/// `{prefix}_fn{k}()` and lists `{prefix}_first_{k}()` defined, its
/// function `root` the exported one, and the theorem `{prefix}_agrees` that
/// it evaluates to the source function (`answer`, over `a0, a1, …`).
pub(super) struct Shape {
    pub functions: usize,
    pub root: usize,
    /// How many words the code takes.
    pub arity: usize,
    /// How many parameters the theorems quantify over: the words, but for
    /// an enum (`enums`), one parameter that is passed as several.
    pub params: usize,
    /// Imports and the program's definitions.
    pub definitions: String,
    /// `{prefix}_evaluable` and `{prefix}_agrees`.
    pub agreement: String,
    pub answer: String,
    /// For a program that is lent spans, the same over the slices
    /// `s0, s1, …` the certificate's `_returns` is stated at
    /// (`Prog::ComputesOn`, function_ir_borrows): each span its slice's
    /// bytes and its length word the slice's length.
    pub on: String,
    /// For a program that is lent spans (a `runtime fn` reading
    /// `List<BitVec(8)>` parameters): how many buffers each function takes,
    /// by function. The code's arguments are then each span's address and
    /// length, the root's spans first, and its words after them.
    pub lent: Option<Vec<u64>>,
    /// For a program that stores into the spans it is lent (a `runtime fn`
    /// whose type ends in `Mutated`): which of the root's buffers it stores
    /// into, by buffer. The certificate's lending lets exactly those be
    /// written.
    pub marks: Option<Vec<bool>>,
    /// For a program that stores into its spans and calls over views of
    /// them: each function's row of marks, by function, a mark for each
    /// buffer the function is lent (`program_marked`). One list of marks
    /// cannot state such a program, since a callee numbers its views and
    /// not its caller's buffers; the root's row is then `marks`.
    pub tables: Option<Vec<Vec<bool>>>,
    /// The program's other functions exported beside its root
    /// ([`runtime_entries`]).
    pub entries: Vec<Entry>,
    /// Whether the code is lowered from the program the optimizer makes of
    /// this one ([`optimize`]): its definitions are then `{prefix}_cut_…`,
    /// and the checks the lowering needs are stated of them.
    pub optimize: bool,
    /// For a function that returns a record of two words
    /// (docs/native/runtime-fn-setups-design.md §16.16): the words after
    /// `answer` it returns in RDX, as a list, with `{prefix}_agrees_also`
    /// in the agreement.
    pub rest: Option<String>,
    /// For a function taking enums (docs/native/runtime-fn-setups-design.md
    /// §16.16): each enum parameter's position and its entry in the
    /// generator's type table `table` (`{source}::world.tys`). Such a
    /// parameter is quantified as the enum and passed as its words, its tag
    /// word and then its payload's slots (`RecInfo::enum_words`), so the
    /// certificate speaks of real values only, and states no
    /// `Prog::Implements`, which is over every word.
    pub enums: Vec<(usize, u64)>,
    pub table: String,
    /// For a function returning a record of three words or more
    /// (docs/native/runtime-fn-setups-design.md §16.20): how many words it
    /// returns past its first. The program is then the function's with its
    /// export as the root (`sret_export`), lent the structure by its
    /// address alone, and `rest` the record's fields after the first. With
    /// it the source function, whose words its generator states at every
    /// file (`{source}::agrees_at`, `agrees_also_at`).
    pub sret: Option<(usize, String)>,
    /// Whether a function of the program calls itself
    /// (docs/native/runtime-fn-recursion-design.md): its generator links it
    /// at one level and states the program at any more
    /// (`{source}::agrees_where`), where it is defined. The program is then
    /// the published one with its recursions at the compile's levels
    /// (`program_deepened`), no theorem states it defined everywhere, and
    /// `_agrees` and `_returns` take its definedness at their words as a
    /// premise.
    pub leveled: bool,
    /// Where the generator states such a program defined from its root
    /// (`{source}::defined_within`): the bound. For a recursion,
    /// `{source}::measure(a0, …) <= more`, its own measure at most the
    /// levels past the first; for a function that calls one,
    /// `{source}::within(more, a0, …).IsTrue()`, its calls within them.
    /// `_agrees` and `_returns` then take it in place of the definedness,
    /// and `_defined` states the definedness from it.
    pub within: Option<String>,
    /// A program with no function that calls itself but with a loop node:
    /// not total, since a node's `Until` is defined only where it ends, so
    /// `_defined_flat` states it defined at every word from the generator's
    /// `{source}::defined_within`, each node's part from its measure
    /// (docs/language/loop-combinator-design.md §6.9).
    pub flat: bool,
}

/// The stack a program with a function that calls itself may ask for
/// below its return address where `--stack` does not say.
pub(super) const DEFAULT_STACK: u64 = 65536;

/// Whether `compile-x86` runs the optimizer over a program that is lent
/// spans: it does unless `HEATHER_OPTIMIZE=off`, which is there to measure
/// what the passes buy and to tell a refusal of theirs from the lowering's.
fn optimizing() -> bool { std::env::var("HEATHER_OPTIMIZE").as_deref() != Ok("off") }

/// The stem the lowered program's definitions are named under: the
/// program's own, or `{prefix}_cut` where the optimizer has been over it
/// (`{prefix}_opt_…` is what its stage made, `{prefix}_cut_…` that with the
/// functions nothing reaches emptied).
fn lowered_stem(prefix: &str, optimize: bool) -> String { if optimize { format!("{prefix}_cut") } else { prefix.to_string() } }

/// Another function of a program, exported beside the program's root:
/// `symbol` the name it is linked under, `source` the Heather function,
/// `index` which of the program's functions it is and `arity` how many
/// words it takes.
pub(super) struct Entry {
    pub symbol: String,
    pub source: String,
    pub index: usize,
    pub arity: usize,
}

/// What a `runtime fn` does with spans: takes none, reads them
/// (`f::agrees_over`), or stores into one (`f::runs_over`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Spans { None, Read, Written }

/// How the generator states where a program with a recursion is defined
/// (docs/native/runtime-fn-recursion-design.md §10.6, §10.7): by the
/// program itself (`{source}::agrees_where` alone), by the root's measure
/// (a recursion, `{source}::measure`), or by the root's test of its
/// arguments (a function that calls one, `{source}::within`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Bound { Program, Measure, Test }

impl Shape {
    /// The Rust reflector's program, its agreement generated here.
    pub fn reflected(prefix: &str, program: &function_ir_source::ReflectedProgram) -> Shape {
        let root = &program.functions[program.root];
        let mut definitions = owner_imports(program);
        definitions.push_str(&program_text(prefix, program));
        Shape {
            functions: program.functions.len(),
            root: program.root,
            arity: root.arity,
            params: root.arity,
            definitions,
            agreement: agreement_text(prefix, program),
            answer: root.answer(&arguments(root.arity)),
            on: String::new(),
            lent: None,
            marks: None,
            tables: None,
            entries: Vec::new(),
            optimize: false,
            rest: None,
            enums: Vec::new(),
            table: String::new(),
            sret: None,
            leveled: false, within: None, flat: false,
        }
    }

    /// A `runtime fn`'s program, as its generator published it
    /// (`{source}::program`, its last function `source`, the others the
    /// runtime fns it reaches) with its agreement (`{source}::agrees`, from
    /// the functions' `Compile` instances, docs/native/runtime-fn-setups-design.md
    /// §16.9): nothing about the program is proved here.
    ///
    /// `widths` are the function's result's width and its parameters', as
    /// it crosses its boundary: a narrower word than 64 bits is passed as
    /// the low bits of its word (`runtime_low`) and returned zero-extended
    /// (`runtime_wide`), as the generator states its agreement
    /// (issues/runtime-repr-narrow-words.md).
    ///
    /// `fields`, for a function returning a record of two words, are the
    /// record's fields' names and widths: the first is the word it returns
    /// in RAX and the second the one in RDX (`{source}::agrees_also`), a
    /// narrow field zero-extended (§16.18).
    ///
    /// `result`, for a function returning an enum, is its table entry: the
    /// function returns the value's tag word (`RecInfo::enum_word`), and
    /// where `slot` its payload's one slot in RDX (`RecInfo::enum_rest`,
    /// `{source}::agrees_also`).
    ///
    /// `more`, for a program with a function that calls itself: its
    /// recursions run at `more + 1` levels (`program_deepened`), and its
    /// agreement is the generator's at them, where the program is defined
    /// (`{source}::agrees_where`). `bound`: whether the generator states that
    /// definedness from the function's measure or its test
    /// (`{source}::agrees_within`), the agreement's premise then.
    pub fn runtime(prefix: &str, owner: &str, source: &str, functions: usize, params: usize, arity: usize, widths: &[u64], fields: Option<&[(String, u64)]>,
        enums: &[(usize, u64)], result: Option<u64>, slot: bool, more: Option<u64>, bound: Bound, flat: bool) -> Shape {
        let parameters = arguments(params);
        let table = format!("{source}::world.tys");
        let narrowed: Vec<String> = parameters.iter().enumerate()
            .map(|(i, a)| match widths.get(i + 1) { Some(&1) => format!("runtime_bit_low({a})"), Some(&w) if w != 64 => format!("runtime_low({w}, {a})"), _ => a.clone() }).collect();
        let called = format!("{source}({})", narrowed.join(", "));
        // A field as the word it is returned in: a narrow one zero-extended,
        // an enum as its tag word.
        let field = |(name, w): &(String, u64)| match w { 1 => format!("runtime_bit_wide({called}.{name})"), 64 => format!("{called}.{name}"),
            w if *w >= ENUM_FIELD => format!("RecInfo::enum_word({table}, {}, {called}.{name})", w - ENUM_FIELD),
            w => format!("runtime_wide({w}, {called}.{name})") };
        let (answer, rest) = match fields {
            Some([first, others @ ..]) => (field(first),
                Some(format!("[{}]", others.iter().map(field).collect::<Vec<_>>().join(", ")))),
            _ => (match (result, widths.first()) {
                (Some(i), _) => format!("RecInfo::enum_word({table}, {i}, {called})"),
                (None, Some(&1)) => format!("runtime_bit_wide({called})"),
                (None, Some(&w)) if w != 64 => format!("runtime_wide({w}, {called})"),
                _ => called.clone(),
            }, match result {
                Some(i) if slot => Some(format!("RecInfo::enum_rest({table}, {i}, {called})")),
                _ => None,
            }),
        };
        let mut definitions = format!("import {owner};\nimport runtime;\n");
        // An enum's type and tag word are `rt`'s (`RecInfo::enum_at`, `enum_word`).
        if !enums.is_empty() || result.is_some() || fields.is_some_and(|fs| fs.iter().any(|(_, w)| *w >= ENUM_FIELD)) { definitions.push_str("import rt;\n"); }
        match more {
            None => definitions.push_str(&format!("\n// The program `runtime fn {source}` published, callees first: function `k` the one with `k` after it.
fn {prefix}_program() → List<Function> {{ {source}::program }}
")),
            Some(more) => {
                definitions.insert_str(0, "import function_ir_levels;\n");
                definitions.push_str(&format!("\n// The program `runtime fn {source}` published, callees first: function `k` the one with `k` after it. A function
// of it calls itself, and is published at one level: here each such runs at {levels}, as many as the stack the code may
// ask for holds (`program_deepened`, docs/native/runtime-fn-recursion-design.md).
fn {prefix}_program() → List<Function> {{ program_deepened({source}::program, {more}) }}
", levels = more + 1));
            }
        }
        for k in 0..functions {
            definitions.push_str(&format!("fn {prefix}_first_{k}() → List<Function> {{ {prefix}_program().drop({}) }}
fn {prefix}_fn{k}() → Function {{ match {prefix}_first_{k}() {{ Nil => Setup::code_of(None), Cons(function, _) => function }} }}
", functions - 1 - k));
        }
        let typed = typed_enums(&parameters, enums, &table);
        let words = words_enums(&parameters, enums, &table);
        let within = match (more, bound) {
            (Some(more), Bound::Measure) => Some(format!("{source}::measure({}) <= {more}", narrowed.join(", "))),
            (Some(more), Bound::Test) => Some(format!("{source}::within({})", std::iter::once(more.to_string()).chain(narrowed.iter().cloned()).collect::<Vec<_>>().join(", ")) + ".IsTrue()"),
            _ => None,
        };
        // What the bound says, for the certificate's reader.
        let stated = match (more, bound) {
            (Some(more), Bound::Test) => format!("the source function's calls stay within {more}, its recursions' levels past the
// first (`{source}::within`): the generator's theorem, from each function's test of its arguments (`link_defined_within`)."),
            (Some(more), _) => format!("the source function's measure is at most {more}, its levels past the
// first: the generator's theorem, from the function's own decrease at each call of itself (`link_defined_within`)."),
            _ => String::new(),
        };
        let agreement = match (more, &within) {
            // Where the root's bound holds: the generator read each
            // recursion's decrease off its body, so the program is defined
            // there (`{source}::defined_within`).
            (Some(more), Some(bound)) => format!("{evaluable}
// The program's function {f} is defined wherever {stated}
theorem {prefix}_defined({typed}{comma}within: {bound}): program_defined({prefix}_program(), {f}, {words}).IsTrue() {{
    {source}::defined_within({list}{comma}{more}, within)
}}

// And evaluates to the source function there (`program_eval_deepened_where`).
theorem {prefix}_agrees({typed}{comma}within: {bound}): program_eval({prefix}_program(), {f}, {words}) = {answer} {{
    {source}::agrees_within({list}{comma}{more}, within)
}}
", evaluable = evaluable_text_over(prefix, &format!("{prefix}_program()"), functions, &format!("{source}::arities"), &format!("{prefix}_outs()"), false),
                f = functions - 1, list = parameters.join(", "), comma = if parameters.is_empty() { "" } else { ", " }),
            // Where the program is defined at the words: within its
            // levels, which the premise states by the program itself.
            (Some(more), None) => format!("{evaluable}
// The program's function {f} evaluates to the source function wherever it is defined, which is where its recursions
// stay within their levels: the generator's theorem, from each function's `Compile` instance
// (`program_eval_deepened_where`).
theorem {prefix}_agrees({typed}{comma}defined: program_defined({prefix}_program(), {f}, {words}).IsTrue()): program_eval({prefix}_program(), {f}, {words}) = {answer} {{
    {source}::agrees_where({list}{comma}{more}, defined)
}}
", evaluable = evaluable_text_over(prefix, &format!("{prefix}_program()"), functions, &format!("{source}::arities"), &format!("{prefix}_outs()"), false),
                f = functions - 1, list = parameters.join(", "), comma = if parameters.is_empty() { "" } else { ", " }),
            (None, _) => format!("{evaluable}

// The program's function {f} evaluates to the source function: the
// generator's theorem, from each function's `Compile` instance.
theorem {prefix}_agrees({typed}): program_eval({prefix}_program(), {f}, {words}) = {answer} {{
    {source}::agrees({list})
}}
{flat}{also}", evaluable = evaluable_text_over(prefix, &format!("{prefix}_program()"), functions, &format!("{source}::arities"), &format!("{prefix}_outs()"), !flat),
            f = functions - 1, list = parameters.join(", "),
            flat = if flat { format!("
// The program holds a loop node, defined where it ends: at every word, from
// each function's part, a node's from its measure (`{source}::defined_within`,
// at any levels, which a program with no recursion does not read).
theorem {prefix}_defined_flat({typed}): program_defined({prefix}_program(), {f}, {words}).IsTrue() {{
    {source}::defined_within({list}{comma}0, trivial)
}}
", f = functions - 1, list = parameters.join(", "), comma = if parameters.is_empty() { "" } else { ", " }) } else { String::new() },
            also = match &rest {
                Some(rest) => format!("
// And the words it returns after the first, the record's fields after its
// first or the enum's slot, from the same instances (`{source}::agrees_also`).
theorem {prefix}_agrees_also({typed}): program_eval_also({prefix}_program(), {words}) = {rest} {{
    {source}::agrees_also({list})
}}

{quiet}
", list = parameters.join(", "), quiet = quiet_text(prefix, functions)),
                None => String::new(),
            }),
        };
        if rest.is_some() { definitions.insert_str(0, "import function_ir_writes;\n"); }
        Shape { functions, root: functions - 1, arity, params, definitions, agreement, answer, on: String::new(), lent: None, marks: None, tables: None, entries: Vec::new(), optimize: false, rest, enums: enums.to_vec(), table: format!("{source}::world.tys"), sret: None, leveled: more.is_some(), within, flat }
    }

    /// A `runtime fn` returning a record of three words or more, exported
    /// as System V returns such a structure, through memory
    /// (docs/native/runtime-fn-setups-design.md §16.20): the program is the
    /// function's (`{source}::program`, `functions` of them) with its export
    /// after it as the root (`sret_export`), which is lent the structure by
    /// its address, calls the function, stores each word it returns and
    /// returns the address. The function stores into nothing
    /// (`{prefix}_callees_quiet`), and its words are stated at every file
    /// (`{source}::agrees_at`, `agrees_also_at`), since it is called over
    /// the export's.
    pub fn runtime_sret(prefix: &str, owner: &str, source: &str, functions: usize, arity: usize, widths: &[u64], fields: &[(String, u64)]) -> Shape {
        let parameters = arguments(arity);
        let table = format!("{source}::world.tys");
        let narrowed: Vec<String> = parameters.iter().enumerate()
            .map(|(i, a)| match widths.get(i + 1) { Some(&1) => format!("runtime_bit_low({a})"), Some(&w) if w != 64 => format!("runtime_low({w}, {a})"), _ => a.clone() }).collect();
        let called = format!("{source}({})", narrowed.join(", "));
        let field = |(name, w): &(String, u64)| match w { 1 => format!("runtime_bit_wide({called}.{name})"), 64 => format!("{called}.{name}"),
            w if *w >= ENUM_FIELD => format!("RecInfo::enum_word({table}, {}, {called}.{name})", w - ENUM_FIELD),
            w => format!("runtime_wide({w}, {called}.{name})") };
        let answer = field(&fields[0]);
        let rest = format!("[{}]", fields[1..].iter().map(field).collect::<Vec<_>>().join(", "));
        let more = fields.len() - 1;
        let m = functions + 1;
        let mut definitions = format!("import function_ir_writes;\nimport function_ir_export;\nimport {owner};\nimport runtime;\n");
        if fields.iter().any(|(_, w)| *w >= ENUM_FIELD) { definitions.push_str("import rt;\n"); }
        definitions.push_str(&format!("
// The program `runtime fn {source}` published, callees first, with its
// export after it: function {functions}, lent the structure by its address,
// calls function {callee} and stores the {words} words it returns.
fn {prefix}_program() → List<Function> {{ Cons(sret_export({callee}, {arity}, {more}), {source}::program) }}

// How many buffers each function is lent: the export the structure, the
// others none.
fn {prefix}_counts() → List<Nat> {{ program_counts({prefix}_program()) }}
", callee = functions - 1, words = more + 1));
        for k in 0..m {
            definitions.push_str(&format!("fn {prefix}_first_{k}() → List<Function> {{ {prefix}_program().drop({}) }}
fn {prefix}_fn{k}() → Function {{ match {prefix}_first_{k}() {{ Nil => Setup::code_of(None), Cons(function, _) => function }} }}
", m - 1 - k));
        }
        let agreement = quiet_text_over(&format!("{prefix}_callees"), &format!("{source}::program"), functions);
        Shape { functions: m, root: functions, arity, params: arity, definitions, agreement, answer, on: String::new(), lent: Some((0..m).map(|k| u64::from(k == functions)).collect()), marks: None,
            tables: None, entries: Vec::new(), optimize: false, rest: Some(rest), enums: Vec::new(), table, sret: Some((more, source.to_string())), leveled: false, within: None, flat: false }
    }

    /// A `runtime fn` that reads spans: its program is lent buffers
    /// (`counts`, by function), stores into none (`{prefix}_quiet`, by
    /// evaluation), and over any file evaluates to the function at the
    /// file's spans (`{source}::agrees_over`, the generator's theorem).
    /// `arity` counts the code's words: an address and a length for each
    /// span, then the function's own.
    pub fn runtime_lent(prefix: &str, owner: &str, source: &str, functions: usize, arity: usize, counts: Vec<u64>) -> Shape {
        let parameters = arguments(arity);
        let spans = counts[functions - 1] as usize;
        // The function at the file: span `j` where the code takes its
        // address, its length and the words as they are passed.
        let at_file: Vec<String> = parameters.iter().enumerate()
            .map(|(i, a)| if i < 2 * spans && i % 2 == 0 { format!("now.span({})", i / 2) } else { a.clone() }).collect();
        let answer = format!("{source}({})", at_file.join(", "));
        let on = format!("{source}({})", on_slices(&parameters, spans, 0).join(", "));
        let mut definitions = format!("import {owner};\nimport runtime;\nimport rt;\n");
        for name in LENT_IMPORTS { definitions.push_str(&format!("import {name};\n")); }
        definitions.push_str(&format!("\n// The program `runtime fn {source}` published, callees first: function `k` the one with `k` after it.
fn {prefix}_program() → List<Function> {{ {source}::program }}

// How many buffers each function is lent, by function: the table the
// functions are emitted and called under.
fn {prefix}_counts() → List<Nat> {{ [{}] }}
", counts.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(", ")));
        for k in 0..functions {
            definitions.push_str(&format!("fn {prefix}_first_{k}() → List<Function> {{ {prefix}_program().drop({}) }}
fn {prefix}_fn{k}() → Function {{ match {prefix}_first_{k}() {{ Nil => Setup::code_of(None), Cons(function, _) => function }} }}
", functions - 1 - k));
        }
        let typed = typed(&parameters);
        // Both programs store into no buffer: the source's evaluation is
        // then what it does over the file, and the lowered one needs
        // nothing lent to write.
        let optimize = optimizing();
        let quiet = if optimize { format!("{}\n\n{}", quiet_text(prefix, functions), quiet_text(&lowered_stem(prefix, true), functions)) }
            else { quiet_text(prefix, functions) };
        let agreement = format!("{evaluable}

{quiet}

// Over any file, the program's function {f} evaluates to the source function
// at the file's spans: the generator's theorem, from each function's
// `Compile` instance.
theorem {prefix}_agrees(now: Buffers(), {typed}): program_eval_over(now, {prefix}_program(), {f}, [{list}]) = {answer} {{
    {source}::agrees_over(now, {list})
}}
", evaluable = evaluable_text(prefix, functions, &format!("{source}::arities")), f = functions - 1,
            list = parameters.join(", "));
        Shape { functions, root: functions - 1, arity, params: arity, definitions, agreement, answer, on, lent: Some(counts), marks: None, tables: None, entries: Vec::new(), optimize, rest: None, enums: Vec::new(), table: String::new(), sret: None, leveled: false, within: None, flat: false }
    }

    /// A `runtime fn` that stores into the first span it is lent: its
    /// program's every store is into a buffer `marks` marks
    /// (`{prefix}_within`, by evaluation), and over any file whose first
    /// span is `span` it runs to the source function there
    /// (`{source}::runs_over`, the generator's theorem): the word it
    /// answers, and the span as it leaves it. The code's words are the
    /// span's address, then the function's own, its length parameter first;
    /// a span it only reads is the file's, where the code takes its address
    /// (`Setup::span_at(rest, k)` for the function's span `k + 1`).
    ///
    /// A program that calls over views of its spans is given with `tables`,
    /// a row of marks for each function, and what is evaluated of it is
    /// `{prefix}_marked` (`program_marked`): each function's stores are
    /// into buffers its own row marks, and each call over views is of a
    /// callee whose row the views meet.
    ///
    /// `over` is the function over the span the theorem is stated at: the
    /// source function itself, or for a function of a laid record the
    /// function over the span that holds the record (`{source}::bytes`).
    pub fn runtime_written(prefix: &str, owner: &str, source: &str, over: &str, functions: usize, arity: usize, counts: Vec<u64>, marks: Vec<bool>,
        tables: Option<Vec<Vec<bool>>>) -> Shape {
        let parameters = arguments(arity);
        let spans = counts[functions - 1] as usize;
        let own = (1..arity).map(|i| if i % 2 == 0 && i < 2 * spans { format!("Setup::span_at(rest, {})", i / 2 - 1) } else { parameters[i].clone() })
            .collect::<Vec<_>>().join(", ");
        let comma = if own.is_empty() { "" } else { ", " };
        let answer = format!("{over}(span{comma}{own})");
        let on = format!("{over}({})", on_slices(&parameters, spans, 0).join(", "));
        let mut definitions = format!("import {owner};\nimport runtime;\nimport rt;\n");
        for name in LENT_IMPORTS.iter().chain(WRITTEN_IMPORTS) { definitions.push_str(&format!("import {name};\n")); }
        definitions.push_str(&format!("\n// The program `runtime fn {source}` published, callees first: function `k` the one with `k` after it.
fn {prefix}_program() → List<Function> {{ {source}::program }}

// How many buffers each function is lent, by function: the table the
// functions are emitted and called under.
fn {prefix}_counts() → List<Nat> {{ [{}] }}

// Which buffers the program stores into, by buffer: the ones its caller
// lends it to write.
fn {prefix}_marks() → List<Bool> {{ [{}] }}
", counts.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(", "),
            marks.iter().map(|mark| if *mark { "True" } else { "False" }).collect::<Vec<_>>().join(", ")));
        if let Some(tables) = &tables {
            definitions.push_str(&format!("
// Which buffers each function stores into, by function and then by its own
// buffers: a callee over views numbers its views.
fn {prefix}_tables() → List<List<Bool>> {{ [{}] }}
", tables.iter().map(|row| format!("[{}]", row.iter().map(|mark| if *mark { "True" } else { "False" }).collect::<Vec<_>>().join(", ")))
                .collect::<Vec<_>>().join(", ")));
        }
        for k in 0..functions {
            definitions.push_str(&format!("fn {prefix}_first_{k}() → List<Function> {{ {prefix}_program().drop({}) }}
fn {prefix}_fn{k}() → Function {{ match {prefix}_first_{k}() {{ Nil => Setup::code_of(None), Cons(function, _) => function }} }}
", functions - 1 - k));
        }
        let typed = typed(&parameters);
        // What the program stores into is checked of the functions lowered.
        let optimize = optimizing();
        let stem = lowered_stem(prefix, optimize);
        let agreement = format!("{evaluable}

{within}

// Over any file whose first span is `span`, the program's function {f} run
// on the span's place and its words ends as the source function does at the
// span: its word, and the span as it leaves it, the rest of the file as it
// was. The generator's theorem, from each function's `CompileSpan` instance.
theorem {prefix}_runs(span: List<BitVec(8)>, rest: Buffers(), {typed}):
    program_run({prefix}_program(), Cons(span, rest), {f}, [{list}]) = FTm::end_of(rest, {answer}) {{
    {source}::runs_over(span, rest, {list})
}}
", evaluable = evaluable_text(prefix, functions, &format!("{source}::arities")),
            within = if tables.is_some() { marked_text(prefix, &stem) } else { within_text(prefix, &stem, functions) }, f = functions - 1,
            list = parameters.join(", "));
        Shape { functions, root: functions - 1, arity, params: arity, definitions, agreement, answer, on, lent: Some(counts), marks: Some(marks), tables, entries: Vec::new(), optimize, rest: None, enums: Vec::new(), table: String::new(), sret: None, leveled: false, within: None, flat: false }
    }
}

/// A `runtime fn`'s [`Shape`]: how many functions its published program
/// has and how many words the function takes, read off the published
/// values; for one over spans, how many buffers each function of the
/// program is lent as well, and for one that stores into them, which of
/// the root's buffers the program stores into.
/// `more`: where a function of the program calls itself, how many levels
/// its recursions run at past the first ([`levels_within`]).
pub(super) fn runtime_shape(elab: &Elaborator, prefix: &str, owner: &str, source: &str, spans: Spans, more: u64) -> Result<Shape, String> {
    let probe = format!("{prefix}_shape");
    let lent = spans != Spans::None;
    // The rows' search is in a writer's scope: `runtime_file`, which every
    // module with a `runtime fn` over a span it writes imports, imports it.
    // A function lent nothing: the widths its result and its parameters
    // cross its boundary at (`Fun::edge_widths`).
    // A `Bool` as width 1: its word's lowest bit in, zero-extended out
    // (`runtime_bit_low`, `runtime_bit_wide`).
    let width = "(λ (p: Ty) => match p { Bit => 1, _ => p.edge_width() })";
    let (imports, counts) = match spans {
        Spans::None => ("", format!("Cons({width}({source}::rt.result), {source}::rt.params.map({width})) ++ Cons(match {source}::rt.result {{ Enum(i) => i + 1, _ => 0 }}, {source}::rt.params.map(λ p => match p {{ Enum(i) => i + 1, Named(i) => match {source}::world.tys.fields(i).len().leb(1) {{ True => 0, False => {RECORD} + i + 1 }}, _ => 0 }})) ++ [Ty::spans({source}::world.tys, {source}::rt.params), {source}::code.also.len(), Cons({source}::rt.result, {source}::rt.params).filter(λ p => match p {{ Named(i) => Ty::slots_share({source}::world.tys.fields(i)), _ => False }}).len()]")),
        Spans::Read => ("import function_ir_lower_calls;\nimport function_ir_writes;\n", format!("program_counts({source}::program)")),
        Spans::Written => ("import function_ir_lower_calls;\nimport function_ir_writes;\nimport function_ir_rows;\n",
            format!("program_counts({source}::program)")),
    };
    // A writer's marks follow its counts: a one for a buffer some function
    // of the program stores into.
    // Then whether the program calls over views, and where it does, the rows
    // of marks it links under (`program_rows`, a search whose answer the
    // certificate checks), each function's padded to the buffers it is lent.
    let marks = if spans == Spans::Written {
        format!(" ++ (program_marks({source}::program, 0, lent_count(program_counts({source}::program), {source}::program.len() - 1)) ++
        match program_lendless({source}::program) {{
            True => [0],
            False => Cons(1, {prefix}_rows(program_rows({source}::program), program_counts({source}::program), 0, {source}::program.len())),
        }})")
    } else { String::new() };
    let rows = if spans == Spans::Written {
        format!("fn {prefix}_row(row: List<Bool>, at, count: Nat) → List<Nat> {{
    match count {{ Zero => [], Succ(k) => Cons(match marked(row, at) {{ True => 1, False => 0 }}, {prefix}_row(row, Succ(at), k)) }}
}}
fn {prefix}_rows(rows: List<List<Bool>>, counts: List<Nat>, f, functions: Nat) → List<Nat> {{
    match functions {{ Zero => [], Succ(k) => {prefix}_row(marks_row(rows, f), 0, lent_count(counts, f)) ++ {prefix}_rows(rows, counts, Succ(f), k) }}
}}\n")
    } else { String::new() };
    let owner_surface = heather_elab::surface_module_name(owner);
    let text = format!("import {owner_surface};\nimport runtime;\nimport rt;\nimport nat;\nimport list;\nimport function_ir;\n{imports}
{rows}fn {prefix}_shape() → List<Nat> {{ Cons({source}::program.len(), Cons({source}::rt.params.len(), {counts}{marks})) }}
fn {prefix}_outs() → List<Nat> {{ {source}::program.map(λ (f: Function) => f.also.len()) }}
fn {prefix}_field_widths() → List<Nat> {{ match {source}::rt.result {{
    Named(i) => {source}::world.tys.recs(i).fields.map(λ (t: Ty) => match t {{ Enum(j) => {ENUM_FIELD} + j, _ => {width}(t) }}), _ => [] }} }}\n");
    let mut fork = elab.fork();
    fork.elab_module_source(&probe, &text).map_err(|e| e.render(&text))?;
    let numbers = function_ir_source::evaluate_numbers(&fork, &format!("{probe}::{prefix}_shape")).map_err(|e| e.to_string())?;
    // How many words each function returns past its first, the last
    // function's first: the table its totality is checked against a
    // function at a time (`program_total_at`), read here so that no check
    // evaluates a callee to learn it.
    let outs = function_ir_source::evaluate_numbers(&fork, &format!("{probe}::{prefix}_outs")).map_err(|e| e.to_string())?;
    // A writer of its span answering several words (a record or an enum of
    // words, docs/native/runtime-fn-setups-design.md §16.21) states them at
    // every file (`f::runs_over` at `FTm::ended_all`), but its certificate
    // and its signature are a word and the span: refused by name rather
    // than exported as its first word.
    if spans == Spans::Written && outs.last().is_some_and(|more| *more > 0) {
        return Err(format!("`{source}` stores into its span and returns {} words: compile-x86 exports a writer of one word beside its span \
            (docs/native/runtime-fn-setups-design.md §16.21)", outs.last().map_or(1, |more| more + 1)));
    }
    let table = format!("\n// How many words each function returns past its first, the last function's first.
fn {prefix}_outs() → List<Nat> {{ [{}] }}\n", outs.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", "));
    let shape = runtime_shape_of(elab, prefix, owner, source, spans, lent, &fork, &numbers, more);
    shape.map(|mut shape| { shape.definitions.push_str(&table); shape })
}

/// [`runtime_shape`] once its probe is read: `numbers` its counts.
fn runtime_shape_of(elab: &Elaborator, prefix: &str, owner: &str, source: &str, spans: Spans, lent: bool, fork: &Elaborator, numbers: &[u64], more: u64) -> Result<Shape, String> {
    // A program with a function that calls itself states its agreement
    // where it is defined (`{source}::agrees_where`).
    let leveled = elab.qualified_global(&format!("{source}::agrees_where")).is_some();
    match numbers[..] {
        [_, arity, ..] if arity > 8 && lent => Err(format!("`{source}` takes {arity} words{}: compile-x86 passes at most eight, six in registers and two on the stack",
            if lent { ", an address and a length for each span among them" } else { "" })),
        [functions, params, ref both @ ..] if functions >= 1 && !lent && both.len() == 2 * params as usize + 5 => {
            let (widths, codes) = both.split_at(params as usize + 1);
            // Then how many words the parameters cross in (`Ty::spans`): an
            // enum its tag word and a word for each slot of its payload;
            // how many words the result has past its first; and how many
            // of the result and parameters are records with two narrow
            // fields side by side (`Ty::slots_share`).
            let (codes, arity, also, shared) = (&codes[..codes.len() - 3], codes[codes.len() - 3], codes[codes.len() - 2], codes[codes.len() - 1]);
            // A C structure lays two narrow fields side by side in one
            // eightbyte, which System V passes in one register; a record
            // here crosses in a word a field. Refused rather than stated
            // at a layout no C caller uses.
            if shared > 0 {
                return Err(format!("`{source}` takes or returns a record with two narrow fields side by side: a C structure of them packs both \
                    into one register, where compile-x86 passes a word a field (docs/native/runtime-fn-setups-design.md §16.18)"));
            }
            // Include the hidden System V result pointer in the count
            // passed to the private entry and in the fallback's cap.
            let incoming = arity.saturating_add(u64::from(also > 1));
            if incoming > 8 && (leveled || widths.iter().any(|&n| n != 64) || codes.iter().any(|&n| n != 0)) {
                return Err(format!("`{source}` takes {incoming} incoming words: more than eight requires an acyclic function of full-width words"));
            }
            if incoming > heather_cli::owned_image::MAX_WORDS as u64 {
                return Err(format!("`{source}` takes {incoming} words{}, exceeding the private frame limit of {}",
                    if also > 1 { " including the result pointer" } else { "" }, heather_cli::owned_image::MAX_WORDS));
            }
            // A C caller is handed RAX and RDX: a record of more words is
            // returned through memory, by an export of its own (§16.20),
            // which takes the structure's address as its first word.
            if leveled && also > 0 {
                return Err(format!("`{source}` returns {} words and its program has a function that calls itself: compile-x86 exports such a \
                    function of one word yet (docs/native/runtime-fn-recursion-design.md)", also + 1));
            }
            if also > 1 {
                if !elab.qualified_global(&format!("{source}::agrees_at")).is_some() {
                    return Err(format!("`{source}` returns {} words: compile-x86 exports a record of three words or more through memory when its \
                        words are stated at every file (`{source}::agrees_at`), which its generator states for a function of plain words \
                        (docs/native/runtime-fn-setups-design.md §16.20)", also + 1));
                }
                let fields = runtime_fields(fork, prefix, source, also as usize + 1)?;
                return Ok(Shape::runtime_sret(prefix, owner, source, functions as usize, arity as usize, widths, &fields));
            }
            // An enum result's table entry, then each enum parameter, by
            // position, and its table entry (a record of several words
            // past `RECORD`).
            let result = match codes[0] { 0 => None, code => Some(code - 1) };
            let enums: Vec<(usize, u64)> = codes[1..].iter().enumerate().filter(|(_, code)| **code > 0).map(|(i, code)| (i, code - 1)).collect();
            // A record of two words as the result: its fields' names, as
            // the generator spells them (`{source}::fields`).
            let also = elab.qualified_global(&format!("{source}::agrees_also")).is_some();
            // An enum result with its slot in RDX: no names to read.
            let slot = also && result.is_some();
            let fields = if also && !slot { Some(runtime_fields(fork, prefix, source, 2)?) } else { None };
            // Where the generator states the program defined from its
            // root: a recursion's measure, or a caller's test.
            let bound = if elab.qualified_global(&format!("{source}::agrees_within")).is_none() { Bound::Program }
                else if elab.qualified_global(&format!("{source}::within")).is_some() { Bound::Test } else { Bound::Measure };
            Ok(Shape::runtime(prefix, owner, source, functions as usize, params as usize, arity as usize, widths, fields.as_deref(), &enums, result, slot,
                leveled.then_some(more), bound, !leveled && elab.qualified_global(&format!("{source}::defined_within")).is_some()))
        }
        [functions, arity, ref counts @ ..] if functions >= 1 && spans == Spans::Read && counts.len() == functions as usize =>
            Ok(Shape::runtime_lent(prefix, owner, source, functions as usize, arity as usize, counts.to_vec())),
        [functions, arity, ref rest @ ..] if functions >= 1 && spans == Spans::Written && rest.len() > functions as usize => {
            let (counts, after) = rest.split_at(functions as usize);
            // The generator states a writer's run over a file whose first
            // span is the function's (`f::runs_over`) and whose other spans
            // it leaves: the written span is lent first, and the spans
            // after it are only read.
            let spans = counts[functions as usize - 1];
            if (after.len() as u64) < spans + 1 { return Err(format!("`{source}::program` did not read back")); }
            let (marks, lends) = after.split_at(spans as usize);
            // A program that calls over views has a row for each function,
            // and the root's row is what its caller lends to write.
            let tables = match lends {
                [0] => None,
                [1, rows @ ..] if rows.len() as u64 == counts.iter().sum::<u64>() => {
                    let mut at = 0;
                    Some(counts.iter().map(|count| {
                        let row = rows[at..at + *count as usize].iter().map(|mark| *mark != 0).collect::<Vec<bool>>();
                        at += *count as usize;
                        row
                    }).collect::<Vec<_>>())
                }
                _ => return Err(format!("`{source}::program` did not read back")),
            };
            let marks: Vec<bool> = match &tables {
                Some(tables) => tables[functions as usize - 1].clone(),
                None => marks.iter().map(|mark| *mark != 0).collect(),
            };
            if spans < 1 || arity < 2 * spans || !marks[0] || marks[1..].iter().any(|mark| *mark) {
                return Err(format!("`{source}` stores into its span and its program is lent {spans} buffers, marked {marks:?}: compile-x86 exports a \
                    writer of its first span, which may read the spans after it"));
            }
            // A function of a laid record is compiled as the function
            // over the span that holds the record, which its generator
            // publishes beside the record-level theorem.
            let over = if elab.qualified_global(&format!("{source}::runs_held")).is_some() { format!("{source}::bytes") } else { source.to_string() };
            Ok(Shape::runtime_written(prefix, owner, source, &over, functions as usize, arity as usize, counts.to_vec(), marks, tables))
        }
        _ => Err(format!("`{source}::program` did not read back")),
    }
}

/// The names of a record result's `count` fields, as the generator spells
/// them (`{source}::fields`), each with its width: a narrow field is
/// returned zero-extended, as the generator states it (§16.18), and an
/// enum field as its tag word, its width past `ENUM_FIELD`.
fn runtime_fields(fork: &Elaborator, prefix: &str, source: &str, count: usize) -> Result<Vec<(String, u64)>, String> {
    let codes = function_ir_source::evaluate_numbers(fork, &format!("{source}::fields")).map_err(|e| e.to_string())?;
    let names: Vec<String> = codes.split(|code| *code == 0).filter(|name| !name.is_empty())
        .map(|name| name.iter().filter_map(|code| char::from_u32(*code as u32)).collect()).collect();
    if names.len() != count { return Err(format!("`{source}::fields` did not read back as {count} names")); }
    let widths = function_ir_source::evaluate_numbers(fork, &format!("{prefix}_shape::{prefix}_field_widths")).map_err(|e| e.to_string())?;
    if widths.len() != count { return Err(format!("`{source}`'s result's fields did not read back as {count} widths")); }
    Ok(names.into_iter().zip(widths).collect())
}

/// The program's other functions to export, `wanted` (each a module and a
/// function in it), found in the program `source`'s generator published and
/// added to `shape` with their agreements: the program's function there
/// evaluates to the Heather function, which is the generator's theorem
/// about every function of the program (`{source}::sourced`) read at that
/// one. Where a function is comes from the names the generator published
/// (`{source}::names`), and a name is only where to look: the agreement is
/// what the kernel checks, so a function found in the wrong place is a
/// refused certificate, never an export of something else.
///
/// What is taken for now, each of the others refused by name
/// (issues/linked-program-entries-limits.md): a program that stores into
/// no span, and of it the functions lent none, which are functions of
/// words whatever the root is lent.
pub(super) fn runtime_entries(elab: &Elaborator, prefix: &str, owner: &str, source: &str, shape: &mut Shape, wanted: &[(String, String)]) -> Result<(), String> {
    if wanted.is_empty() { return Ok(()); }
    if shape.leveled {
        return Err(format!("`{source}`'s program has a function that calls itself: compile-x86 exports another function of a program only where \
            the program is defined at every word (issues/linked-program-entries-limits.md)"));
    }
    if shape.sret.is_some() {
        return Err(format!("`{source}` returns its record through memory: compile-x86 exports another function of a program only beside a \
            root returning its words in registers (issues/linked-program-entries-limits.md)"));
    }
    if shape.marks.is_some() {
        return Err(format!("`{source}` stores into its span: compile-x86 exports another function of a program only where the program \
            stores into no span (issues/linked-program-entries-limits.md)"));
    }
    let probe = format!("{prefix}_entries");
    let owner_surface = heather_elab::surface_module_name(owner);
    let text = format!("import {owner_surface};\nimport runtime;\nimport list;\n
fn {prefix}_names() → List<Nat> {{ {source}::names }}
fn {prefix}_taken() → List<Nat> {{ {source}::arities }}\n");
    let mut fork = elab.fork();
    fork.elab_module_source(&probe, &text).map_err(|e| e.render(&text))?;
    let read = |item: &str| function_ir_source::evaluate_numbers(&fork, &format!("{probe}::{prefix}_{item}")).map_err(|e| e.to_string());
    // Each function's name, a zero after it, the first function's first;
    // and how many words each takes, the last function's first.
    let codes = read("names")?;
    let names: Vec<String> = codes.split(|code| *code == 0).take(shape.functions)
        .map(|name| name.iter().filter_map(|code| u32::try_from(*code).ok().and_then(char::from_u32)).collect()).collect();
    let taken = read("taken")?;
    if names.len() != shape.functions || taken.len() != shape.functions || codes.last() != Some(&0) {
        return Err(format!("`{source}::names` did not read back"));
    }
    let mut imports = String::new();
    for (module, function) in wanted {
        let named = format!("{module}::{function}");
        let found: Vec<usize> = names.iter().enumerate().filter(|(_, name)| *name == function).map(|(index, _)| index).collect();
        let index = match found[..] {
            [index] => index,
            [] => return Err(format!("`{named}` is no function of `{source}`'s program, which has: {}", names.join(", "))),
            _ => return Err(format!("`{function}` names {} functions of `{source}`'s program: an entry is found by its name", found.len())),
        };
        if index == shape.root { return Err(format!("`{named}` is the program's own function: an entry is another of its functions")); }
        if shape.entries.iter().any(|entry| entry.index == index || entry.symbol == *function) {
            return Err(format!("`{named}` is an entry twice"));
        }
        if let Some(spans) = shape.lent.as_ref().map(|counts| counts[index]).filter(|spans| *spans != 0) {
            return Err(format!("`{named}` is lent {spans} span{}: compile-x86 exports another function of a program only where it is a \
                function of words (issues/linked-program-entries-limits.md)", if spans == 1 { "" } else { "s" }));
        }
        let arity = taken[shape.functions - 1 - index] as usize;
        if arity > heather_cli::owned_image::MAX_WORDS {
            return Err(format!("`{named}` takes {arity} words, exceeding the private frame limit of {}", heather_cli::owned_image::MAX_WORDS));
        }
        let parameters = arguments(arity);
        let list = parameters.join(", ");
        // A program lent nothing is evaluated at no file, which is
        // `program_eval`; one that is lent spans, at the empty file here:
        // the function is lent none of them.
        let evaluated = if shape.lent.is_some() { format!("program_eval_over(Nil, {prefix}_program(), {index}, [{list}])") }
            else { format!("program_eval({prefix}_program(), {index}, [{list}])") };
        shape.agreement.push_str(&format!("
// The program's function {index} evaluates to `{named}`: the generator's
// theorem about every function of the program, read at this one: its
// words, of which the function's is the first.
theorem {function}_native_agrees({typed}): {evaluated} = {named}({list}) {{
    cong_fn<List<BitVec(64)>, BitVec(64)>(λ l => first_word(l),
        program_linked_files_sources({prefix}_program(), {source}::arities, link_admits({source}::admits), link_sources_at({source}::sources), {source}::sourced,
            trivial, Nil, {index}, [{list}], trivial, trivial))
}}
", typed = typed(&parameters)));
        let imported = |text: &str| text.lines().any(|line| line.strip_prefix("import ").and_then(|rest| rest.strip_suffix(';')) == Some(module.as_str()));
        if !IMPORTS.contains(&module.as_str()) && !imported(&shape.definitions) && !imported(&imports) {
            imports.push_str(&format!("import {module};\n"));
        }
        shape.entries.push(Entry { symbol: function.clone(), source: named, index, arity });
    }
    shape.definitions.insert_str(0, &imports);
    Ok(())
}

/// What the optimizer needs besides: its stage, the plans' types, the
/// search, and the standard set of rules (`function_ir_identities`), which
/// is so registered in every compilation beside the program's own.
const OPTIMIZE_IMPORTS: &[&str] = &["function_ir_stage", "function_ir_inline", "function_ir_replay", "function_ir_rule", "function_ir_rules", "function_ir_tidy",
    "function_ir_guard", "function_ir_learn", "function_ir_prune", "function_ir_optimize", "function_ir_identities", "pair"];

/// The stage a search's answer is a plan of, in the order
/// `optimize_stage()` composes them (`function_ir_optimize`): a test at the
/// function's entry, and then moves, each an inlining or a replay, as
/// often as a search found use for one (reading through copies and
/// repeats, dropping what nothing reads, deciding tests and writing
/// narrowings as moves).
#[derive(Clone, Copy, PartialEq)]
enum Stage {
    Guard,
    Inline,
    Replay,
}

/// A search that changed a function: the stage its plan is of, the plan,
/// the function made as source, and the name the reads know that function
/// by.
#[derive(Clone)]
struct Staged {
    stage: Stage,
    plan: String,
    function: String,
    name: String,
    /// The module and item whose read spells the plan and the function.
    module: String,
    item: String,
}

/// What the optimizer made of a program: the definitions `{prefix}_opt_…`
/// (each function, the plans that make it, the lists) and `{prefix}_cut_…`
/// (the same with the functions nothing reaches emptied), which the reads
/// and the certificate both take, and the statements that the stage and
/// the emptying make them of the program, which are the certificate's
/// alone.
struct Optimized {
    definitions: String,
    statements: String,
    /// Each function's placement where the optimizer kept a function the
    /// lowering was asked about with it and the function is reached (it is
    /// then the function the code is lowered from); `None` where the
    /// planner is still to be read.
    placements: Vec<Option<Vec<u64>>>,
}

/// The text of a spelling (`lib/native/function_ir/function_ir_spelled.hthr`):
/// a number is an ASCII character's code, or the mark and after it a number
/// written here in decimal. `None` for anything else.
pub(crate) fn spelled_text(spelling: &[u64]) -> Option<String> {
    const MARK: u64 = 256;
    let mut text = String::with_capacity(spelling.len() * 2);
    let mut numbers = spelling.iter();
    while let Some(&n) = numbers.next() {
        match n {
            MARK => text.push_str(&numbers.next()?.to_string()),
            10 | 32..=126 => text.push(n as u8 as char),
            _ => return None,
        }
    }
    Some(text)
}

/// The optimizer over a program that is lent spans
/// (`function_ir_optimize`, docs/native/optimizer-design.md §9): a function at a
/// time, callees first, each over its callees as the stages left them, and
/// a search at a time, each over the function the searches before it
/// made. A search is an evaluation and proves nothing: it answers a
/// plan and the function its stage makes of it, both as source, which are
/// stated here as literals, and the certificate's statement that the stage
/// makes the one from the other is the kernel's to check, a plan of a
/// function a statement; `Stage::many_made` joins those after the test
/// (the moves: an inlining or a replay each) and `optimize_made` makes
/// them the statement `Stage::run_next` takes. A search that has nothing,
/// or answers the function it was given, adds no plan and keeps the
/// function.
///
/// A function is first inlined and tidied with no test, which is where the
/// search sees what a test of its spans' lengths would decide. Where there
/// is such a test, the function is made again with the test first: the arm
/// for a span too short is the function as written, and the searches work
/// in the other arm alone (those named `…_past`). After inlining, a
/// function reads through its copies and repeats before its tests are
/// decided, since that is what makes a word the test computed and the
/// body's own computation of it one id; and once more after, since what
/// is decided writes moves of its own (a narrowing of a value already in
/// range).
///
/// Last, where bytes of a span are joined into a word, a load of the word
/// is put beside them and the join found a move of it (`find_worded`); the
/// byte loads then go with the sweep. And where a word's bytes are stored
/// one at a time at an index and the next three, the word's load is put
/// after the stores (`find_stores`) and a replay pays the four as one
/// store in its place (`find_paid`).
///
/// What the stages made is kept where it is within the search's room
/// (`Function::fits`) and the lowering takes it with the planner's
/// placement (`Function::lowers`, a read of its own: a search and the
/// planner each hold what they evaluate): the function under its test,
/// else the one with no test and its own tests decided, else the one
/// inlined and tidied alone, else the function as it is.
///
/// Then the functions `roots` (the exported ones) no longer reach are
/// emptied (`prune`): inlined everywhere, a small function is called by
/// nothing, and its code would be emitted all the same. The certificate
/// states the list of the functions reached as a literal, and that the
/// program is closed under it (`program_closed`), by evaluation.
/// How many groups of four byte stores a function has written as one store
/// each, a group a round.
const STORES_MOST: usize = 8;

/// What `--explain-optimizer` asks for: nothing, the rules used, or also
/// the rules not applied where their nodes fit (`=all`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Explain { No, Used, All }

fn optimize(elab: &Elaborator, answers: &Answers, prefix: &str, probe: &str, imports: &str, definitions: &str, m: usize, roots: &[usize], shared: bool, explain: Explain, out: &mut dyn std::io::Write) -> Result<Optimized, String> {
    let mut fork = Reading::new(elab, answers);
    let source = format!("{probe}_opt_source");
    fork.define(&source, definitions);
    let read = |fork: &mut Reading, module: &str, item: &str|
        fork.read(&format!("{module}::{prefix}_opt_{item}")).map_err(|e| format!("`{prefix}_opt_{item}`: {e}"));
    let uses = |modules: &[String]| modules.iter().map(|name| format!("import {name};\n")).collect::<String>();
    // Ask the backend that will actually emit the program. A viable
    // legacy placement can still violate a translation hypothesis, e.g.
    // a speculative guard overwriting a comparison. The shared planner
    // returns one placement for the whole program below.
    let placed = format!("{probe}_opt_placed");
    let check = if shared {
        format!("import bytes_level_shared_candidate;
fn {prefix}_opt_placed(function: Function, earlier: List<Function>) → List<Nat> {{
    match shared_candidate(function, earlier, {prefix}_counts()) {{ True => [1], False => [0] }}
}}
")
    } else {
        format!("fn {prefix}_opt_placed(function: Function, k: Nat, places: List<Place>) → List<Nat> {{
    match function.emit_lent(Start, k, places, {prefix}_counts().len(), {prefix}_counts(), index_rooms()) {{
        None => [0],
        Some(_) => Cons(1, places.map(λ (place: Place) => place.number())),
    }}
}}
")
    };
    fork.define(&placed, &format!("{imports}import {source};\n{check}"));
    let mut modules = vec![source, placed];
    // `HEATHER_OPTIMIZE_TRACE=1`: what each search found and each test of a
    // function made answered, so a stage that was declined is seen.
    let trace = std::env::var_os("HEATHER_OPTIMIZE_TRACE").is_some();
    let (mut stated, mut statements) = (String::new(), String::new());
    let mut placements = Vec::with_capacity(m);
    for k in 0..m {
        let below = |stem: &str| if k == 0 { "Nil".to_string() } else { format!("{prefix}_{stem}_{}()", k - 1) };
        let earlier = below("opt_first");
        let original = format!("{prefix}_fn{k}()");
        // A yes or no of the function an expression names, read.
        let asks = |fork: &mut Reading, modules: &[String], item: &str, question: &str| -> Result<bool, String> {
            let module = format!("{probe}_opt_{item}");
            let text = format!("{imports}{}
fn {prefix}_opt_{item}() → List<Nat> {{ match {question} {{ True => [1], False => [0] }} }}
", uses(modules));
            fork.define(&module, &text);
            let yes = read(fork, &module, item)? == [1];
            if trace { eprintln!("optimize: function {k} `{question}`: {}", if yes { "yes" } else { "no" }); }
            Ok(yes)
        };
        // The stages `searches` name, in turn from the function `from`: each
        // search is asked of the function the one before it made, and what
        // it makes, where that is another function, is defined under a name
        // of its own, `{prefix}_opt_fn{k}_{tag}{stage}`.
        let run = |fork: &mut Reading, modules: &mut Vec<String>, tag: &str, from: &str, before: Option<String>, searches: &[(Stage, String)]|
            -> Result<Vec<Staged>, String> {
            let mut made: Vec<Staged> = Vec::new();
            // Whether a search that answers the function it was asked of
            // is passed over: from the first function made on, and from
            // the start where the caller's chain has made one.
            let mut compare = before.is_some();
            for (at, (stage, search)) in searches.iter().enumerate() {
                let current = made.last().map_or(from.to_string(), |last| format!("{}()", last.name));
                let item = format!("found_{k}_{tag}{at}");
                let find = format!("{probe}_opt_{item}");
                let name = format!("{prefix}_opt_fn{k}_{tag}{at}");
                // The search's answer is a definition, and the function it
                // made one over it: the next search is asked of that
                // value, which the reads' machine has once this read ran
                // (`answers::Reading`), and nothing is spelled or
                // elaborated again until the stages kept are stated.
                let text = format!("{imports}{}
fn {name}_found() → Option<function_ir_optimize::Found> {{ {current}.{search} }}
fn {name}() → Function {{ found_made({name}_found(), {current}) }}
fn {prefix}_opt_{item}() → List<Nat> {{ found_kind({name}_found(), {}) }}
fn {prefix}_opt_{item}_spelled() → List<Nat> {{ found_spelled({name}_found()) }}
", uses(modules), if compare { format!("Some({current})") } else { "None".to_string() });
                fork.define(&find, &text);
                let kind = read(fork, &find, &item)?;
                if trace { eprintln!("optimize: function {k} `{search}` ({tag}{at}): {}", match kind.as_slice() { [0] => "nothing", [1] => "the same function", _ => "a plan" }); }
                match kind.as_slice() {
                    [0] | [1] => continue,
                    [2] => {}
                    _ => return Err(format!("function {k}'s `{search}` did not read back")),
                }
                modules.push(find.clone());
                compare = true;
                made.push(Staged { stage: *stage, plan: String::new(), function: String::new(), name, module: find, item: format!("{item}_spelled") });
            }
            Ok(made)
        };
        let named = |made: &[Staged]| made.last().map_or(original.clone(), |last| format!("{}()", last.name));
        let fits = |fork: &mut Reading, modules: &[String], made: &[Staged], item: &str|
            asks(fork, modules, &format!("fits_{item}{k}"), &format!("{}.fits(Wanted::usual())", named(made)));
        let lowers = |fork: &mut Reading, modules: &[String], made: &[Staged], item: &str| -> Result<Option<Vec<u64>>, String> {
            let item = format!("taken_{item}{k}");
            let module = format!("{probe}_opt_{item}");
            let function = named(made);
            let context = if shared { earlier.clone() } else { format!("{k}, {function}.plan()") };
            let text = format!("{imports}{}
fn {prefix}_opt_{item}() → List<Nat> {{ {prefix}_opt_placed({function}, {context}) }}
", uses(modules));
            fork.define(&module, &text);
            let answer = read(fork, &module, &item)?;
            if trace {
                eprintln!("optimize: function {k} lowering `{item}`: {}", if answer.first() == Some(&1) { "placed" } else { "refused" });
                if answer.first() != Some(&1) && let Some(last) = made.last() {
                    let spelling = fork.read(&format!("{}::{prefix}_opt_{}", last.module, last.item))?;
                    eprintln!("optimize: refused: {}", spelled_text(&spelling).unwrap_or_default());
                }
            }
            match answer.split_first() {
                Some((0, [])) => Ok(None),
                Some((1, places)) => Ok(Some(places.to_vec())),
                _ => Err(format!("`{prefix}_opt_{item}` did not read back")),
            }
        };
        // The placement of the function kept, where the lowering was asked.
        let mut placement = None;
        let wanted = format!("{earlier}, Wanted::usual()");
        let replay = |search: &str| (Stage::Replay, search.to_string());
        // The walks search (`spellings := 8`, `Seen::searched`): at a node
        // they follow the rules through up to eight other spellings of its
        // word and of each word it reads, and write the cheapest. The
        // library's own plan tests walk without it, so what their proofs
        // cost does not move.
        // With no test: inlined and tidied, within the search's room or
        // not at all.
        let mut tidied = run(&mut fork, &mut modules, "t", &original, None,
            &[(Stage::Inline, format!("find_inlined({wanted})")), replay("find_copied()"), replay("find_swept()")])?;
        if !tidied.is_empty() && !fits(&mut fork, &modules, &tidied, "")? { tidied.clear(); }
        // Under the test that function asks for, where it asks for one: the
        // test is put on the function as written.
        let mut made: Vec<Staged> = Vec::new();
        let mut tested = run(&mut fork, &mut modules, "g", &named(&tidied), None, &[(Stage::Guard, format!("find_guarded({original}, Wanted::usual())"))])?;
        if !tested.is_empty() {
            let last = tested[0].function.clone();
            tested.extend(run(&mut fork, &mut modules, "p", &named(&tested), Some(last),
                &[(Stage::Inline, format!("find_inlined_past({wanted})")), replay("find_copied_past()"), replay("find_swept_past()"),
                    replay("find_learned_past(spellings := 8)"), replay("find_copied_past()"), replay("find_swept_past()")])?);
            if fits(&mut fork, &modules, &tested, "tested_")? && let Some(places) = lowers(&mut fork, &modules, &tested, "tested_")? {
                made = tested;
                placement = Some(places);
            }
        }
        // With no test: what the function's own tests and ranges decide,
        // of the function tidied; or that function.
        if made.is_empty() {
            let mut learned = tidied.clone();
            learned.extend(run(&mut fork, &mut modules, "l", &named(&tidied), tidied.last().map(|last| last.function.clone()),
                &[replay("find_learned(spellings := 8)")])?);
            if learned.len() > tidied.len() {
                let last = learned.last().map(|last| last.function.clone());
                learned.extend(run(&mut fork, &mut modules, "m", &named(&learned), last, &[replay("find_copied()"), replay("find_swept()")])?);
                if let Some(places) = lowers(&mut fork, &modules, &learned, "learned_")? {
                    made = learned;
                    placement = Some(places);
                }
            }
            if made.is_empty() && !tidied.is_empty() && let Some(places) = lowers(&mut fork, &modules, &tidied, "")? {
                made = tidied;
                placement = Some(places);
            }
        }
        // Bytes joined into a word, read as one load: the load is put
        // after the last of the byte loads, the walk finds the join a
        // move of its word, the byte loads are swept, and a last walk
        // drops the tests no access reads any more. Kept where the
        // lowering takes it, which asks that the load's span is tested.
        {
            let past = if made.iter().any(|staged| staged.stage == Stage::Guard) { "_past" } else { "" };
            let last = made.last().map(|last| last.function.clone());
            let put = run(&mut fork, &mut modules, "w", &named(&made), last, &[(Stage::Inline, format!("find_worded{past}({earlier})"))])?;
            if !put.is_empty() {
                let mut worded = made.clone();
                worded.extend(put);
                let last = worded.last().map(|last| last.function.clone());
                worded.extend(run(&mut fork, &mut modules, "x", &named(&worded), last,
                    &[replay(&format!("find_learned{past}(spellings := 8)")), replay(&format!("find_copied{past}()")), replay(&format!("find_swept{past}()")),
                        replay(&format!("find_learned{past}(spellings := 8)")), replay(&format!("find_swept{past}()"))])?);
                if let Some(places) = lowers(&mut fork, &modules, &worded, "worded_")? {
                    made = worded;
                    placement = Some(places);
                }
            }
        }
        // A word stored a byte at a time, written as one store: the word's
        // half, swap and a load of four bytes at the first index are put
        // after the fourth store, and the replay holds the four stores back
        // and pays them as one store in the load's place; a group at a time,
        // as long as one is found (`stores_most`). Then the walks drop the
        // shifts, narrowings and tests no access reads any more. Kept where
        // the lowering takes it.
        {
            let past = if made.iter().any(|staged| staged.stage == Stage::Guard) { "_past" } else { "" };
            let mut stored = made.clone();
            for round in 0..STORES_MOST {
                let last = stored.last().map(|last| last.function.clone());
                let put = run(&mut fork, &mut modules, &format!("s{round}_"), &named(&stored), last, &[(Stage::Inline, format!("find_stores{past}({earlier})"))])?;
                if put.is_empty() { break; }
                let mut tried = stored.clone();
                tried.extend(put);
                let last = tried.last().map(|last| last.function.clone());
                let paid = run(&mut fork, &mut modules, &format!("y{round}_"), &named(&tried), last, &[replay(&format!("find_paid{past}()"))])?;
                if paid.is_empty() { break; }
                tried.extend(paid);
                stored = tried;
            }
            if stored.len() > made.len() {
                let last = stored.last().map(|last| last.function.clone());
                stored.extend(run(&mut fork, &mut modules, "z", &named(&stored), last,
                    &[replay(&format!("find_swept{past}()")), replay(&format!("find_learned{past}(spellings := 8)")), replay(&format!("find_copied{past}()")),
                        replay(&format!("find_swept{past}()"))])?);
                if let Some(places) = lowers(&mut fork, &modules, &stored, "stored_")? {
                    made = stored;
                    placement = Some(places);
                }
            }
        }
        // A rule whose other side reads a node the code does not have
        // (`(x + a) + b = x + (a + b)`): the nodes a searching walk asks
        // for are put, each after the words the rule's node reads, the
        // walk writes the rule's node where the node put folds (a sum of
        // two constants is a constant), and the sweep takes back what
        // nothing reads then. Kept where the lowering takes it.
        {
            let past = if made.iter().any(|staged| staged.stage == Stage::Guard) { "_past" } else { "" };
            let last = made.last().map(|last| last.function.clone());
            let put = run(&mut fork, &mut modules, "h", &named(&made), last, &[(Stage::Inline, format!("find_helped{past}({earlier})"))])?;
            if !put.is_empty() {
                let mut helped = made.clone();
                helped.extend(put);
                let last = helped.last().map(|last| last.function.clone());
                helped.extend(run(&mut fork, &mut modules, "i", &named(&helped), last,
                    &[replay(&format!("find_learned{past}(spellings := 8, asking := 8)")), replay(&format!("find_copied{past}()")), replay(&format!("find_swept{past}()"))])?);
                if let Some(places) = lowers(&mut fork, &modules, &helped, "helped_")? {
                    made = helped;
                    placement = Some(places);
                }
            }
        }
        placements.push(placement);
        // The stages kept, spelled: each plan and the function it makes
        // are stated as literals from here on.
        for staged in made.iter_mut() {
            let unread = || format!("`{}` did not read back", staged.name);
            let found = spelled_text(&read(&mut fork, &staged.module, &staged.item)?).ok_or_else(unread)?;
            match found.split_once('\n') {
                Some((plan, function)) if function.starts_with("Function(") && !function.contains('\n') => {
                    staged.plan = plan.to_string();
                    staged.function = function.to_string();
                }
                _ => return Err(unread()),
            }
        }
        // What the replays kept did, in the rules' words
        // (`function_ir_explain`): a read of each plan, a line for each
        // rule it used; a fact two replays derive is said once.
        if explain != Explain::No {
            let mut lines: Vec<String> = Vec::new();
            for (at, staged) in made.iter().enumerate().filter(|(_, staged)| staged.stage == Stage::Replay) {
                let item = format!("said_{k}_{at}");
                let module = format!("{probe}_opt_{item}");
                let text = format!("{imports}import function_ir_explain;\n{}
fn {prefix}_opt_{item}() → List<Nat> {{ plan_explained({}) }}
", uses(&modules), staged.plan);
                fork.define(&module, &text);
                let said = spelled_text(&read(&mut fork, &module, &item)?).ok_or_else(|| format!("function {k}'s explanation did not read back"))?;
                for line in said.lines() {
                    if !lines.iter().any(|known| known == line) { lines.push(line.to_string()); }
                }
            }
            let _ = writeln!(out, "function {k}: {}", match lines.len() { 0 => "no rule used".to_string(), 1 => "1 rule used".to_string(), n => format!("{n} rules used") });
            for line in &lines { let _ = writeln!(out, "{line}"); }
            // And what was not: the rules whose nodes fit a node of the
            // function kept and that a range or their condition kept from
            // it (`Function::not_applied`), a read of its own.
            if explain == Explain::All {
                let item = format!("missed_{k}");
                let module = format!("{probe}_opt_{item}");
                let text = format!("{imports}import function_ir_explain;\n{}
fn {prefix}_opt_{item}() → List<Nat> {{ {}.not_applied() }}
", uses(&modules), named(&made));
                fork.define(&module, &text);
                let missed = spelled_text(&read(&mut fork, &module, &item)?).ok_or_else(|| format!("function {k}'s rules not applied did not read back"))?;
                for line in missed.lines() { let _ = writeln!(out, "{line}"); }
            }
        }
        // The function after the test and after each move, by name.
        let tested_name = made.iter().find(|staged| staged.stage == Stage::Guard).map_or(original.clone(), |staged| format!("{}()", staged.name));
        let moves: Vec<&Staged> = made.iter().filter(|staged| staged.stage != Stage::Guard).collect();
        let last_made = moves.last().map_or(tested_name.clone(), |staged| format!("{}()", staged.name));
        let lists = format!("fn {prefix}_opt_first_{k}() → List<Function> {{ Cons({prefix}_opt_fn{k}(), {earlier}) }}\n");
        let next = format!("{probe}_opt_{k}");
        let text = format!("{imports}{}
fn {prefix}_opt_fn{k}() → Function {{ {last_made} }}
{lists}", uses(&modules));
        fork.define(&next, &text);
        modules.push(next);
        let plans_before = below("opt_plans");
        if made.is_empty() {
            stated.push_str(&format!("
// Function {k} as the optimizer left it: as it is, with no plan.
fn {prefix}_opt_plan_{k}() → Passes() {{ no_passes() }}
fn {prefix}_opt_fn{k}() → Function {{ {original} }}
{lists}fn {prefix}_opt_plans_{k}() → List<Passes()> {{ Cons({prefix}_opt_plan_{k}(), {plans_before}) }}
"));
            statements.push_str(&format!("
theorem {prefix}_opt_made_{k}(): optimize_stage().rewrite({earlier}, {original}, {prefix}_opt_plan_{k}()) = Some({prefix}_opt_fn{k}()) {{
    refl
}}
"));
        } else {
            stated.push_str(&format!("\n// Function {k} after each plan that changed it, the plans, and the function as the optimizer left it.\n"));
            let found = made.iter().find(|staged| staged.stage == Stage::Guard);
            stated.push_str(&format!("fn {prefix}_opt_plan_{k}_g() → Option<Guard> {{{}}}\n",
                found.map_or(" None ".to_string(), |staged| format!("\n    Some({})\n", staged.plan))));
            if let Some(staged) = found {
                stated.push_str(&format!("fn {}() → Function {{\n    {}\n}}\n", staged.name, staged.function));
            }
            statements.push_str(&format!("
theorem {prefix}_opt_made_{k}_g(): guard_stage().maybe().rewrite({earlier}, {original}, {prefix}_opt_plan_{k}_g()) = Some({tested_name}) {{
    refl
}}
"));
            // The moves, each its own statement, joined from the last:
            // `{prefix}_opt_moves_{k}_{i}` is the moves from the `i`th on,
            // and `{prefix}_opt_joined_{k}_{i}` that they make the last
            // function of the one the `i`th was given.
            let count = moves.len();
            let given = |i: usize| if i == 0 { tested_name.clone() } else { format!("{}()", moves[i - 1].name) };
            let rest = |i: usize| if i == count { "Nil".to_string() } else { format!("{prefix}_opt_moves_{k}_{i}()") };
            for (i, staged) in moves.iter().enumerate() {
                let side = if staged.stage == Stage::Inline { "Inl" } else { "Inr" };
                stated.push_str(&format!("fn {prefix}_opt_plan_{k}_m{i}() → Or<Inlines, Plan> {{\n    {side}({})\n}}\nfn {}() → Function {{\n    {}\n}}\n",
                    staged.plan, staged.name, staged.function));
                statements.push_str(&format!("
theorem {prefix}_opt_made_{k}_m{i}(): move_stage().rewrite({earlier}, {}, {prefix}_opt_plan_{k}_m{i}()) = Some({}) {{
    refl
}}
", given(i), given(i + 1)));
            }
            for i in (0..count).rev() {
                stated.push_str(&format!("fn {prefix}_opt_moves_{k}_{i}() → List<Or<Inlines, Plan>> {{ Cons({prefix}_opt_plan_{k}_m{i}(), {}) }}\n", rest(i + 1)));
                let later = if i + 1 == count { format!("move_stage().many_none({earlier}, {last_made})") } else { format!("{prefix}_opt_joined_{k}_{}()", i + 1) };
                statements.push_str(&format!("
theorem {prefix}_opt_joined_{k}_{i}(): move_stage().many().rewrite({earlier}, {}, {prefix}_opt_moves_{k}_{i}()) = Some({last_made}) {{
    move_stage().many_made({earlier}, {}, {}, {last_made}, {prefix}_opt_plan_{k}_m{i}(), {}, {prefix}_opt_made_{k}_m{i}(), {later})
}}
", given(i), given(i), given(i + 1), rest(i + 1)));
            }
            let joined = if count == 0 { format!("move_stage().many_none({earlier}, {last_made})") } else { format!("{prefix}_opt_joined_{k}_0()") };
            stated.push_str(&format!("fn {prefix}_opt_plan_{k}() → Passes() {{ passes({prefix}_opt_plan_{k}_g(), {}) }}
fn {prefix}_opt_fn{k}() → Function {{ {last_made} }}
{lists}fn {prefix}_opt_plans_{k}() → List<Passes()> {{ Cons({prefix}_opt_plan_{k}(), {plans_before}) }}
", rest(0)));
            statements.push_str(&format!("
theorem {prefix}_opt_made_{k}(): optimize_stage().rewrite({earlier}, {original}, {prefix}_opt_plan_{k}()) = Some({prefix}_opt_fn{k}()) {{
    optimize_made({earlier}, {original}, {tested_name}, {last_made}, {prefix}_opt_plan_{k}_g(), {}, registered(RuleEntry),
        {prefix}_opt_made_{k}_g(), {joined})
}}
", rest(0)));
        }
        statements.push_str(&format!("
theorem {prefix}_opt_ran_{k}(): optimize_stage().run({prefix}_first_{k}(), {prefix}_opt_plans_{k}()) = Some({prefix}_opt_first_{k}()) {{
    optimize_stage().run_next({prefix}_fn{k}(), {}, {prefix}_opt_plan_{k}(), {}, {prefix}_opt_fn{k}(), {earlier},
        {}, {prefix}_opt_made_{k}())
}}
", below("first"), plans_before, if k == 0 { "refl".to_string() } else { format!("{prefix}_opt_ran_{}()", k - 1) }));
    }
    let last = m - 1;
    let reach = format!("{probe}_opt_reach");
    let text = format!("{imports}{}
fn {prefix}_opt_reached() → List<Nat> {{ program_reached({prefix}_opt_first_{last}(), [{}]) }}
", uses(&modules), roots.iter().map(|root| root.to_string()).collect::<Vec<_>>().join(", "));
    fork.define(&reach, &text);
    // The walk lists a function once for each call it finds; the certificate
    // states each once, in order.
    let mut reached = read(&mut fork, &reach, "reached")?;
    reached.sort_unstable();
    reached.dedup();
    stated.push_str(&format!("
// `{prefix}_program()` as the optimizer's stage left it, and the functions
// the exported ones reach in it.
fn {prefix}_opt_program() → List<Function> {{ {prefix}_opt_first_{last}() }}
fn {prefix}_opt_live() → List<Nat> {{ [{}] }}

// The program the code is lowered from: a function nothing reaches is
// emptied, and keeps its number.
", reached.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", ")));
    for k in 0..m {
        let earlier = if k == 0 { "Nil".to_string() } else { format!("{prefix}_cut_first_{}()", k - 1) };
        let emptied = if reached.contains(&(k as u64)) { "" } else { ".emptied()" };
        stated.push_str(&format!("fn {prefix}_cut_fn{k}() → Function {{ {prefix}_opt_fn{k}(){emptied} }}
fn {prefix}_cut_first_{k}() → List<Function> {{ Cons({prefix}_cut_fn{k}(), {earlier}) }}
"));
    }
    stated.push_str(&format!("fn {prefix}_cut_program() → List<Function> {{ {prefix}_cut_first_{last}() }}\n"));
    statements.push_str(&format!("
// The program made does at each function whatever the program does: the
// stage's theorem, at the plans above.
theorem {prefix}_opt_keeps(f: Nat): ProgramRewrites({prefix}_program(), {prefix}_opt_program(), f) {{
    optimize_stage().run_rewrites({prefix}_program(), {prefix}_opt_plans_{last}(), {prefix}_opt_program(), {prefix}_opt_ran_{last}(), f)
}}
"));
    for k in 0..m {
        let earlier_opt = if k == 0 { "Nil".to_string() } else { format!("{prefix}_opt_first_{}()", k - 1) };
        let earlier_cut = if k == 0 { "Nil".to_string() } else { format!("{prefix}_cut_first_{}()", k - 1) };
        let prev_made = if k == 0 { "refl".to_string() } else { format!("{prefix}_cut_made_{}()", k - 1) };
        let prev_closed = if k == 0 { "refl".to_string() } else { format!("{prefix}_cut_closed_{}()", k - 1) };
        statements.push_str(&format!("
theorem {prefix}_cut_made_{k}(): prune({prefix}_opt_first_{k}(), λ (n: Nat) => n.among({prefix}_opt_live())) = {prefix}_cut_first_{k}() {{
    prune_cons({prefix}_opt_fn{k}(), {prefix}_cut_fn{k}(), {earlier_opt}, {earlier_cut}, λ (n: Nat) => n.among({prefix}_opt_live()), refl, {prev_made})
}}
theorem {prefix}_cut_closed_{k}(): program_closed({prefix}_opt_first_{k}(), λ (n: Nat) => n.among({prefix}_opt_live())) = True {{
    program_closed_cons({prefix}_opt_fn{k}(), {earlier_opt}, λ (n: Nat) => n.among({prefix}_opt_live()), refl, {prev_closed})
}}
"));
    }
    statements.push_str(&format!("
theorem {prefix}_cut_made(): prune({prefix}_opt_program(), λ (n: Nat) => n.among({prefix}_opt_live())) = {prefix}_cut_program() {{ {prefix}_cut_made_{last}() }}

// Every function reached calls only functions reached.
theorem {prefix}_cut_closed(): program_closed({prefix}_opt_program(), λ (n: Nat) => n.among({prefix}_opt_live())) = True {{ {prefix}_cut_closed_{last}() }}

// So the program the code is lowered from does at a function reached
// whatever the program does.
theorem {prefix}_cut_keeps(f: Nat, alive: f.among({prefix}_opt_live()) = True): ProgramRewrites({prefix}_program(), {prefix}_cut_program(), f) {{
    ProgramRewrites::then({prefix}_program(), {prefix}_opt_program(), {prefix}_cut_program(), f, {prefix}_opt_keeps(f),
        j({prefix}_cut_made(), λ made _ => ProgramRewrites({prefix}_opt_program(), made, f),
            prune_rewrites(λ (n: Nat) => n.among({prefix}_opt_live()), {prefix}_opt_program(), {prefix}_cut_closed(), f, alive)))
}}
"));
    for (k, placement) in placements.iter_mut().enumerate() {
        if !reached.contains(&(k as u64)) { *placement = None; }
    }
    Ok(Optimized { definitions: stated, statements, placements })
}

/// A program's functions planned: the placement, where each function's
/// starts in it, and what each asks to save and how many call slots, which
/// size its frame.
/// Decode a proposal from bytes_level_shared_plan. The kernel replays the
/// emitted instructions at the stated placement in either driver.
pub(crate) fn places_literal(codes: &[u64]) -> Result<Vec<String>, String> {
    let gpr = |n: u64| GPRS.get(n as usize).copied().ok_or_else(|| format!("the plan names register {n}"));
    let mut places = Vec::new();
    let mut at = codes;
    while let Some((&tag, rest)) = at.split_first() {
        let (place, rest) = match (tag, rest) {
            (0, [r, rest @ ..]) => (format!("Into({})", gpr(*r)?), rest),
            (1, rest) => ("Folded".to_string(), rest),
            (2, [n, rest @ ..]) => (format!("Saving({n})"), rest),
            (3, [n, rest @ ..]) => (format!("CallSlots({n})"), rest),
            (4, [m, rest @ ..]) => (format!("Spilling({m})"), rest),
            (5, [n, rest @ ..]) => (format!("Short({n})"), rest),
            (6, [k, r, load, rest @ ..]) => (format!("Slot({k}, {}, {})", gpr(*r)?, if *load == 1 { "True" } else { "False" }), rest),
            _ => return Err(format!("the plan's codes do not read as places at {at:?}")),
        };
        places.push(place);
        at = rest;
    }
    Ok(places)
}

struct Placed {
    placement: Vec<String>,
    starts_at: Vec<usize>,
    saves: Vec<u64>,
    slots: Vec<u64>,
}

fn planner<'a>(elab: &Elaborator, answers: &'a Answers, prefix: &str, probe: &str, stem: &str, definitions: &str, m: usize) -> Reading<'a> {
    // Evaluated on a fork, which only defines: the certificate's statements
    // are the session's to check. A function at a time, each read from the
    // literals the reads before it gave: every read is an evaluation of its
    // own, so one that planned or emitted the whole program would hold all
    // of it at once, and each of them again
    // (issues/compile-x86-certificate-memory.md). The planner runs once per
    // function; a function is emitted onto the code before it as a literal.
    let mut plans = String::new();
    for k in 0..m {
        plans.push_str(&format!("fn {prefix}_plan_{k}() → List<Nat> {{ {stem}_fn{k}().plan().map(λ (place: Place) => place.number()) }}\n"));
    }
    // The last `d` items' numbers, as `Prog::numbers` writes them.
    plans.push_str(&format!("fn {prefix}_top(p: Prog, d: Nat, after: List<Nat>) → List<Nat> {{
    match d {{ Zero => after, Succ(j) => match p {{ Start => after, At(before, name, item) => {prefix}_top(before, j, Cons(name, item.numbers() ++ after)) }} }}
}}
// And their lengths.
fn {prefix}_top_lens(p: Prog, d: Nat, after: List<Nat>) → List<Nat> {{
    match d {{ Zero => after, Succ(j) => match p {{ Start => after, At(before, _, item) => {prefix}_top_lens(before, j, Cons(asm_len(item), after)) }} }}
}}
"));
    let mut fork = Reading::new(elab, answers);
    let first = format!("{definitions}{plans}");
    fork.define(probe, &first);
    fork
}

fn legacy_place(fork: &mut Reading, probe: &str, prefix: &str, placed: &[Option<Vec<u64>>], m: usize) -> Result<Placed, String> {
    let read = |fork: &mut Reading, module: &str, item: &str|
        fork.read(&format!("{module}::{prefix}_{item}")).map_err(|e| format!("`{prefix}_{item}`: {e}"));
    let mut placement = Vec::new();
    // Where each function's placement starts in it.
    let mut starts_at = Vec::with_capacity(m);
    // What each function's placement asks it to save (`placement_saves`)
    // and how many call slots it asks for (`placement_slots`, eight with no
    // head), which its frame is sized by.
    let (mut saves, mut slots) = (Vec::new(), Vec::new());
    for k in 0..m {
        // The optimizer's question already planned a function it kept.
        let planned = match &placed[k] { Some(places) => places.clone(), None => read(fork, probe, &format!("plan_{k}"))? };
        starts_at.push(placement.len());
        // `[Saving(s)]? [CallSlots(n)]?` heads the placement.
        let saving = planned.first().filter(|&&n| (17..24).contains(&n)).map(|&n| n - 17);
        saves.push(saving.unwrap_or(0));
        slots.push(planned.get(usize::from(saving.is_some())).filter(|&&n| (24..33).contains(&n)).map_or(8, |&n| n - 24));
        for n in planned {
            placement.push(match n {
                16 => "Folded".to_string(),
                // A label whose jumps are short, what a call saves (a
                // mask), a function's count of call slots and its count of
                // saves (`Place::number`).
                n if n >= 289 => high_place(n - 289),
                n if n >= 33 => format!("Spilling({})", n - 33),
                n if n >= 24 => format!("CallSlots({})", n - 24),
                n if n >= 17 => format!("Saving({})", n - 17),
                n => GPRS.get(n as usize).map(|gpr| format!("Into({gpr})")).ok_or_else(|| "a malformed placement".to_string())?,
            });
        }
    }
    Ok(Placed { placement, starts_at, saves, slots })
}

/// A place numbered 289 and above (`Place::number`): a short label at even
/// offsets, a bytes-level frame move at odd ones.
pub(crate) fn high_place(m: u64) -> String {
    if m % 2 == 0 {
        return format!("Short({})", m / 2);
    }
    let code = m / 2;
    let load = if code % 2 == 1 { "True" } else { "False" };
    let register = GPRS.get(((code / 2) % 16) as usize).copied().unwrap_or("Rax");
    format!("Slot({}, {register}, {load})", code / 32)
}

/// How many levels past the first the recursions of `program` (stated at
/// one level, [`Shape::leveled`]) run at within `budget` bytes of stack
/// below its root's return address: the most at which the root's row of the
/// room table is no more (a function that calls itself asking for a
/// frame and a call's words a level). The table is read at one
/// level and at two, as the placement sizes each frame, which gives a level's
/// bytes; the answer is then read back, since a root over two recursions
/// asks for the larger row and not their sum.
pub(super) fn levels_within(elab: &Elaborator, answers: &Answers, prefix: &str, module: &str, program: &Shape, budget: u64) -> Result<u64, String> {
    let mut imports = String::new();
    for name in IMPORTS { imports.push_str(&format!("import {name};\n")); }
    let definitions = format!("{imports}{}", program.definitions);
    let m = program.functions;
    let probe = format!("{module}_levels");
    let mut fork = planner(elab, answers, prefix, &probe, prefix, &definitions, m);
    let numbers = |values: &[u64]| values.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", ");
    let sized = if levels::selected(&mut fork, &probe, prefix)? {
        let frames = levels::plan(&mut fork, &probe, prefix, m)?.frames;
        imports.push_str("import bytes_level_levels_plan;\n");
        format!("level_rooms(fs, [{}])", numbers(&frames))
    } else {
        let Placed { saves, slots, .. } = legacy_place(&mut fork, &probe, prefix, &vec![None; m], m)?;
        format!("program_rooms_by(fs, λ (f: Nat) => rooms_at([{}], f), λ (f: Nat) => rooms_at([{}], f))",
            numbers(&slots), numbers(&saves))
    };
    let mut reads = 0;
    let mut row_at = |fork: &mut Reading, more: u64| -> Result<u64, String> {
        reads += 1;
        let reading = format!("{probe}_rooms_{reads}");
        fork.define(&reading, &format!("{imports}import function_ir_levels;\nimport {probe};
fn {prefix}_rooms_at() → List<Nat> {{ let fs = program_deepened({prefix}_program(), {more}); {sized} }}
"));
        let rows = fork.read(&format!("{reading}::{prefix}_rooms_at")).map_err(|e| format!("`{prefix}_rooms_at`: {e}"))?;
        rows.get(program.root).copied().ok_or_else(|| "the program's room table did not read back".to_string())
    };
    let one = row_at(&mut fork, 0)?;
    if one > budget {
        return Err(format!("the function asks for {one} bytes of stack with each function that calls itself at one level, and may ask for {budget}: \
            raise `--stack`"));
    }
    let two = row_at(&mut fork, 1)?;
    // No level of a recursion is below the root.
    if two <= one { return Ok(0); }
    let step = two - one;
    let mut more = (budget - one) / step;
    // At most a few reads: each guess is the last less what it was over by.
    for _ in 0..8 {
        let row = row_at(&mut fork, more)?;
        if row <= budget { return Ok(more); }
        more = more.saturating_sub((row - budget).div_ceil(step).max(1));
    }
    Err(format!("no number of levels was found to fit {budget} bytes of stack"))
}

pub(super) fn compile(elab: &Elaborator, answers: &Answers, prefix: &str, module: &str, program: &Shape, explain: Explain, out: &mut dyn std::io::Write) -> Result<Compiled, String> {
    let f = program.root;
    let mut imports = String::new();
    for name in IMPORTS { imports.push_str(&format!("import {name};\n")); }
    if program.optimize { for name in OPTIMIZE_IMPORTS { imports.push_str(&format!("import {name};\n")); } }
    if program.rest.is_some() { imports.push_str("import function_ir_sysv_results;\n"); }
    let definitions = format!("{imports}{}", program.definitions);
    let m = program.functions;
    let probe = format!("{module}_probe");
    // The optimizer first: what is planned, emitted and lowered from here on
    // is the program it made, `{prefix}_cut_…`, and the program published
    // is what the theorems are about.
    let stem = lowered_stem(prefix, program.optimize);
    let lent = program.lent.is_some();
    let sret = program.sret.as_ref().map(|(more, _)| *more);
    // Ask the proposed backend before publishing an optimization trace.
    // A span outside the completion checker's language keeps the legacy
    // optimizer and placement. An accepted proposal must check in full.
    let mut spans = lent && sret.is_none() && (program.entries.is_empty() || program.marks.is_none());
    let (definitions, rewriting, placed, mut fork) = loop {
        let mut trace = Vec::new();
        let (body, rewriting, placed) = if program.optimize {
            let roots: Vec<usize> = std::iter::once(f).chain(program.entries.iter().map(|entry| entry.index)).collect();
            let made = optimize(elab, answers, prefix, &probe, &imports, &definitions, m, &roots, spans, explain, &mut trace)?;
            (format!("{definitions}{}", made.definitions), made.statements, made.placements)
        } else { (definitions.clone(), String::new(), vec![None; m]) };
        let mut fork = planner(elab, answers, prefix, &probe, &stem, &body, m);
        if spans && !spans::select(&mut fork, &probe, prefix, &stem, program)? {
            spans = false;
            continue;
        }
        out.write_all(&trace).map_err(|e| e.to_string())?;
        break (body, rewriting, placed, fork);
    };
    let backend = if spans { shared::Backend::Spans } else { shared::select(&mut fork, &probe, prefix, program)? };
    let shared = backend != shared::Backend::Legacy;
    let counted = backend == shared::Backend::Counted;
    if !shared {
        let incoming = program.arity + usize::from(program.sret.is_some());
        let widest = program.entries.iter().map(|entry| entry.arity).fold(incoming, usize::max);
        if widest > 8 {
            return Err(format!("the selected FunctionIR lowering takes at most eight words, got {widest}"));
        }
    }
    let staged = spans;
    let mut rooms_extra = String::new();
    let definitions = if shared {
        let mut extra = String::new();
        if spans || counted || matches!(backend, shared::Backend::Indirect { counted: true }) { extra.push_str(spans::GUARD_IMPORTS); }
        if spans { extra.push_str(spans::IMPORTS); }
        if matches!(backend, shared::Backend::Indirect { .. }) { extra.push_str("import bytes_level_indirect;\n"); }
        if backend == shared::Backend::Levels { extra.push_str(levels::IMPORTS); }
        imports.push_str(shared::IMPORTS);
        imports.push_str(&extra);
        rooms_extra = if matches!(backend, shared::Backend::Indirect { .. }) {
            indirect::translated(prefix, f - 1, program.arity, sret.unwrap() + 1)
        } else if backend == shared::Backend::Levels {
            format!("\nfn {prefix}_translated() → Program {{ level_program({prefix}_program()) }}\n")
        } else { shared::translated(prefix, &stem) };
        let translated = if staged {
            let rows = translation::rows(&mut fork, &probe, prefix, &stem, program, &imports, &rooms_extra)?;
            format!("{}{definitions}{rows}", translation::IMPORTS)
        } else { format!("{definitions}{rooms_extra}") };
        format!("{}{extra}{translated}", shared::IMPORTS)
    } else { definitions };
    let emit = |prog: &str, k: usize, places: &str, names: u64| if shared {
        shared::emit(prefix, m, prog, k, places, names)
    } else if sret.is_some() && k == f {
        format!("{stem}_fn{k}().emit_any({prog}, {k}, {places}, {names}, {prefix}_counts(), {prefix}_rooms())")
    } else if lent {
        format!("{stem}_fn{k}().emit_lent({prog}, {k}, {places}, {names}, {prefix}_counts(), {prefix}_rooms())")
    } else {
        format!("{stem}_fn{k}().emit({prog}, {k}, {places}, {names}, {prefix}_rooms())")
    };
    let read = |fork: &mut Reading, module: &str, item: &str|
        fork.read(&format!("{module}::{prefix}_{item}")).map_err(|e| format!("`{prefix}_{item}`: {e}"));
    let rest = |placement: &[String], left: usize| format!("[{}]", placement[placement.len() - left..].join(", "));
    let numbers = |values: &[u64]| values.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", ");
    let mut frames = String::new();
    let (mut placement, mut starts_at, table_rooms) = if backend == shared::Backend::Levels {
        let plan = levels::plan(&mut fork, &probe, prefix, m)?;
        frames = format!("fn {prefix}_frames() → Nat → Nat {{ λ (f: Nat) => rooms_at([{}], f) }}\n", numbers(&plan.frames));
        (plan.placement, plan.starts, plan.rooms)
    } else if shared {
        shared::plan(&mut fork, &probe, prefix, &stem, &imports, &rooms_extra, m)?
    } else {
        let Placed { placement, starts_at, saves, slots } = legacy_place(&mut fork, &probe, prefix, &placed, m)?;
        let reading_rooms = format!("{probe}_rooms");
        fork.define(&reading_rooms, &format!("{imports}import {probe};
fn {prefix}_rooms_read() → List<Nat> {{ program_rooms_by({stem}_program(), λ (f: Nat) => rooms_at([{}], f), λ (f: Nat) => rooms_at([{}], f)) }}
", numbers(&slots), numbers(&saves)));
        let rooms = read(&mut fork, &reading_rooms, "rooms_read")?;
        if rooms.len() != m { return Err("the program's room table did not read back".into()); }
        (placement, starts_at, rooms)
    };
    let room = |function: usize| table_rooms[function];
    let rooms_definition = format!("
// The stack each function asks for below its return address: its frame
// and its callees' rooms below it, checked at each emitted function.
fn {prefix}_rooms() → Nat → Nat {{ λ (f: Nat) => rooms_at([{}], f) }}
{frames}", numbers(&table_rooms));
    // Function `k`'s code and what the placement has left after it, as the
    // certificate states them and as the next function's read starts from.
    let stated = |placement: &[String], k: usize, items: &[(u64, String)], left: usize| {
        let mut code = if k == 0 { "Start".to_string() } else { format!("{prefix}_code_{}()", k - 1) };
        for (name, item) in items { code = format!("At({code},\n    {name}, {item})"); }
        format!("
fn {prefix}_code_{k}() → Prog {{
    {code}
}}

fn {prefix}_rest_{k}() → List<Place> {{ {} }}
", rest(placement, left))
    };
    let mut items: Vec<(u64, String)> = Vec::new();
    // (items so far, places left, next label) after each function.
    let mut after: Vec<(usize, usize, u64)> = Vec::new();
    let rooms_module = format!("{probe}_table_rooms");
    // Isolate each proposal. The eager reader would otherwise retranslate
    // all the functions once per row, then again to split long emissions.
    // The certificate still checks each row against the full translation.
    if shared {
        if staged { imports.push_str("import bytes_level_translation_staged;\n"); }
        for k in 0..m {
            let row = if staged { format!("translated_row({stem}_fn{k}(), {k}, {prefix}_counts())") }
                else { format!("{prefix}_translated().routines.at_below({k}, trivial)") };
            rooms_extra.push_str(&format!("fn {prefix}_proposed_{k}() → Routine {{ {row} }}\n"));
        }
    }
    fork.define(&rooms_module, &format!("{imports}import {probe};\n{rooms_definition}{rooms_extra}"));
    let mut modules = vec![probe.clone(), rooms_module];
    let uses = |modules: &[String]| modules.iter().map(|name| format!("import {name};\n")).collect::<String>();
    for k in 0..m {
        let (taken, left, names) = after.last().copied().unwrap_or((0, placement.len(), m as u64));
        let before = if k == 0 {
            format!("fn {prefix}_placement() → List<Place> {{ {} }}\n", rest(&placement, placement.len()))
        } else {
            stated(&placement, k - 1, &items[after.get(k.wrapping_sub(2)).map_or(0, |step| step.0)..taken], left)
        };
        let (prog, places) = if k == 0 { ("Start".to_string(), format!("{prefix}_placement()")) } else { (format!("{prefix}_code_{}()", k - 1), format!("{prefix}_rest_{}()", k - 1)) };
        let step = format!("{probe}_{k}");
        let emitted = if shared {
            format!("{prefix}_proposed_{k}().emit({prog}, {k}, {m}, {places}, {names})")
        } else { emit(&prog, k, &places, names) };
        let text = format!("{imports}{}{before}
fn {prefix}_read_{k}() → List<Nat> {{
    match {emitted} {{
        None => [],
        Some(e) => Cons(prog_depth(e.prog), Cons(e.placement.len(), Cons(e.names,
            {prefix}_top_lens(e.prog, prog_depth(e.prog) - {taken}, {prefix}_top(e.prog, prog_depth(e.prog) - {taken}, []))))),
    }}
}}
", uses(&modules));
        fork.define(&step, &text);
        let numbers = read(&mut fork, &step, &format!("read_{k}"))?;
        match numbers[..] {
            // Which function and where in it: the library's mirror of the
            // emitter's tests says (`function_ir_refusal`,
            // issues/function-ir-planner-register-pressure.md). Each a read
            // of its own, as every read here is.
            [] => {
                let counts = if lent { format!("{prefix}_counts()") } else { "[]".to_string() };
                let why = format!("{probe}_refusal");
                let translated = if shared {
                    format!("import bytes_level_refusal;\nimport utf8;\nfn {prefix}_routine_refused() → List<Nat> {{ bytes_numbers(utf8::encode({prefix}_translated().refusal({}))) }}\n",
                        rest(&placement, placement.len()))
                } else { String::new() };
                let text = format!("{imports}import function_ir_refusal;\n{}
{translated}
fn {prefix}_refused() → List<Nat> {{ {stem}_fn{k}().refusal_bytes({k}, {names}, {counts}, {prefix}_rooms()) }}
fn {prefix}_shown() → List<Nat> {{ {stem}_fn{k}().shown_bytes() }}
", uses(&modules));
                let defined = fork.define_now(&why, &text).is_ok();
                let mut said = |item: &str| (if defined { read(&mut fork, &why, item).ok() } else { None })
                    .map(|bytes| String::from_utf8_lossy(&bytes.iter().map(|&b| b as u8).collect::<Vec<u8>>()).into_owned());
                let (at, nodes) = (said("refused"), said("shown"));
                let routine = if shared { said("routine_refused").map(|s| format!("\nProgram::lower: {s}")).unwrap_or_default() } else { String::new() };
                return Err(format!("the verified lowering refused this program with the planner's placement: its function {k} of {m}, callees first{}{routine}{}",
                    at.map_or(String::new(), |at| format!(", at {at}")),
                    nodes.map_or(String::new(), |nodes| format!("\n  the function's nodes, values by their ids: {nodes}"))));
            },
            [count, places, names, ..] if count as usize >= taken && places as usize <= left && numbers.len() >= 3 + count as usize - taken => {
                let new = count as usize - taken;
                let lens = &numbers[3..3 + new];
                let mut read = read_items(&numbers[3 + new..])?;
                if read.len() != new { return Err(format!("function {k}'s emission did not read back")); }
                // Its jumps in the two-byte form where they reach: the
                // placement asks for them (`Short` after its head), and the
                // code is stated with them, which the certificate's
                // emission of that placement checks.
                let short = super::labels::relax(&read, lens);
                if !short.is_empty() {
                    for (_, item) in read.iter_mut() {
                        let near = item.starts_with("Jcc(") || item.starts_with("Jmp(");
                        if near && super::labels::jump(item).is_some_and(|(to, _)| short.contains(&to)) { *item = super::labels::shortened(item); }
                    }
                    let start = starts_at[k];
                    let head = placement[start..].iter().take(2).take_while(|place| place.starts_with("Saving(") || place.starts_with("CallSlots(")).count();
                    let at = start + head;
                    for (i, to) in short.iter().enumerate() { placement.insert(at + i, format!("Short({to})")); }
                    for later in starts_at.iter_mut().skip(k + 1) { *later += short.len(); }
                    // The places left after each earlier function grew by them.
                    for step in after.iter_mut() { step.1 += short.len(); }
                }
                // The contract's ground for needing no stack alignment and
                // touching no state the model lacks: a function's code
                // calls only compiled code (docs/native/native-library-exports-design.md
                // §6, clauses 7 and 9). The function compiler emits no
                // system call; one would be refused here, not exported.
                if read.iter().any(|(_, item)| item == "Syscall") {
                    return Err(format!("function {k}'s code makes a system call: an exported function calls only compiled code"));
                }
                items.extend(read);
                if items.len() != count as usize { return Err(format!("function {k}'s emission did not read back")); }
                after.push((count as usize, places as usize, names));
            }
            _ => return Err(format!("function {k}'s emission did not read back")),
        }
        modules.push(step);
    }
    // The whole code as a literal, and what is read off it: each item's
    // length, and then the bytes by a table of the labels written from the
    // lengths, a window at a time (`asm_code_ending_onto`, as `write-elf`
    // reads them). `Prog::laid_out` and `assemble` find a label by walking
    // the program, quadratic in it, so neither is evaluated whole here or
    // in the certificate (issues/native-compile-linear-layout.md).
    let last = m - 1;
    let closing = format!("{probe}_code");
    let text = format!("{imports}{}{}
fn {prefix}_lens() → List<Nat> {{ asm_lens({prefix}_code_{last}()) }}
", uses(&modules), stated(&placement, last, &items[after.get(last.wrapping_sub(1)).map_or(0, |step| step.0)..], after[last].1));
    fork.define(&closing, &text);
    modules.push(closing.clone());
    let lens = read(&mut fork, &closing, "lens")?;
    if lens.len() != items.len() { return Err("the items' lengths do not cover the code".into()); }
    let offsets = super::labels::offsets(&lens);
    let length = offsets[items.len()] as usize;
    let pieces = cut_pieces(&lens, PIECE);
    // The literal is cut where a function ends and where a piece's window
    // does, so each is a definition.
    let mut cuts: BTreeSet<usize> = after.iter().map(|step| step.0).collect();
    cuts.extend(super::labels::piece_cuts(&pieces, items.len()));
    let table = super::labels::table(prefix, &items, &offsets);
    let mut windows = String::new();
    let mut earlier = 0;
    for &cut in cuts.iter().filter(|&&cut| cut > 0) {
        windows.push_str(&format!("fn {prefix}_bytes_{cut}() → List<Nat> {{ asm_code_ending_onto(no_fills(), {prefix}_table().labels(), asm_back({prefix}_code_{last}(), {}), {}, {}, Nil).map(λ (b: BitVec(8)) => b.toNat()) }}\n",
            items.len() - cut, cut - earlier, offsets[cut]));
        earlier = cut;
    }
    let reading = format!("{probe}_bytes");
    let text = format!("{imports}{}{table}{windows}", uses(&modules));
    fork.define(&reading, &text);
    let mut bytes = Vec::with_capacity(length);
    for &cut in cuts.iter().filter(|&&cut| cut > 0) {
        for b in read(&mut fork, &reading, &format!("bytes_{cut}"))? {
            bytes.push(u8::try_from(b).map_err(|_| "a byte above 255".to_string())?);
        }
        if bytes.len() as u64 != offsets[cut] { return Err("the items' lengths do not cover the code".into()); }
    }
    let mut code_cuts = cuts.clone();
    let stages = if shared {
        Some(emission::propose(&mut fork, &probe, prefix, &imports, &modules[1], &after, &placement, &mut code_cuts)?)
    } else { None };
    drop(fork);
    // Where a function starts: at its label, the one named after it.
    let starts = |function: usize| match items.iter().rposition(|(name, _)| *name == function as u64 + 1) {
        Some(at) if (offsets[at] as usize) < bytes.len() => Ok(offsets[at] as usize),
        Some(_) => Err("the entry is past the code".to_string()),
        None => Err("the exported function's label is not in the code".to_string()),
    };
    let entry = starts(f)?;
    let entries = program.entries.iter().map(|entry| starts(entry.index)).collect::<Result<Vec<_>, _>>()?;

    let agreement = &program.agreement;
    let parameters = arguments(program.params);
    let typed = typed_enums(&parameters, &program.enums, &program.table);
    let list = words_enums(&parameters, &program.enums, &program.table);
    let call = &program.answer;
    let mut text = definitions;
    if let Some(plan) = &stages { text.insert_str(0, emission::imports(plan)); }
    text.push_str(&rewriting);
    if spans || counted {
        text.push_str(&spans::guards(prefix, program));
    }
    // The code is stated as the literal the lowering computes, a function at
    // a time, each function's emission its own statement from the literal
    // before it: a declaration's fuel is its own, and the lowering is most
    // of what one could spend.
    if let Some(plan) = &stages { text.push_str(&plan.suffixes); }
    let suffix = |left| if shared { format!("{prefix}_pl_{left}()") } else { rest(&placement, left) };
    text.push_str(&format!("
// The placement the heuristic chose; the theorem holds for any.
fn {prefix}_placement() → List<Place> {{ {} }}
{rooms_definition}", suffix(placement.len())));
    // The literal: `{prefix}_at_{c}` its first `c` items at each cut, and
    // each function's code the cut it ends at.
    text.push_str(&super::emission::code(prefix, &items, &code_cuts));
    let mut before = ("Start".to_string(), format!("{prefix}_placement()"), m as u64);
    for (k, &(count, left, names)) in after.iter().enumerate() {
        text.push_str(&format!("
fn {prefix}_code_{k}() → Prog {{ {prefix}_at_{count}() }}

fn {prefix}_rest_{k}() → List<Place> {{ {} }}
", suffix(left)));
        let earlier = if k == 0 { "Nil".to_string() } else { format!("{stem}_first_{}()", k - 1) };
        let (started, functions, next) = if lent {
            (if k == 0 { format!("emit_functions_lent_start({prefix}_placement(), {m}, {prefix}_counts(), {prefix}_rooms())") } else { format!("{prefix}_emitted_{}()", k - 1) },
                format!("emit_functions_after_lent(Start, {stem}_first_{k}(), {prefix}_placement(), {m}, {prefix}_counts(), {prefix}_rooms())"),
                format!("emit_functions_lent_next({stem}_fn{k}(), {earlier}, {prefix}_placement(), {m}, {prefix}_counts(), {prefix}_rooms(), "))
        } else {
            (if k == 0 { format!("emit_functions_start({prefix}_placement(), {m}, {prefix}_rooms())") } else { format!("{prefix}_emitted_{}()", k - 1) },
                format!("emit_functions({stem}_first_{k}(), {prefix}_placement(), {m}, {prefix}_rooms())"),
                format!("emit_functions_next({stem}_fn{k}(), {earlier}, {prefix}_placement(), {m}, {prefix}_rooms(), "))
        };
        // The export's root is emitted alone: `{prefix}_lowers` composes it
        // with the functions before it (`lower_program_sized_emitted`).
        let alone = sret.is_some() && k == f;
        let proof = match stages.as_ref().and_then(|plan| plan.parts[k].as_ref()) {
            None => "refl".to_string(),
            Some(parts) => emission::proof(&mut text, prefix, k, &after, &before, parts)?,
        };
        text.push_str(&format!("
theorem {prefix}_emits_{k}(): EmitsAs({emitted}, {prefix}_code_{k}(), {prefix}_rest_{k}(), {names}) {{
    {proof}
}}
", emitted = emit(&before.0, k, &before.1, before.2)));
        if alone || shared { before = (format!("{prefix}_code_{k}()"), format!("{prefix}_rest_{k}()"), names); continue; }
        text.push_str(&format!("
theorem {prefix}_emitted_{k}(): EmitsAs({functions}, {prefix}_code_{k}(), {prefix}_rest_{k}(), {names}) {{
    {next}{prog}, {places}, {labels}, {started},
        {prefix}_code_{k}(), {prefix}_rest_{k}(), {names}, {prefix}_emits_{k}())
}}
", prog = before.0, places = before.1, labels = before.2));
        before = (format!("{prefix}_code_{k}()"), format!("{prefix}_rest_{k}()"), names);
    }
    let lent_counts = if lent { format!("{prefix}_counts()") } else { "[]".to_string() };
    text.push_str(&format!("
// The code's layout, by a table of its labels checked a stretch at a time.
{table}{layout}
theorem {prefix}_holes(): {prefix}_code().no_holes().IsTrue() {{ trivial }}

// Every block reads only flags it set itself (issues/x86-undefined-flags.md).
theorem {prefix}_reads(): {prefix}_code().blocks_read_own().IsTrue() {{ trivial }}

theorem {prefix}_laid(): {prefix}_code().laid_out().IsTrue() {{
    {prefix}_table().laid_out_of({prefix}_code(), {length}, {prefix}_checked_{count}(), {prefix}_holes(), {prefix}_reads())
}}

{lowers}", count = items.len(), layout = super::labels::layout(prefix, &offsets, &cuts),
        lowers = if shared {
            shared::lowering(prefix, &stem, &after, backend)
        } else if sret.is_some() {
            // The functions before the root, then the root alone.
            let earlier = after[f - 1].2;
            format!("theorem {prefix}_lowers(): lower_program_sized({stem}_fn{f}(), {stem}_first_{e}(), {prefix}_placement(), {prefix}_counts(), {prefix}_rooms())
    = Some({prefix}_code()) {{
    lower_program_sized_emitted({stem}_fn{f}(), {stem}_first_{e}(), {prefix}_placement(), {prefix}_counts(), {prefix}_rooms(), {prefix}_code_{e}(),
        {prefix}_rest_{e}(), {earlier}, {prefix}_emitted_{e}(), {prefix}_code(), {prefix}_rest_{f}(), {labels}, {prefix}_emits_{f}(), {prefix}_laid())
}}
", e = f - 1, labels = before.2)
        } else {
            format!("theorem {prefix}_lowers(): lower_program_roomed({stem}_program(), {prefix}_placement(), {lent_counts}, {prefix}_rooms()) = Some({prefix}_code()) {{
    lower_program_roomed_emitted({stem}_program(), {prefix}_placement(), {lent_counts}, {prefix}_rooms(), {prefix}_code(), {prefix}_rest_{last}(), {labels},
        {prefix}_emitted_{last}(), {prefix}_laid())
}}
", last = m - 1, labels = before.2)
        }));
    // The shared indirect adapter executes the translated callee and
    // proves completion directly, including loops with a measure.
    if let (false, Some((_, source))) = (shared, &program.sret) {
        text.push_str(&evaluable_text_over(prefix, &format!("{prefix}_program()"), m, &format!("Cons({}, {source}::arities)", program.arity + 1),
            &format!("Cons(0, {prefix}_outs())"), true));
    }
    text.push_str(&format!("
{agreement}
// The published bytes, a piece at a time from the last item: no one
// statement evaluates more of the code than a piece.
"));
    text.push_str(&super::labels::byte_pieces(prefix, &pieces, &bytes, items.len(), &offsets));
    text.push_str(&format!("
theorem {prefix}_entry_at(): asm_labels({prefix}_code())({label}) = {entry} {{ refl }}
", label = f + 1));
    let comma = if parameters.is_empty() { "" } else { ", " };
    // Through the optimizer, a return theorem takes both programs: the run
    // is the published one's, the lowering and its checks are of the one
    // made, and `{prefix}_cut_keeps` says the one made does at a function
    // reached whatever the published one does.
    let (through, programs, quiet) = if program.optimize {
        ("_through", format!("{prefix}_program(), {stem}_program()"), format!("{prefix}_quiet(), {stem}_quiet()"))
    } else { ("", format!("{prefix}_program()"), format!("{prefix}_quiet()")) };
    let keeps = |function: usize| if program.optimize { format!(" {prefix}_cut_keeps({function}, refl),") } else { String::new() };
    // A function of spans is stated over its slices: `s{k}` for span `k`,
    // lent `Mut` where the program stores into it, and its words after.
    let slices: Vec<String> = (0..program.lent.as_ref().map_or(0, |counts| counts[f] as usize)).map(|k| format!("s{k}")).collect();
    let borrows = slices.iter().enumerate()
        .map(|(k, s)| if program.marks.as_ref().is_some_and(|marks| marks[k]) { format!("Mut({s})") } else { format!("Shared({s})") })
        .collect::<Vec<_>>().join(", ");
    let words: Vec<String> = parameters.iter().skip(2 * slices.len()).cloned().collect();
    let typed_words = if words.is_empty() { String::new() } else { format!("{}: BitVec(64)", words.join(", ")) };
    // A recursive source function's bound (or definedness) is required
    // by both the return theorem and its public entry.
    let (premise, witness) = match (&program.within, program.leveled) {
        (Some(bound), _) => (format!("within: {bound}"), "within"),
        (None, true) => (format!("defined: program_defined({prefix}_program(), {f}, {list}).IsTrue()"), "defined"),
        (None, false) => (String::new(), ""),
    };
    let leading = if witness.is_empty() || parameters.is_empty() { "" } else { ", " };
    let passed = format!("{leading}{witness}");
    if let Some(more) = sret {
        // A record of three words or more, returned through memory as
        // System V returns such a structure (§16.20): the export is the
        // root, its callee the function's own program's last.
        let (callee, rest) = (f - 1, program.rest.as_deref().unwrap_or("[]"));
        let below = if callee == 0 { "Nil".to_string() } else { format!("{prefix}_first_{}()", callee - 1) };
        let source = program.sret.as_ref().unwrap().1.as_str();
        let arguments = parameters.join(", ");
        let proof = if let shared::Backend::Indirect { counted } = backend {
            indirect::returns(prefix, callee, &below, &list, call, rest, source, &format!("{arguments}{comma}"), counted.then_some(more + 1))
        } else { format!("    compiled_computes_sret<M>({prefix}_fn{callee}(), {below}, {arity}, {more}, {prefix}_placement(), {prefix}_rooms(), {prefix}_code(), {prefix}_lowers(),
        {prefix}_evaluable(), {prefix}_callees_quiet(), trivial, {prefix}_defined_everywhere(), machine, {list}, refl, trivial, {call}, {rest}, refl,
        λ b => {source}::agrees_at({arguments}{comma}b), λ b => {source}::agrees_also_at({arguments}{comma}b))", arity = program.arity) };
        text.push_str(&format!("
// The code returns the source function's record through memory
// (`Prog::ComputesSret`, function_ir_export): called at its label with the
// structure's address in RDI and the arguments after it in RSI, … and past
// the sixth on the stack above the return address (`Stack::Passed`), {room}
// bytes of stack below it, the structure's {size} bytes lent to be written
// wherever the stack does not reach, it returns the address in RAX, keeps
// the callee-saved registers and RSP, stores only into its own room and
// the structure, and leaves in the structure the record's fields, a word
// each, little-endian: C's layout of a structure of {words} words. On every
// machine, loaded anywhere.
theorem {prefix}_returns<M>(machine: Machine<M>{comma}{typed}):
    {prefix}_code().ComputesSret(machine, {f}, {room}, {prefix}_counts(), {list}, Cons({call}, {rest})) {{
{proof}
}}
", room = room(f), size = 8 * (more + 1), words = more + 1));
    } else if program.marks.is_some() {
        // A writer: the file is any whose first span is `span`, and the
        // lending lets the marked buffers be written, so `loan` asks of
        // them what a store needs (`Loan::writable`, `stored`, `apart`,
        // `keeps`, `keeps_code`). What it promises is the run's ending: the
        // function's word, and the function's span where `span` was.
        if spans {
            text.push_str(&spans::initialized(prefix, &stem, m));
        }
        text.push_str(&format!("
// The code computes the source function over its span
// (`Prog::ComputesOver`, function_ir_correct): called at its label with the
// span's address and its words in RDI, RSI, … and past the sixth on the
// stack above the return address (`Stack::Passed`), {room} bytes of stack
// below it, the file in memory with `span` its first buffer
// (`Stack::LentOver`), it returns the source function's word in RAX, keeps
// the callee-saved registers and RSP, stores only into its own room below
// that address and into the bytes of the buffers `{prefix}_marks` marks
// (`Stack::WroteIn`), and leaves the file with the function's span where
// `span` was and the rest as it was (`Stack::AnsweredOver`): on every
// machine, loaded anywhere, at any file lying anywhere the stack does not
// reach.
fn {prefix}_lending(addresses: List<BitVec(64)>, now: Buffers()) → Lending {{
    Lending::writing({prefix}_counts(), addresses, now, {prefix}_marks())
}}

theorem {prefix}_returns_over<M>(machine: Machine<M>, top: Nat, addresses: List<BitVec(64)>, span: List<BitVec(8)>, rest: Buffers(),
    loan: Loan<M>(machine.fetch, machine.data, machine.stack, top, {prefix}_lending(addresses, Cons(span, rest)).spans()){comma}{typed}):
    {prefix}_code().ComputesOver(machine, top, {prefix}_lending(addresses, Cons(span, rest)), {f}, {room}, {list}, Cons(span, rest),
        Ending(word := {call}.value, buffers := Cons({call}.after, rest))) {{
{returns}
}}

// The same read as the function's signature (`Prog::ComputesInto`,
// function_ir_borrows; docs/native/span-statements-design.md): over the
// slices {slices}, the first lent to be written and the rest to be read,
// each passed as its address and its length, the code returns the source
// function's word and leaves the function's span in the first slice and
// the others as they were, wherever the slices lie that the lending's laws
// hold (`Machine::Lends`).
theorem {prefix}_returns<M>(machine: Machine<M>, {slices}: Slice{comma_words}{typed_words}):
    {prefix}_code().ComputesInto(machine, {f}, {room}, [{borrows}], [{words}], {on}) {{
    {prefix}_code().computes_on(machine, {f}, {room}, [{borrows}], [{words}], {prefix}_counts(), λ (b: Nat) => marked({prefix}_marks(), b), refl,
        λ b held => held, Ending(word := {on}.value, buffers := [{left}]),
        λ top loan => {prefix}_returns_over<M>(machine, top, [{ats}], s0.bytes, [{others}], loan, {passed}))
}}
", slices = slices.join(", "), borrows = borrows, words = words.join(", "),
            comma_words = if words.is_empty() { "" } else { ", " }, on = program.on,
            left = std::iter::once(format!("{}.after", program.on)).chain(slices[1..].iter().map(|s| format!("{s}.bytes"))).collect::<Vec<_>>().join(", "),
            ats = slices.iter().map(|s| format!("{s}.at")).collect::<Vec<_>>().join(", "),
            others = slices[1..].iter().map(|s| format!("{s}.bytes")).collect::<Vec<_>>().join(", "),
            passed = on_slices(&parameters, slices.len(), 1).join(", "),
            room = room(f), returns = if spans {
            spans::write_returns(prefix, &stem, f, program.lent.as_ref().unwrap()[f], &parameters.join(", "), call)
        } else if program.tables.is_some() {
            // The root's row of the tables is `{prefix}_marks`, by evaluation.
            format!("    λ origin last => Ending::returns_marked{through}<M>({programs}, {prefix}_placement(), {prefix}_rooms(), {prefix}_counts(), addresses, {prefix}_tables(), {prefix}_code(),
        {prefix}_lowers(), {prefix}_evaluable(), {stem}_marked(), machine.fetch, machine.data, last, origin, machine.stack, top, Cons(span, rest), {f}, trivial,{keeps} loan,
        {list}, trivial, program_total_run_defined({prefix}_program(), {prefix}_defined_everywhere(), Cons(span, rest), {f}, {list}), rest, {call},
        {prefix}_runs(span, rest{comma}{arguments}))", arguments = parameters.join(", "), keeps = keeps(f))
        } else {
            format!("    λ origin last => Ending::returns_written{through}<M>({programs}, {prefix}_placement(), {prefix}_rooms(), {prefix}_counts(), addresses, {prefix}_marks(), {prefix}_code(),
        {prefix}_lowers(), {prefix}_evaluable(), {stem}_within(), machine.fetch, machine.data, last, origin, machine.stack, top, Cons(span, rest), loan, {f}, trivial,{keeps}
        {list}, trivial, program_total_run_defined({prefix}_program(), {prefix}_defined_everywhere(), Cons(span, rest), {f}, {list}), rest, {call},
        {prefix}_runs(span, rest{comma}{arguments}))", arguments = parameters.join(", "), keeps = keeps(f))
        }));
    } else if lent {
        // The file is any (`now`), lying anywhere (`addresses`) under the
        // lending's laws (`loan`: no buffer reaches the stack below `top`).
        // `Stack::LentOver` is what the caller owes for the spans: each
        // span's address and length the words passed for it, the call
        // entered below `top`, and the file readable in memory.
        let proof = if spans {
            text.push_str(&spans::initialized(prefix, &stem, m));
            spans::read_returns(prefix, &stem, f, program.lent.as_ref().unwrap()[f], &parameters.join(", "), call)
        } else {
            format!("    λ origin last => compiled_returns_lent{through}<M>({programs}, {prefix}_placement(), {prefix}_rooms(), {prefix}_lending(addresses, now), {prefix}_code(),
        {prefix}_lowers(), {prefix}_evaluable(), {quiet}, machine.fetch, machine.data, last, origin, machine.stack, top, loan, {f}, trivial,{keeps}
        {list}, trivial, now, program_total_defined({prefix}_program(), now, {prefix}_defined_everywhere(), {f}, {list}), {call},
        {prefix}_agrees(now{comma}{arguments}))", arguments = parameters.join(", "), keeps = keeps(f))
        };
        text.push_str(&format!("
// The code computes the source function over its spans
// (`Prog::ComputesOver`, function_ir_correct): called at its label with
// each span's address and length and its words in RDI, RSI, … and past the
// sixth on the stack above the return address (`Stack::Passed`), {room}
// bytes of stack below it, the spans readable in memory (`Stack::LentOver`),
// it returns the source function's value at the spans in RAX, keeps the
// callee-saved registers and RSP, stores only into its own room below that
// address, and leaves the spans as they were (`Stack::AnsweredOver`): on
// every machine, loaded anywhere, at any file lying anywhere the stack does
// not reach.
fn {prefix}_lending(addresses: List<BitVec(64)>, now: Buffers()) → Lending {{ Lending::reading({prefix}_counts(), addresses, now) }}

theorem {prefix}_returns_over<M>(machine: Machine<M>, top: Nat, addresses: List<BitVec(64)>, now: Buffers(),
    loan: Loan<M>(machine.fetch, machine.data, machine.stack, top, {prefix}_lending(addresses, now).spans()){comma}{typed}):
    {prefix}_code().ComputesOver(machine, top, {prefix}_lending(addresses, now), {f}, {room}, {list}, now,
        Ending(word := {call}, buffers := now)) {{
{proof}
}}

// The same read as the function's signature (`Prog::ComputesOn`,
// function_ir_borrows; docs/native/span-statements-design.md): over the
// slices {slices}, lent to be read and each passed as its address and its
// length, the code returns the source function's value at their bytes and
// leaves them as they were, wherever they lie that the lending's laws hold
// (`Machine::Lends`).
theorem {prefix}_returns<M>(machine: Machine<M>, {slices}: Slice{comma_words}{typed_words}):
    {prefix}_code().ComputesOn(machine, {f}, {room}, [{borrows}], [{words}], {on}, [{left}]) {{
    {prefix}_code().computes_on(machine, {f}, {room}, [{borrows}], [{words}], {prefix}_counts(), λ (_: Nat) => False, refl,
        λ b held => absurd(held), Ending(word := {on}, buffers := [{left}]),
        λ top loan => {prefix}_returns_over<M>(machine, top, [{ats}], [{left}], loan, {passed}))
}}
", slices = slices.join(", "), borrows = borrows, words = words.join(", "),
            comma_words = if words.is_empty() { "" } else { ", " }, on = program.on,
            left = slices.iter().map(|s| format!("{s}.bytes")).collect::<Vec<_>>().join(", "),
            ats = slices.iter().map(|s| format!("{s}.at")).collect::<Vec<_>>().join(", "),
            passed = on_slices(&parameters, slices.len(), 1).join(", "),
            room = room(f)));
    } else if let Some(rest) = &program.rest {
        // A record of two words: its first field in RAX and its second in
        // RDX, the System V return of such a structure. The program is
        // lowered as published. The translated call proves agreement
        // for the entire returned list, including the second register.
        let earlier = if f == 0 { "Nil".to_string() } else { format!("{prefix}_first_{}()", f - 1) };
        let arguments = parameters.join(", ");
        let proof = if counted {
            format!("    placed_registers_at<M>({prefix}_program(), {prefix}_translated(), {prefix}_translation(), {prefix}_fits(), trivial,
        {prefix}_placement(), {prefix}_code(), {prefix}_rooms(), {prefix}_placed(), machine, {f}, trivial, trivial, refl,
        {list}, {call}, {rest}, {prefix}_agrees({arguments}), {prefix}_agrees_also({arguments}), guard_fuel({rows}),
        λ io => guarded_registers(counted_policy(), counted_policy_sound(), {prefix}_translated(), {f}, 2,
            {prefix}_blocks(), [], {list}, io, {prefix}_guarded_{rows}(), refl))", rows = f + 1)
        } else if shared {
            format!("    placed_registers<M>({prefix}_program(), {prefix}_translated(), {prefix}_translation(), {prefix}_fits(), trivial,
        {prefix}_placement(), {prefix}_code(), {prefix}_rooms(), {prefix}_placed(), machine, {f}, trivial, trivial, refl,
        {list}, {call}, {rest}, {prefix}_agrees({arguments}), {prefix}_agrees_also({arguments}),
        {prefix}_translated().routines.at_below({f}, trivial), refl, refl, refl)")
        } else {
            format!("    compiled_computes_both<M>({prefix}_fn{f}(), {earlier}, {prefix}_placement(), {prefix}_rooms(), {prefix}_code(), {prefix}_lowers(), {prefix}_evaluable(),
        {prefix}_quiet(), machine, {list}, refl, {call}, {rest}, {prefix}_agrees({arguments}), {prefix}_agrees_also({arguments}),
        program_total_defined({prefix}_program(), Nil, {prefix}_defined_everywhere(), {f}, {list}))")
        };
        text.push_str(&format!("
// The code computes the source function's record of two words
// (`Prog::ComputesBoth`, function_ir_correct): called at its label with its
// arguments in RDI, RSI, … and past the sixth on the stack above the
// return address (`Stack::Passed`), {room} bytes of stack below it, it
// returns the record's first field in RAX and its second in RDX, keeps the
// callee-saved registers and RSP, and leaves memory as it was but for
// stores into its own room below that address (`Stack::Wrote`): on every
// machine, loaded anywhere.
theorem {prefix}_returns<M>(machine: Machine<M>{comma}{typed}): {prefix}_code().ComputesBoth(machine, {f}, {room}, {list}, {call}, {rest}) {{
{proof}
}}
", room = room(f)));
    } else if backend == shared::Backend::Levels {
        text.push_str(&levels::returns(prefix, program, room(f), &premise, witness));
    } else if shared {
        text.push_str(&shared::returns(prefix, program, room(f), counted));
    } else {
        text.push_str(&format!("
// The code computes the source function (`Prog::Computes`,
// function_ir_correct): called at its label with its arguments in RDI,
// RSI, … and past the sixth on the stack above the return address
// (`Stack::Passed`), {room} bytes of stack below it, it returns the source
// function's value in RAX, keeps the callee-saved registers and RSP, and
// leaves memory as it was but for stores into its own room below that
// address (`Stack::Wrote`): on every machine, loaded anywhere.
theorem {prefix}_returns<M>(machine: Machine<M>{comma}{typed}{premise}): {prefix}_code().Computes(machine, {f}, {room}, {list}, {call}) {{
    compiled_computes<M>({prefix}_program(), {prefix}_placement(), {prefix}_rooms(), {prefix}_code(), {prefix}_lowers(), {prefix}_evaluable(),
        machine, {f}, trivial, {list}, trivial, {defined}, {call},
        {prefix}_agrees({arguments}{passed}))
}}
", room = room(f), arguments = parameters.join(", "),
            premise = if premise.is_empty() { String::new() } else { format!(", {premise}") },
            defined = match (&program.within, program.leveled) {
                (Some(_), _) => format!("{prefix}_defined({}{}within)", parameters.join(", "), if parameters.is_empty() { "" } else { ", " }),
                (None, true) => "defined".to_string(),
                (None, false) if program.flat => format!("{prefix}_defined_flat({})", parameters.join(", ")),
                (None, false) => format!("program_total_defined({prefix}_program(), Nil, {prefix}_defined_everywhere(), {f}, {list})"),
            }));
    }
    // Implements quantifies over all words, whereas an enum's contract
    // holds only at its real values, passed as their tags and payloads.
    if !lent && program.rest.is_none() && program.enums.is_empty() && !program.leveled {
        text.push_str(&format!("
// The same at every argument list: the code implements the source function
// (`Prog::Implements`).
theorem {prefix}_implements<M>(machine: Machine<M>): {prefix}_code().Implements(machine, {f}, {room}, {arity}, {spec}) {{
    {binders}{prefix}_returns<M>(machine{comma}{arguments})
}}
", room = room(f), arguments = parameters.join(", "), arity = parameters.len(), spec = curried(call, &parameters),
            binders = binders(&parameters)));
    }
    // A loan is two System V words. Keep the same borrows and buffers
    // as the source-level slice theorem, including a writer's new bytes.
    use entry::ResultKind;
    let root = entry::Entry { image: prefix, name: prefix, index: f, offset: entry, depth: room(f) };
    if lent && sret.is_none() {
        let args = slices.iter().chain(&words).cloned().collect::<Vec<_>>().join(", ");
        let (answer, leaves) = if program.marks.is_some() {
            (format!("{}.value", program.on), format!("Borrow::left([{borrows}], {}.after)", program.on))
        } else {
            (program.on.clone(), format!("Borrow::bytes([{borrows}])"))
        };
        let formals = format!("{}: Slice{}{}", slices.join(", "), if words.is_empty() { "" } else { ", " }, typed_words);
        text.push_str(&root.theorem(&formals, &args, ResultKind::Spans,
            &format!("[{borrows}], [{}], {answer}, {leaves}", words.join(", "))));
    } else {
        let (kind, values) = match &program.rest {
            Some(rest) if sret.is_some() => (ResultKind::Indirect, format!("{list}, Cons({call}, {rest})")),
            Some(rest) => (ResultKind::Pair, format!("{list}, {call}, {rest}")),
            None => (ResultKind::Word, format!("{list}, {call}")),
        };
        text.push_str(&root.theorem(&format!("{typed}{leading}{premise}"), &format!("{}{passed}", parameters.join(", ")), kind, &values));
    }
    // The program's other exported functions, each at its own label: a
    // function of words, lent nothing, so its contract is the plain one
    // whatever the root's is. In a program that is lent spans that is
    // `compiled_returns_unlent`: the function reads none, and the program
    // stores into none.
    for (entry, at) in program.entries.iter().zip(&entries) {
        let (symbol, g, call) = (&entry.symbol, entry.index, &entry.source);
        let parameters: Vec<String> = (0..entry.arity).map(|i| format!("a{i}")).collect();
        let typed = if parameters.is_empty() { String::new() } else { format!("{}: BitVec(64)", parameters.join(", ")) };
        let list = format!("[{}]", parameters.join(", "));
        let comma = if parameters.is_empty() { "" } else { ", " };
        let arguments = parameters.join(", ");
        let proved = if shared && !lent {
            shared::entry_proof(prefix, entry, &arguments, counted)
        } else if shared {
            let agrees = spans::read_agreement(prefix, &stem, g, "[]", &arguments, &format!("{call}({arguments})"),
                format!("{symbol}_native_agrees({arguments})"));
            format!("    let agrees = {agrees};
    placed_unlent_value<M>({stem}_program(), {prefix}_translated(), {prefix}_translation(),
        {prefix}_fits(), {stem}_quiet(), {prefix}_placement(), {prefix}_code(), {prefix}_rooms(), {prefix}_placed(),
        machine, {g}, trivial, trivial, {list}, {call}({arguments}), agrees,
        unlent_dag_counts({stem}_program(), {prefix}_translated(), {prefix}_counts(), {prefix}_counts_ok(), {prefix}_rows_checked_0().dag),
        unlent_entry_counts({stem}_program(), {prefix}_translated(), {prefix}_counts(), {g}, {arity}, {prefix}_counts_ok(), refl))",
                arity = entry.arity)
        } else if lent {
            format!("    λ origin last => compiled_returns_unlent{through}<M>({programs}, {prefix}_placement(), {prefix}_rooms(), {prefix}_counts(), {prefix}_code(), {prefix}_lowers(),
        {prefix}_evaluable(), {quiet}, machine.fetch, machine.data, last, origin, machine.stack, {g}, trivial,{keeps} refl, {list}, trivial,
        program_total_defined({prefix}_program(), [], {prefix}_defined_everywhere(), {g}, {list}), {call}({arguments}), {symbol}_native_agrees({arguments}))", keeps = keeps(g))
        } else {
            format!("    λ origin last => compiled_returns<M>({prefix}_program(), {prefix}_placement(), {prefix}_rooms(), {prefix}_code(), {prefix}_lowers(), {prefix}_evaluable(),
        machine.fetch, machine.data, last, origin, machine.stack, {g}, trivial, {list}, trivial,
        program_total_defined({prefix}_program(), Nil, {prefix}_defined_everywhere(), {g}, {list}), {call}({arguments}), {symbol}_native_agrees({arguments}))")
        };
        text.push_str(&format!("
theorem {symbol}_native_entry_at(): asm_labels({prefix}_code())({label}) = {at} {{ refl }}

// `{symbol}` is the program's function {g}, exported at its own label, and
// computes `{call}` (`Prog::Computes`): called there with its arguments in
// RDI, RSI, … and past the sixth on the stack above the return address
// (`Stack::Passed`), {room} bytes of stack below it, the code returns
// `{call}`'s value in RAX, keeps the callee-saved registers and RSP, and
// leaves memory as it was but for stores into its own room below that
// address (`Stack::Wrote`).
theorem {symbol}_native_returns<M>(machine: Machine<M>{comma}{typed}): {prefix}_code().Computes(machine, {g}, {room}, {list}, {call}({arguments})) {{
{proved}
}}

theorem {symbol}_native_implements<M>(machine: Machine<M>): {prefix}_code().Implements(machine, {g}, {room}, {arity}, {spec}) {{
    {binders}{symbol}_native_returns<M>(machine{comma}{arguments})
}}
", label = g + 1, room = room(g), arity = parameters.len(), spec = curried(&format!("{call}({arguments})"), &parameters),
            binders = binders(&parameters)));
        let label = entry::Entry { image: prefix, name: &format!("{symbol}_native"), index: g, offset: *at, depth: room(g) };
        text.push_str(&label.theorem(&typed, &arguments, ResultKind::Word, &format!("{list}, {call}({arguments})")));
    }
    let rooms = program.entries.iter().map(|entry| room(entry.index)).collect();
    Ok(Compiled { text, bytes, entry, entries, room: room(f), rooms })
}

/// The source function as a value of `Words(n)` (function_ir_correct), from
/// its call at the words `parameters`: the function's name when the call is
/// that name applied to them, and the call under a binder for each word
/// otherwise.
fn curried(call: &str, parameters: &[String]) -> String {
    if parameters.is_empty() { return format!("({call})"); }
    let applied = format!("({})", parameters.join(", "));
    match call.strip_suffix(&applied) {
        Some(name) if !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_' || c == ':') => name.to_string(),
        _ => format!("(λ {} => {call})", parameters.iter().map(|p| format!("({p}: BitVec(64))")).collect::<Vec<_>>().join(" ")),
    }
}

/// A binder for each word, before a term at them.
fn binders(parameters: &[String]) -> String {
    if parameters.is_empty() { String::new() } else { format!("λ {} => ", parameters.join(" ")) }
}

/// `{prefix}_evaluable`: the program's functions evaluable, checked by
/// `program_scan_at` (one pass over each function,
/// issues/function-ir-evaluable-quadratic.md) a function per declaration,
/// so the kernel's per-declaration fuel bounds the largest function rather
/// than the program; `program_scan_at_drop` joins them, from the last
/// function (`{prefix}_scans_{k}` covers functions `0..=k`). `arities` is
/// how many words each function takes, the last function's first: a
/// function's statement checks its own entry and reads its callees' there,
/// where reading them off the callees would force each callee's code
/// (issues/compile-x86-certificate-memory.md).
fn evaluable_text(prefix: &str, functions: usize, arities: &str) -> String {
    evaluable_text_over(prefix, &format!("{prefix}_program()"), functions, arities, &format!("{prefix}_outs()"), true)
}

/// [`evaluable_text`] of any program, spelled as `program`.
/// `outs` the table of how many words each function returns past its
/// first, the last function's first (`program_total_at`).
/// `total`: whether to state it defined at every argument list
/// (`{prefix}_defined_everywhere`), which a program with a function that
/// calls itself is not.
pub(super) fn evaluable_text_over(prefix: &str, program: &str, functions: usize, arities: &str, outs: &str, total: bool) -> String {
    let table = format!("{prefix}_arities()");
    let mut text = format!("// How many words each function takes, the last function's first.
fn {prefix}_arities() → List<Nat> {{ {arities} }}

theorem {prefix}_scans_none(): program_scan_at({program}.drop({functions}), {table}.drop({functions})).IsTrue() {{ trivial }}\n");
    for k in 0..functions {
        let below = if k == 0 { "none".to_string() } else { (k - 1).to_string() };
        text.push_str(&format!("theorem {prefix}_scanned_{k}(): program_scan_at_head({program}.drop({d}), {table}.drop({d})).IsTrue() {{ trivial }}
theorem {prefix}_scans_{k}(): program_scan_at({program}.drop({d}), {table}.drop({d})).IsTrue() {{
    program_scan_at_drop({program}, {table}, {d}, {prefix}_scanned_{k}(), {prefix}_scans_{below}())
}}
", d = functions - 1 - k));
    }
    text.push_str(&format!("theorem {prefix}_evaluable(): program_evaluable({program}).IsTrue() {{
    program_scan_at_evaluable({program}, {table}, program_scan_at_drop_zero({program}, {table}, {prefix}_scans_{last}()))
}}

", last = functions - 1));
    if !total { return text; }
    // No node of the program requires anything of its operands, and each
    // call names as many words as its callee returns, so it is defined at
    // every argument list (`program_total_defined`), checked a function at
    // a time as the scan is, against the table of counts (`outs`) as the
    // scan is against the arities: no check evaluates a callee.
    text.push_str(&format!("theorem {prefix}_totals_none(): program_total_at({program}.drop({functions}), {outs}.drop({functions})).IsTrue() {{ trivial }}\n"));
    for k in 0..functions {
        let below = if k == 0 { "none".to_string() } else { (k - 1).to_string() };
        text.push_str(&format!("theorem {prefix}_total_head_{k}(): program_total_at_head({program}.drop({d}), {outs}.drop({d})).IsTrue() {{ trivial }}
theorem {prefix}_totals_{k}(): program_total_at({program}.drop({d}), {outs}.drop({d})).IsTrue() {{
    program_total_at_drop({program}, {outs}, {d}, {prefix}_total_head_{k}(), {prefix}_totals_{below}())
}}
", d = functions - 1 - k));
    }
    text.push_str(&format!("theorem {prefix}_defined_everywhere(): program_total({program}).IsTrue() {{
    program_total_at_total({program}, {outs}, program_total_at_drop_zero({program}, {outs}, {prefix}_totals_{last}()))
}}", last = functions - 1));
    text
}

/// `{prefix}_quiet`: no function of the program stores into a buffer, so
/// it reads the file it is lent and leaves it. A function at a time, as
/// [`evaluable_text`] is: the kernel's fuel is per declaration, and a
/// program with the scanner's automaton in it is past what one evaluation
/// walks (`program_quiet_drop`).
fn quiet_text(prefix: &str, functions: usize) -> String {
    quiet_text_over(prefix, &format!("{prefix}_program()"), functions)
}

/// [`quiet_text`] of any program, spelled as `program`, its theorems
/// named from `prefix`.
fn quiet_text_over(prefix: &str, program: &str, functions: usize) -> String {
    let program = program.to_string();
    let mut text = format!("// No function of the program stores into a buffer: it reads the file it is
// lent and leaves it.
theorem {prefix}_quiet_none(): program_quiet({program}.drop({functions})).IsTrue() {{ trivial }}\n");
    for k in 0..functions {
        let below = if k == 0 { "none".to_string() } else { (k - 1).to_string() };
        text.push_str(&format!("theorem {prefix}_quiet_head_{k}(): program_quiet_head({program}.drop({d})).IsTrue() {{ trivial }}
theorem {prefix}_quiet_{k}(): program_quiet({program}.drop({d})).IsTrue() {{
    program_quiet_drop({program}, {d}, {prefix}_quiet_head_{k}(), {prefix}_quiet_{below}())
}}
", d = functions - 1 - k));
    }
    text.push_str(&format!("theorem {prefix}_quiet(): program_quiet({program}).IsTrue() {{
    program_quiet_drop_zero({program}, {prefix}_quiet_{last}())
}}", last = functions - 1));
    text
}

/// `{prefix}_marked`: every function's stores are into buffers its own row
/// of `{prefix}_tables` marks, and every call, over views or not, is of a
/// callee whose row its caller's meets (`program_marked_needs`). One
/// evaluation over the program: a call's check reads its callee's row.
fn marked_text(prefix: &str, stem: &str) -> String {
    format!("// Each function stores into the buffers its row of `{prefix}_tables` marks, and calls only callees whose rows its own meets.
theorem {stem}_marked(): program_marked({stem}_program(), {prefix}_tables()).IsTrue() {{ trivial }}")
}

/// `{prefix}_within`: every store of the program is into a buffer
/// `{prefix}_marks` marks, so a caller that lends those to write has lent
/// all the program stores into (`program_stores_marked`). A function at a
/// time, as [`quiet_text`] is.
fn within_text(prefix: &str, stem: &str, functions: usize) -> String {
    let (program, marks) = (format!("{stem}_program()"), format!("{prefix}_marks()"));
    let mut text = format!("// Every store of the program is into a buffer `{prefix}_marks` marks.
theorem {stem}_within_none(): program_stores_within({program}.drop({functions}), {marks}).IsTrue() {{ trivial }}\n");
    for k in 0..functions {
        let below = if k == 0 { "none".to_string() } else { (k - 1).to_string() };
        text.push_str(&format!("theorem {stem}_within_head_{k}(): program_stores_within_head({program}.drop({d}), {marks}).IsTrue() {{ trivial }}
theorem {stem}_within_{k}(): program_stores_within({program}.drop({d}), {marks}).IsTrue() {{
    program_stores_within_drop({program}, {marks}, {d}, {stem}_within_head_{k}(), {stem}_within_{below}())
}}
", d = functions - 1 - k));
    }
    text.push_str(&format!("theorem {stem}_within(): program_stores_within({program}, {marks}).IsTrue() {{
    program_stores_within_drop_zero({program}, {marks}, {stem}_within_{last}())
}}", last = functions - 1));
    text
}

/// The program's agreement with its source: `{prefix}_evaluable`, each
/// function's agreement, and `{prefix}_agrees`, the program's root
/// function evaluating to the source function (`program_eval_sources`).
pub(super) fn agreement_text(prefix: &str, program: &function_ir_source::ReflectedProgram) -> String {
    let root = &program.functions[program.root];
    let f = program.root;
    // Each function proved on its own, its calls answered by its callees'
    // sources; then the program by `program_eval_sources`.
    let sources = format!("{prefix}_sources()");
    let mut answers = "[BitVec::zero()]".to_string();
    for (k, function) in program.functions.iter().enumerate().rev() {
        let words: Vec<String> = (0..function.arity).map(|i| format!("words.word({i})")).collect();
        answers = format!("match g{k} {{ Zero => [{}], Succ(g{}) => {answers} }}", function.answer(&words), k + 1);
    }
    let mut agreements = format!("// What each function computes: its source.
fn {prefix}_sources() → Answers() {{
    λ (g0: Nat) (words: List<BitVec(64)>) => {answers}
}}

");
    let mut sourced = "trivial".to_string();
    for (k, function) in program.functions.iter().enumerate() {
        agreements.push_str(&function_agreement(&format!("{prefix}_fn{k}"), &sources, function));
        let arguments = arguments(function.arity);
        // Each function returns one word, so its words are that word's
        // list by conversion.
        let one = |agrees: String| format!("cong_fn<BitVec(64), List<BitVec(64)>>(λ x => [x], {agrees})");
        let at = if function.arity == 0 { one(format!("{prefix}_fn{k}_agrees()")) } else { format!("λ {} => {}", arguments.join(" "), one(format!("{prefix}_fn{k}_agrees({})", arguments.join(", ")))) };
        sourced = format!("⟨λ (words: List<BitVec(64)>) (fits: words.len() = {n}) => spread({n}, λ (ws: List<BitVec(64)>) => {prefix}_fn{k}().eval_words({sources}, ws) = {sources}({k}, ws),
            {at}, words, fits),
        {sourced}⟩", n = function.arity);
    }
    let parameters = arguments(root.arity);
    let typed = typed(&parameters);
    let list = format!("[{}]", parameters.join(", "));
    let call = root.answer(&parameters);
    let arities: Vec<String> = program.functions.iter().rev().map(|function| function.arity.to_string()).collect();
    // Each function returns one word: none past it.
    let outs = program.functions.iter().map(|_| "0").collect::<Vec<_>>().join(", ");
    let evaluable = evaluable_text(prefix, program.functions.len(), &format!("[{}]", arities.join(", ")));
    format!("// How many words each function returns past its first, the last function's first.
fn {prefix}_outs() → List<Nat> {{ [{outs}] }}

{evaluable}

{agreements}
theorem {prefix}_sourced(): program_sourced({prefix}_program(), {sources}) {{
    {sourced}
}}

// The program's function {f} evaluates to the source function.
theorem {prefix}_agrees({typed}): program_eval({prefix}_program(), {f}, {list}) = {call} {{
    cong_fn<List<BitVec(64)>, BitVec(64)>(λ l => first_word(l),
        program_eval_sources({prefix}_program(), {prefix}_evaluable(), trivial, {sources}, {prefix}_sourced(), {f}, {list}, trivial))
}}
")
}

/// `import` lines for the modules the program's functions come from.
pub(super) fn owner_imports(program: &function_ir_source::ReflectedProgram) -> String {
    let mut owners: Vec<&str> = program.functions.iter().filter_map(|function| function.source_name.rsplit_once("::").map(|(owner, _)| owner)).collect();
    owners.sort();
    owners.dedup();
    owners.iter().map(|owner| format!("import {};\n", heather_elab::surface_module_name(owner))).collect()
}

/// The program's definitions: each function `{prefix}_fn{k}()`, the lists `{prefix}_first_{k}()` and `{prefix}_program()`.
pub(super) fn program_text(prefix: &str, program: &function_ir_source::ReflectedProgram) -> String {
    let mut definitions = String::new();
    definitions.push_str(&format!("\n// The program, function `k` the one with `k` after it: {}.\n", program.functions.iter().map(|function| function.source_name.as_str()).collect::<Vec<_>>().join(", ")));
    for (k, function) in program.functions.iter().enumerate() {
        definitions.push_str(&format!("fn {prefix}_fn{k}() → Function {{\n    {}\n}}\n\n", function.render()));
    }
    // The exported function is the last, so the first the program lists;
    // the others answer its calls.
    // The program's first functions, each list the last one's with one
    // more: what each function's emission starts from.
    let m = program.functions.len();
    for k in 0..m {
        let earlier = if k == 0 { "Nil".to_string() } else { format!("{prefix}_first_{}()", k - 1) };
        definitions.push_str(&format!("fn {prefix}_first_{k}() → List<Function> {{ Cons({prefix}_fn{k}(), {earlier}) }}\n"));
    }
    definitions.push_str(&format!("fn {prefix}_program() → List<Function> {{ {prefix}_first_{}() }}\n\n", m - 1));
    definitions
}

/// Function `name`'s agreement with its source, its calls answered by
/// `sources`: by conversion, through an expansion.
fn function_agreement(name: &str, sources: &str, function: &function_ir_source::ProgramFunction) -> String {
    let arguments = arguments(function.arity);
    let typed = typed(&arguments);
    let list = format!("[{}]", arguments.join(", "));
    let answer = function.answer(&arguments);
    let joined = arguments.join(", ");
    let source = &function.source_name;
    // With its calls open, the function is its expansion by conversion and
    // no callee is unfolded; with the callees' sources for them, the
    // expansion is the source.
    let expands = if function.decided { "split_all;\n    all_goals { refl }" } else { "refl" };
    format!("// `{source}` as the decision tree it compiles, its calls answered by `call`.
fn {name}_expansion(call: Answers(){more}) → BitVec(64) {{
    {expansion}
}}

theorem {name}_expanded(call: Answers(){more}): {name}().eval(call, {list}) = {name}_expansion(call{rest}) {{ refl }}

theorem {name}_expands({typed}): {name}_expansion({sources}{rest}) = {answer} {{
    {expands}
}}

theorem {name}_agrees({typed}): {name}().eval({sources}, {list}) = {answer} {{
    trans({name}_expanded({sources}{rest}), {name}_expands({joined}))
}}

", more = if typed.is_empty() { String::new() } else { format!(", {typed}") }, rest = if joined.is_empty() { String::new() } else { format!(", {joined}") },
        expansion = function.expansion)
}

/// A function's arguments as the certificate names them.
/// The code's words as a statement over slices spells them: span `k`'s
/// address `s{k}.at` (or, where the source function takes the span, its
/// bytes) and its length `s{k}.length()`, then the words as they are.
/// `form` 0 is the source function's arguments, 1 the code's.
fn on_slices(parameters: &[String], spans: usize, form: usize) -> Vec<String> {
    parameters.iter().enumerate().map(|(i, a)| match (i < 2 * spans, i % 2, form) {
        (true, 0, 0) => format!("s{}.bytes", i / 2),
        (true, 0, _) => format!("s{}.at", i / 2),
        (true, _, _) => format!("s{}.length()", i / 2),
        _ => a.clone(),
    }).collect()
}

fn arguments(arity: usize) -> Vec<String> { (0..arity).map(|i| format!("a{i}")).collect() }

/// The parameters' binders, an enum's at its type (`RecInfo::enum_at`,
/// entry `i` of `table`) and a word's at `BitVec(64)`.
/// A parameter that is a record of several words, among `enums`: its table
/// entry past this (docs/native/runtime-fn-setups-design.md §16.17). It
/// is quantified as the record and passed in its fields' words
/// (`RecInfo::record_at`, `RecInfo::record_words`).
const RECORD: u64 = 1 << 32;

/// A record result's enum field, as `{prefix}_field_widths` reads it back:
/// `ENUM_FIELD` plus the enum's table entry, past every word's width. It is
/// returned as its tag word (`RecInfo::enum_word`, §16.18).
const ENUM_FIELD: u64 = 1 << 20;

fn typed_enums(arguments: &[String], enums: &[(usize, u64)], table: &str) -> String {
    if enums.is_empty() { return typed(arguments); }
    arguments.iter().enumerate().map(|(k, a)| match enums.iter().find(|(at, _)| *at == k) {
        Some((_, i)) if *i >= RECORD => format!("{a}: RecInfo::record_at({table}, {})", i - RECORD),
        Some((_, i)) => format!("{a}: RecInfo::enum_at({table}, {i})"),
        None => format!("{a}: BitVec(64)"),
    }).collect::<Vec<_>>().join(", ")
}

/// The list of words the code is passed: an enum's own, its tag word and
/// then its slots (`RecInfo::enum_words`), and a word itself; the words
/// between two enums as one literal list.
fn words_enums(arguments: &[String], enums: &[(usize, u64)], table: &str) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut run: Vec<String> = Vec::new();
    for (k, a) in arguments.iter().enumerate() {
        match enums.iter().find(|(at, _)| *at == k) {
            Some((_, i)) => {
                if !run.is_empty() { parts.push(format!("[{}]", run.join(", "))); run.clear(); }
                parts.push(if *i >= RECORD { format!("RecInfo::record_words({table}, {}, {a})", i - RECORD) } else { format!("RecInfo::enum_words({table}, {i}, {a})") });
            }
            None => run.push(a.clone()),
        }
    }
    if !run.is_empty() || parts.is_empty() { parts.push(format!("[{}]", run.join(", "))); }
    parts.join(" ++ ")
}

fn typed(arguments: &[String]) -> String {
    if arguments.is_empty() { String::new() } else { format!("{}: BitVec(64)", arguments.join(", ")) }
}

/// Bytes a piece of the published code is cut at, at least: about a
/// quarter of a declaration's fuel at the cost of an assembled byte.
pub(crate) const PIECE: usize = 256;

/// A piece of the published code: how many items from the end it starts,
/// how many items it has, and the byte it starts at.
pub(crate) struct Piece { pub back: usize, pub count: usize, pub start: usize }

/// Pieces of whole items, about `size` bytes each, from the end.
pub(crate) fn cut_pieces(lens: &[u64], size: usize) -> Vec<Piece> {
    cut_pieces_capped(lens, size, usize::MAX)
}

/// Like `cut_pieces`, also capping items per piece so `asm_code_ending`'s
/// carried `Nat::sub` chain stays shallow for pure-`K0` replay.
pub(crate) fn cut_pieces_capped(lens: &[u64], size: usize, max_items: usize) -> Vec<Piece> {
    let mut at: usize = lens.iter().sum::<u64>() as usize;
    let mut back = 0;
    let mut pieces = Vec::new();
    let mut items_in = 0;
    let mut start = at;
    for len in lens.iter().rev() {
        start -= *len as usize;
        items_in += 1;
        if at - start >= size || items_in >= max_items {
            pieces.push(Piece { back, count: items_in, start });
            back += items_in;
            items_in = 0;
            at = start;
        }
    }
    if items_in > 0 { pieces.push(Piece { back, count: items_in, start }); }
    pieces
}

pub(super) const GPRS: [&str; 16] = ["Rax", "Rcx", "Rdx", "Rbx", "Rsp", "Rbp", "Rsi", "Rdi", "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"];
const LOW_BYTES: [Option<&str>; 16] = [Some("Al"), Some("Cl"), Some("Dl"), Some("Bl"), None, Some("Bpl"), Some("Sil"), Some("Dil"),
    Some("R8b"), Some("R9b"), Some("R10b"), Some("R11b"), Some("R12b"), Some("R13b"), Some("R14b"), Some("R15b")];
const CONDITIONS: [&str; 16] = ["O", "NO", "B", "AE", "E", "NE", "BE", "A", "S", "NS", "P", "NP", "L", "GE", "LE", "G"];

/// The code as `Prog::numbers` writes it, back as source: each item's name
/// and the item. A misreading is no hazard to the proof, which checks the
/// literal against the lowering; it is a refusal the compiler reports.
fn read_items(numbers: &[u64]) -> Result<Vec<(u64, String)>, String> {
    read_items_with(numbers, &|width, n| format!("@bitvec::BitVec::ofNat({width}, {n})"))
}

/// [`read_items`], each immediate spelled by `word` from its width and value.
pub(crate) fn read_items_with(numbers: &[u64], word: &dyn Fn(u32, u64) -> String) -> Result<Vec<(u64, String)>, String> {
    let mut at = numbers.iter().copied();
    let mut next = || at.next().ok_or_else(|| "the code's numbers end early".to_string());
    let bad = || "the code's numbers are malformed".to_string();
    let gpr = |n: u64| GPRS.get(n as usize).copied().ok_or_else(bad);
    let low = |n: u64| LOW_BYTES.get(n as usize).copied().flatten().ok_or_else(bad);
    let mut items = Vec::new();
    let total = numbers.len();
    let mut used = 0;
    while used < total {
        let mut take = || { used += 1; next() };
        let name = take()?;
        let item = match take()? {
            // A block, and one that may divide (`Guarded`): the same
            // instructions, run under `NoFaults`.
            kind @ (0 | 16) => {
                let count = take()?;
                let mut instructions = Vec::new();
                for _ in 0..count {
                    let instruction = match take()? {
                        tag @ (0 | 2 | 3 | 4 | 5 | 6 | 7 | 11) => {
                            let op = ["MovRR", "", "AddRR", "SubRR", "AndRR", "OrRR", "XorRR", "CmpRR", "", "", "", "TestRR"][tag as usize];
                            format!("{op}({}, {})", gpr(take()?)?, gpr(take()?)?)
                        }
                        1 => format!("MovRI({}, {})", gpr(take()?)?, word(64, take()?)),
                        tag @ 8..=10 => format!("{}({})", ["SetBelow", "SetLess", "SetEqual"][tag as usize - 8], low(take()?)?),
                        12 => format!("AddRI8({}, {})", gpr(take()?)?, word(8, take()?)),
                        13 => format!("AddRI32({}, {})", gpr(take()?)?, word(32, take()?)),
                        14 => {
                            let op = *["OpShl", "OpShr", "OpSar"].get(take()? as usize).ok_or_else(bad)?;
                            format!("ShiftOne({op}, {})", gpr(take()?)?)
                        }
                        15 => {
                            let op = *["OpShl", "OpShr", "OpSar"].get(take()? as usize).ok_or_else(bad)?;
                            format!("ShiftImm({op}, {}, {})", gpr(take()?)?, word(8, take()?))
                        }
                        16 => format!("Bswap32({})", gpr(take()?)?),
                        19 => format!("CmpRI8({}, {})", gpr(take()?)?, word(8, take()?)),
                        20 => format!("CmpRI32({}, {})", gpr(take()?)?, word(32, take()?)),
                        21 => format!("MovRI32({}, {})", gpr(take()?)?, word(32, take()?)),
                        17 => format!("MovSelf32({})", gpr(take()?)?),
                        18 => format!("RorRI32({}, {})", gpr(take()?)?, word(8, take()?)),
                        22 => format!("ImulRR({}, {})", gpr(take()?)?, gpr(take()?)?),
                        23 => format!("MulR({})", gpr(take()?)?),
                        25 => format!("DivR({})", gpr(take()?)?),
                        24 => {
                            let op = *["OpShl", "OpShr", "OpSar"].get(take()? as usize).ok_or_else(bad)?;
                            format!("ShiftCl({op}, {})", gpr(take()?)?)
                        }
                        33 => format!("Alu32Rex(Mov32, {}, {})", gpr(take()?)?, gpr(take()?)?),
                        34 => format!("AdcRR({}, {})", gpr(take()?)?, gpr(take()?)?),
                        35 => format!("SbbRR({}, {})", gpr(take()?)?, gpr(take()?)?),
                        36 => format!("AdcRI8({}, {})", gpr(take()?)?, word(8, take()?)),
                        30 => format!("Not64({})", gpr(take()?)?),
                        tag @ (31 | 32) => {
                            let op = match take()? { 1 => "LogicOr", 4 => "LogicAnd", 6 => "LogicXor", _ => return Err(bad()) };
                            let bits = if tag == 31 { 8 } else { 32 };
                            format!("LogicRI{bits}({op}, {}, {})", gpr(take()?)?, word(bits, take()?))
                        }
                        29 => {
                            let d = gpr(take()?)?;
                            let b = gpr(take()?)?;
                            let i = gpr(take()?)?;
                            let scale = *["Times1", "Times2", "Times4", "Times8"].get(take()? as usize).ok_or_else(bad)?;
                            if matches!(b, "Rbp" | "R13") { return Err(bad()); }
                            format!("Lea({d}, SibPlain(B{b}, {i}, {scale}))")
                        }
                        27 => {
                            let op = *["CountTrailing", "CountLeading", "CountOnes"].get(take()? as usize).ok_or_else(bad)?;
                            format!("BitCount({op}, {}, {})", gpr(take()?)?, gpr(take()?)?)
                        }
                        28 => format!("Cmov({}, {}, {})", CONDITIONS.get(take()? as usize).ok_or_else(bad)?, gpr(take()?)?, gpr(take()?)?),
                        _ => return Err(bad()),
                    };
                    instructions.push(instruction);
                }
                // Spelled by its constructors and not as `[…]`: a list
                // literal resolves its `CollectionLiteral` instance and
                // unifies its element type at every use, which made a
                // certificate's `{p}_at_` stretches cost about twice what
                // their constructors do.
                let list = instructions.iter().rev().fold("Nil".to_string(), |rest, i| format!("Cons({i}, {rest})"));
                format!("{}({list})", if kind == 16 { "Guarded" } else { "Block" })
            }
            1 => format!("Jcc({}, {})", CONDITIONS.get(take()? as usize).ok_or_else(bad)?, take()?),
            2 => format!("Jmp({})", take()?),
            3 => format!("CallTo({})", take()?),
            4 => "Ret".to_string(),
            5 => format!("Spill(StackStore(source := {}, offset := {}))", gpr(take()?)?, word(8, take()?)),
            6 => format!("Reload(StackLoad(destination := {}, offset := {}))", gpr(take()?)?, word(8, take()?)),
            // A frame slot past 16, by a four-byte displacement.
            17 => format!("SpillFar(StackStoreFar(source := {}, offset := {}))", gpr(take()?)?, word(32, take()?)),
            18 => format!("ReloadFar(StackLoadFar(destination := {}, offset := {}))", gpr(take()?)?, word(32, take()?)),
            8 => format!("Load(WordLoad({}, {}))", gpr(take()?)?, gpr(take()?)?),
            9 => format!("Store(WordStore({}, {}))", gpr(take()?)?, gpr(take()?)?),
            10 => format!("LoadByte(ByteLoad({}, {}))", gpr(take()?)?, gpr(take()?)?),
            11 => format!("StoreByte(ByteStore({}, {}))", gpr(take()?)?, gpr(take()?)?),
            12 => "Syscall".to_string(),
            14 => format!("JccShort({}, {})", CONDITIONS.get(take()? as usize).ok_or_else(bad)?, take()?),
            15 => format!("JmpShort({})", take()?),
            // A piece: its length and its bytes, stated as they are. Its
            // measure is a verdict (x86_64_asm), `True` at a literal's
            // bytes, so the literal is the lowering's piece whichever
            // lemma measured that one.
            13 => {
                let len = take()?;
                let mut bytes = Vec::new();
                for _ in 0..len { bytes.push(word(8, take()?)); }
                let list = bytes.iter().rev().fold("Nil".to_string(), |rest, b| format!("Cons({b}, {rest})"));
                format!("Piece({list}, {len}, trivial)")
            }
            _ => return Err("the lowering emitted an item the compiler does not state".into()),
        };
        items.push((name, item));
    }
    Ok(items)
}
