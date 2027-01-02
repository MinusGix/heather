use super::*;

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Type { Bit, Word(u32), Buffer(u32) }

impl Type {
    pub(super) fn written(self) -> String {
        match self {
            Self::Bit => "Native::Ty::bit".into(),
            Self::Word(bits) => format!("Native::Ty::word(Native::Width::w{bits})"),
            Self::Buffer(bits) => format!("Native::Ty::buffer(Native::Width::w{bits})"),
        }
    }
}

/// A parameter in the source, and what a call passes for it. Proofs have nothing.
pub(crate) struct Param {
    pub(super) name: String,
    pub text: String,
    pub passed: Vec<Type>,
    /// Whether this parameter was erased (`Passed::Nothing`, e.g. a proof) rather than passed (`Passed::These`).
    pub(super) erased: bool,
    pub proofs: Proofs,
}

impl Param {
    /// What has to hold at a call.
    pub fn claim(&self) -> String {
        if self.passed.is_empty() { return self.text.clone() }
        let ty = self.text.split_once(": ").map_or(self.text.as_str(), |(_, ty)| ty);
        format!("what is passed for {} is of type {ty}", self.name)
    }
}

/// What stands behind the proofs that a parameter is or has inside. The caller gives none.
pub(crate) enum Proofs {
    /// There are none: whatever is passed is an argument.
    None,
    /// The code tests all that they say.
    Tested,
    /// Nothing, for this reason.
    Assumed(String),
}

/// One direct conjunct in `needs`, in the exact order of its `Pair` chain.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DirectNeed {
    /// A Heather native callee in [`Code::called`].
    Called(usize),
    /// An `extern C fn` foreign entry in [`Code::externs`].
    Foreign(usize),
}

/// An `extern C fn` declaration discovered across loaded user modules.
#[derive(Clone, Debug)]
pub(super) struct ExternCDecl {
    /// Canonical Heather path, e.g. `main::c_add`.
    pub(super) path: String,
    /// Defining module name, e.g. `main`.
    pub(super) module: String,
    /// Enclosing namespace scope prefix (with trailing `::` when non-empty).
    pub(super) scope: String,
    /// External ELF `SHN_UNDEF` C symbol name (function name or `as "sym"`).
    pub(super) symbol: String,
    /// Normalized source signature (without trailing `;`).
    pub(super) signature: String,
    /// Return type source text from the AST.
    pub(super) ret_ty: String,
    /// Per-parameter inner type source texts (with `&mut` stripped).
    pub(super) param_tys: Vec<String>,
    /// Whether the declaration is public (visible to `Proof`).
    pub(super) public: bool,
    /// Deterministic routine number matching `Reader::named(id, "")`.
    pub(super) number: u64,
    /// Source parameter indices declared with `&mut` (0-based).
    pub(super) mut_param_indices: Vec<usize>,
}

/// A function that other files can call, with its place in the code.
pub(crate) struct Compiled<'a> {
    pub(super) name: &'a str,
    /// What a question has to define before it, if it isn't in the source as it is compiled.
    pub(super) before: String,
    /// And after it, if a build needs more about it.
    pub(super) after: String,
    /// Its whole name, such as `main::sum`.
    pub(super) path: String,
    /// The first line of its source.
    pub(super) signature: String,
    pub params: Vec<Param>,
    /// The ways to return, each with the constructor's name if there are several.
    pub ways: Vec<(String, Vec<Type>)>,
    /// The number of its routine, which is the same for all native code of this function.
    pub(super) number: Option<u64>,
    /// What the reader says about its loops.
    pub(super) remarks: Vec<String>,
    /// Whether `by read` produced `NativeOn` / `GuardOn` (transitively calls an `extern C fn`).
    pub(super) is_on: bool,
    /// The native code that it calls itself, by its place in [`Code::called`].
    pub(super) calls: Vec<usize>,
    /// Exact ordered conjuncts of `needs` (`LinkedCode`, `LinkedCodeOn`, `HasForeign`).
    pub(super) direct_needs: Vec<DirectNeed>,
    pub(super) guard: Option<Guard>,
    /// Which of the routines for buffers tests its own, if they can be mixed up.
    pub(super) separate: Option<usize>,
    pub(super) answer: Answer,
}

/// The tests of a function's preconditions: which ones there are, the native code that they
/// call, and their routine number.
pub(super) struct Guard { pub(super) tested: Vec<bool>, pub(super) calls: Vec<usize>, pub(super) number: Option<u64> }

/// What the compiler says about a function.
#[derive(Default)]
pub(super) struct Answer {
    /// The buffers that it changes. The first one has the number `FIRST_OWN`.
    pub(super) wrote: Vec<u8>,
    /// The words of stack that the functions that it calls and the tests need, if that is
    /// always the same.
    pub(super) below: Option<u64>,
    /// One bit per source parameter from `GuardCode.tested`, and one per passed parameter from `GuardCode.open`.
    pub(super) tested: Vec<bool>,
    pub(super) open: Vec<bool>,
}

const RESERVED: &str = "auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while bool true false alignas alignof asm and or not xor bitand bitor catch class compl constexpr delete explicit export final friend mutable namespace new noexcept nullptr operator private protected public template this throw try typename using virtual main";

pub(in crate::build) fn valid(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Why a function can't have this name in C.
pub(in crate::build) fn bad_name(name: &str) -> Option<&'static str> {
    let taken = RESERVED.split_whitespace().any(|word| word == name) || name.starts_with('_') || name.ends_with("_t");
    if !valid(name) { Some("C names have only letters, digits and `_`. Rename the function") }
    else if taken { Some("C has another meaning for this name. Rename the function") } else { None }
}

/// A name that C allows, and that isn't among `taken` (used to label buffer/bit notes in CLI stdout).
fn c_name(name: &str, i: usize, taken: &mut Vec<String>) -> String {
    let plain = valid(name) && name != "_";
    let mut out = if plain { name.to_owned() } else { format!("x{i}") };
    while taken.contains(&out) || RESERVED.split_whitespace().any(|word| word == out) { out.push('_') }
    taken.push(out.clone());
    out
}

impl Compiled<'_> {
    /// The names of the values that the routine takes, as a list in Heather.
    pub(super) fn value_names(&self) -> String {
        let all = self.params.iter().flat_map(|p| (0..p.passed.len()).map(move |i| if p.passed.len() == 1 { p.name.clone() } else { format!("{}.{}", p.name, i + 1) }));
        format!("[{}]", all.map(|name| short_literal(&name)).collect::<Vec<_>>().join(", "))
    }

    pub(super) fn part(&self) -> String {
        if self.is_on {
            format!("Native::part_on({}::native)", self.name)
        } else {
            format!("Native::part({}::native)", self.name)
        }
    }

    /// The function as other files can call it, once it is compiled.
    pub(super) fn exported(&self) -> String {
        let asks = if self.guard.is_some() { format!("Some({}::tests.name)", self.name) } else { "None".into() };
        format!("Native::Export::mk(b\"{0}\", {0}::native.routine, {1}, {asks})", self.name, self.separate.map_or("None".into(), |k| format!("Some({k})")))
    }

    /// Preconditions tested at each call and assumptions about the caller, for CLI stdout.
    /// Untested preconditions include the author-facing reason why no test was generated.
    pub(super) fn report_notes(&self) -> [Vec<String>; 2] {
        let mut taken = Vec::new();
        let (mut buffers, mut changed, mut assumed) = (Vec::new(), Vec::new(), Vec::new());
        for (i, p) in self.params.iter().enumerate() {
            for (j, t) in p.passed.iter().enumerate() {
                let own = if p.passed.len() == 1 { p.name.clone() } else { format!("{}_{j}", p.name) };
                let name = c_name(&own, i, &mut taken);
                match t {
                    Type::Bit => assumed.push(format!("{name} is 0 or 1")),
                    Type::Word(_) => {}
                    Type::Buffer(_) => {
                        let writes = self.answer.wrote.contains(&(buffers.len() as u8 + FIRST_OWN));
                        let length = c_name(&format!("{name}_length"), i, &mut taken);
                        assumed.push(format!("{name} points to {length} items that can be read{}, or {length} is 0", if writes { " and written" } else { "" }));
                        if writes { changed.push(name.clone()) }
                        buffers.push(name);
                    }
                }
            }
        }
        let mut tested: Vec<_> = self.params.iter().filter(|p| matches!(p.proofs, Proofs::Tested)).map(Param::claim).collect();
        assumed.extend(self.params.iter().filter_map(|p| match &p.proofs {
            Proofs::Assumed(why) => Some(format!("{} (not tested: {why})", p.claim())),
            _ => None,
        }));
        for (i, name) in changed.iter().enumerate() {
            let others: Vec<_> = buffers.iter().filter(|b| !changed[..=i].contains(b)).cloned().collect();
            if !others.is_empty() { tested.push(format!("{name} has no byte in common with {}", others.join(" or "))) }
        }
        [tested, assumed]
    }
}

/// What a build should do besides code: keep the proof, emit Rust bindings, emit the system
/// contract or embedded ELF notes, pack a `.a` archive, import external symbols via `--extern`,
/// say what the optimizer did, and leave out the rule of a name, to see what it brings.
#[derive(Clone, Copy, Default)]
pub(crate) struct Wishes<'a> {
    pub keep_proof: bool,
    pub want_rust: bool,
    pub want_contract: bool,
    pub want_note: bool,
    pub archive_member: Option<&'a str>,
    pub externs: &'a [ExternSpec<'a>],
    pub report: bool,
    pub without: Option<&'a str>,
}

impl Wishes<'_> {
    /// What to ask for an object file with these functions.
    pub(super) fn questions(self, roots: &files::Roots, exports: &[Export<'_>], choice: &Choice) -> Result<Questions, String> {
        let mut library: Vec<&[&str]> = OBJECT.to_vec();
        if self.want_contract || self.want_note { library.push(OBJECT_CONTRACT); }
        if self.want_note { library.push(NOTE); }
        if self.archive_member.is_some() { library.extend(ARCHIVE); }
        if !self.externs.is_empty() { library.push(COMPOSE); }
        if self.report { library.push(REPORT); }
        Questions::new(roots, exports, self.externs, self.keep_proof, &library, self.without, choice, true)
    }
}

/// What the optimizer may use, without the rule of this name.
pub(super) fn rules(without: Option<&str>) -> String {
    let (but, all) = match without {
        Some(name) => (format!(" but `{name}`"), format!("Native::Optimize::rules_without({}, by rules)", short_literal(name))),
        None => (String::new(), "by rules".into()),
    };
    format!("    // What the optimizer may use: every `rule theorem` in scope{but}.\n    fn rules → Native::Optimize::Rules {{ {all} }}\n")
}

/// `first_own` in `lib/native/outside.hthr`: the number of a routine's first buffer.
pub(super) const FIRST_OWN: u8 = 7;

/// Stands for the number of a `main` that is asked about, which is no constant of a module.
pub(super) const MAIN: u32 = u32::MAX;

/// Registered native code, by the number and the name of its constant, with what it calls.
pub(super) struct Called {
    pub(super) id: u32,
    pub(super) name: String,
    /// The function that it is the code of.
    pub(super) of: String,
    pub(super) number: Option<u64>,
    pub(super) is_on: bool,
    pub(super) calls: Vec<usize>,
    pub(super) direct_needs: Vec<DirectNeed>,
    /// Whether it calls a routine that the compiler doesn't make. That is no part of the program.
    pub(super) leaves: bool,
    /// Whether it calls the routine through its second entrance (lib/native/entrance.hthr).
    pub(super) enters: bool,
}

impl Called {
    pub(super) fn part(&self) -> String {
        if self.is_on {
            format!("Native::part_on({})", self.name)
        } else {
            format!("Native::part({})", self.name)
        }
    }
}

/// The function that a report is about, and the names of its parameters, for the compiler and
/// from the source.
pub(super) struct About<'a> { pub(super) path: &'a str, pub(super) part: &'a str, pub(super) names: &'a str, pub(super) params: &'a [&'a str] }

/// Relocation kind emitted into `.rela.text`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RelaKind { Pc32, Plt32 }

/// One `.rela.text` relocation entry belonging to a [`Routine`].
#[derive(Clone, Copy)]
pub(super) struct RelaEntry {
    pub(super) offset: usize,
    pub(super) kind: RelaKind,
    pub(super) symbol: u32,
    pub(super) addend: u64,
}

/// A resolved `--extern <fn>[=<sym>]` declaration discovered from the loaded modules.
#[derive(Clone, Debug)]
pub(super) struct ResolvedExtern {
    /// Canonical Heather path, e.g. `callee::add_scaled`.
    pub(super) path: String,
    /// Defining module name, e.g. `callee`.
    pub(super) module: String,
    /// Whether declared as `fn f() → T` (takes unit brackets).
    pub(super) called: bool,
    /// External ELF `SHN_UNDEF` `STB_GLOBAL` symbol name.
    pub(super) symbol: String,
    /// Original CLI spelling (for diagnostics).
    pub(super) requested: String,
}

/// One synthesized `GuardCode` routine validating a refined return struct or enum way payload.
#[derive(Clone)]
pub(super) struct ForeignRetGuard {
    /// Synthesized declaration prefix in `Proof`, e.g. `ext_ret_0` or `ext_way_0_1`.
    pub(super) prefix: String,
    /// Heather source declarations (`fn {prefix} ...`, `fn {prefix}::native ...`, `fn {prefix}::guard ...`).
    pub(super) decls: String,
    /// Native code callees referenced by `{prefix}::guard`.
    pub(super) calls: Vec<usize>,
    /// Routine expression passed to `Native::ForeignWrap`: `Native::guard_of({prefix}::guard.name, {prefix}::native.routine)`.
    pub(super) routine_expr: String,
}

/// Local `.text` `Native::ForeignWrap` specification for one imported `extern C fn`.
#[derive(Clone, Default)]
pub(super) struct ForeignWrapSpec {
    pub(super) c_ret_words: usize,
    pub(super) check_rax_bit: bool,
    pub(super) tag_bound: Option<usize>,
    pub(super) check_rdx_bit: bool,
    pub(super) bit_rdx_ways: Vec<usize>,
    pub(super) ret_guard: Option<ForeignRetGuard>,
    pub(super) way_guards: Vec<(usize, ForeignRetGuard)>,
    pub(super) mut_bufs: Vec<usize>,
}

impl ForeignWrapSpec {
    pub(super) fn needed(&self) -> bool {
        self.check_rax_bit
            || self.tag_bound.is_some()
            || self.check_rdx_bit
            || !self.bit_rdx_ways.is_empty()
            || self.ret_guard.is_some()
            || !self.way_guards.is_empty()
            || !self.mut_bufs.is_empty()
    }

    pub(super) fn ret_guards(&self) -> impl Iterator<Item = &ForeignRetGuard> {
        self.ret_guard.iter().chain(self.way_guards.iter().map(|(_, g)| g))
    }

    pub(super) fn written(&self, routine_expr: &str) -> String {
        let tag_bound = self.tag_bound.map_or("None".into(), |k| format!("Some({k})"));
        let ret_guard = self.ret_guard.as_ref().map_or("None".into(), |g| format!("Some({})", g.routine_expr));
        let way_guards: Vec<String> = self.way_guards.iter().map(|(k, g)| format!("({k}, {})", g.routine_expr)).collect();
        format!(
            "Native::ForeignWrap::mk({routine_expr}, {}, {}, {tag_bound}, {}, {:?}, {ret_guard}, [{}], {:?})",
            self.c_ret_words,
            self.check_rax_bit,
            self.check_rdx_bit,
            self.bit_rdx_ways,
            way_guards.join(", "),
            self.mut_bufs,
        )
    }
}

/// Origin of an external symbol imported by an object file.
pub(super) enum ExternKind {
    /// A Heather function imported via `--extern <fn>[=<sym>]`.
    Heather {
        /// Expression passed to `Native(...)` (with `()` if `called`).
        term: String,
        /// Expression defining `extern_i::native` (registered constant name or `"by read"`).
        native_expr: String,
        calls: Vec<usize>,
        open_len: usize,
    },
    /// An `extern C fn` axiom whose `ForeignSpec` is in `{owner_expr}.foreigns[spec_idx]`.
    C {
        owner_expr: String,
        spec_idx: usize,
        /// Position inside `Proof::foreigns`.
        foreign_idx: usize,
        /// Normalized source signature (for CLI/header/Rust/contract assumption reporting).
        signature: String,
        /// Parameter ABI types from `HasForeign`'s `Routine`.
        params: Vec<Type>,
        /// Return ABI ways from `HasForeign`'s `Routine`.
        ways: Vec<Vec<Type>>,
        /// Optional local `.text` wrapper stub specification (post-call return checks / `&mut` buffers).
        wrap: Option<Box<ForeignWrapSpec>>,
        /// Human-readable post-call return checks enforced at runtime (`ud2` on violation).
        return_checks: Vec<String>,
        /// Human-readable return refinements that could not be runtime-tested.
        untested_returns: Vec<String>,
    },
}

/// A validated external routine imported by an object file (`--extern` Heather or `extern C fn`).
pub(super) struct ExternInfo {
    pub(super) index: usize,
    pub(super) symbol: String,
    pub(super) path: String,
    pub(super) number: Option<u64>,
    pub(super) kind: ExternKind,
    pub(super) wrote: Vec<u8>,
    pub(super) back: Vec<Option<Vec<Maybe>>>,
}

impl ExternInfo {
    pub(super) fn is_c(&self) -> bool { matches!(self.kind, ExternKind::C { .. }) }

    pub(super) fn wrap(&self) -> Option<&ForeignWrapSpec> {
        match &self.kind {
            ExternKind::C { wrap, .. } => wrap.as_deref(),
            ExternKind::Heather { .. } => None,
        }
    }

    pub(super) fn routine_expr(&self) -> String {
        match self.kind {
            ExternKind::Heather { .. } => format!("extern_{}::native.routine", self.index),
            ExternKind::C { foreign_idx, .. } => format!("Native::ForeignSpec::at(foreigns, {foreign_idx}).routine"),
        }
    }

    pub(super) fn part(&self) -> Option<String> {
        match self.kind {
            ExternKind::Heather { .. } => Some(format!("Native::part(extern_{}::native)", self.index)),
            ExternKind::C { .. } => None,
        }
    }

    pub(super) fn all_open_proof(open_len: usize) -> String {
        format!("{}(){}", "(Refl(), λ _ => ".repeat(open_len), ")".repeat(open_len))
    }

    pub(super) fn written(&self) -> String {
        let one = |b: &Maybe| format!("Native::Maybe::mk({:?}, {:?})", b.near, b.twins);
        let back: Vec<_> = self.back.iter().map(|way| way.as_ref().map_or("None".into(), |all| format!("Some([{}])", all.iter().map(one).collect::<Vec<_>>().join(", ")))).collect();
        let routine_expr = self.routine_expr();
        format!("Native::Extern::mk({}, {routine_expr}, {:?}, [{}])", short_literal(&self.symbol), self.wrote, back.join(", "))
    }

    /// Declarations placed in `Proof` for this external routine.
    pub(super) fn native_decls(&self) -> String {
        match &self.kind {
            ExternKind::Heather { term, native_expr, open_len, .. } => {
                let i = self.index;
                format!(
                    "    // External routine `{}` (ELF symbol `{}`).\n    fn extern_{i}::native → Native({term}) {{ {native_expr} }}\n\n    fn extern_{i}::guard → Guard(extern_{i}::native) {{ by read }}\n\n    theorem extern_{i}::all_open: Native::AllOpen(extern_{i}::native.how)(extern_{i}::guard.open) {{ {} }}\n\n",
                    self.path, self.symbol, Self::all_open_proof(*open_len),
                )
            }
            ExternKind::C { wrap: Some(w), .. } => {
                w.ret_guards().map(|g| g.decls.as_str()).collect()
            }
            ExternKind::C { wrap: None, .. } => String::new(),
        }
    }
}

/// A routine, with its code as soon as the compiler has made it.
#[derive(Default)]
pub(super) struct Routine {
    /// What a debugger shows.
    pub(super) name: String,
    /// How Heather writes it.
    pub(super) part: String,
    /// What it is, for someone who reads the proof.
    pub(super) about: String,
    pub(super) number: Option<u64>,
    /// The native code that it calls, by its place in [`Code::called`].
    pub(super) calls: Vec<usize>,
    /// The export that needs it first, and what its refusal says before the reason.
    pub(super) of: usize,
    pub(super) trouble: &'static str,
    /// Whether it has to see the tables of the whole program, and not only its own.
    pub(super) whole: bool,
    /// Whether it only tests something for another one.
    pub(super) guard: bool,
    /// What the kernel needed to compile it, of [`STEPS`].
    pub(super) steps: u64,
    /// Where it starts, and how many bytes before that are left out, so that no short loop is in two lines of 64 bytes.
    pub(super) start: usize,
    pub(super) unused: usize,
    pub(super) good_starts: Vec<u8>,
    /// The buffers that it changes, and for each way to return the ones that come back, if it
    /// ever returns this way.
    pub(super) wrote: Vec<u8>,
    pub(super) back: Vec<Option<Vec<Maybe>>>,
    /// The pairs of buffers that callers may not mix up, and how many words their test takes.
    pub(super) pairs: Vec<u8>,
    /// The words of stack for itself.
    pub(super) slots: u64,
    /// The routines that it calls and that the compiler doesn't make, and where the code says how
    /// far something outside of it is. See [`Code::link`].
    pub(super) leaves: Vec<u8>,
    pub(super) tables: Vec<Vec<u8>>,
    pub(super) references: Vec<usize>,
    /// `.rela.text` relocations (`R_X86_64_PC32` for `.rodata` and `R_X86_64_PLT32` for externs).
    pub(super) relas: Vec<RelaEntry>,
    pub(super) code: Vec<u8>,
    /// Whether the compiler is done with it.
    pub(super) made: bool,
}

/// Where a routine is while it is compiled by itself (`Native::alone`), and where the first one that it
/// calls is. The next one is `APART` further.
pub(super) const ALONE: u32 = 1 << 29;
pub(super) const CALLED: u32 = 1 << 28;
pub(super) const APART: u32 = 16;

/// What is known of a buffer that comes back: it is one of the first ones, and can have bytes
/// in common with the second ones.
pub(super) struct Maybe { pub(super) near: Vec<u8>, pub(super) twins: Vec<u8> }

pub(super) const CALLS: &str = "it calls a function without machine code: ";

/// All that goes in one file.
#[derive(Default)]
pub(super) struct Code {
    pub(super) called: Vec<Called>,
    /// The parts after lowering file channels, indexed like the original calls.
    pub(super) file_parts: Vec<String>,
    /// External routines imported via `--extern` or `extern C fn` (emitted as `SHN_UNDEF` symbols).
    pub(super) externs: Vec<ExternInfo>,
    /// The tables of constants that they use (in `.rodata`, referenced via `R_X86_64_PC32` relocations).
    pub(super) tables: Vec<u8>,
    /// At the start of `.text`: the routines whose code the compiler doesn't make, such as `copy`, by
    /// their number, and how long each is.
    pub(super) given: Vec<(u8, usize)>,
    /// Then the size of all entrances.
    pub(super) entrances: usize,
    /// Each one once, in the order of the file.
    pub(super) routines: Vec<Routine>,
}

impl Code {
    pub(super) fn part_at(&self, c: usize) -> String {
        self.file_parts.get(c).cloned().unwrap_or_else(|| self.called[c].part())
    }

    pub(super) fn is_extern_number(&self, number: Option<u64>) -> bool {
        number.is_some() && self.externs.iter().any(|e| e.number == number)
    }

    pub(super) fn has_c_externs(&self) -> bool {
        self.externs.iter().any(ExternInfo::is_c)
    }

    pub(super) fn has_wraps(&self) -> bool {
        self.externs.iter().any(|e| e.wrap().is_some())
    }

    pub(super) fn wrap_indices(&self) -> Vec<usize> {
        self.externs.iter().filter(|e| e.wrap().is_some()).map(|e| e.index).collect()
    }

    pub(super) fn foreigns_def(&self) -> String {
        let mut specs: Vec<(usize, String)> = self.externs.iter().filter_map(|e| match &e.kind {
            ExternKind::C { owner_expr, spec_idx, foreign_idx, .. } => {
                Some((*foreign_idx, format!("Native::ForeignSpec::at({owner_expr}.foreigns, {spec_idx})")))
            }
            ExternKind::Heather { .. } => None,
        }).collect();
        if specs.is_empty() { return String::new() }
        specs.sort_by_key(|(idx, _)| *idx);
        let items: Vec<String> = specs.into_iter().map(|(_, s)| s).collect();
        format!(
            "    // Foreign specifications for imported `extern C fn` axioms.\n    fn foreigns → List<Native::ForeignSpec> {{ [{}] }}\n\n    fn foreign_env → Native::ForeignEnv {{ Native::ForeignEnv::of_list(foreigns) }}\n\n    fn foreign → Native::Foreign {{ foreign_env.fe }}\n\n",
            items.join(", "),
        )
    }

    pub(super) fn externs_def(&self) -> String {
        let items: Vec<_> = self.externs.iter().map(ExternInfo::written).collect();
        format!("    // External routines imported via `SHN_UNDEF` + `R_X86_64_PLT32`.\n    fn externs → List<Native::Extern> {{ [{}] }}\n\n", items.join(", "))
    }

    pub(super) fn wraps_def(&self) -> String {
        let items: Vec<String> = self.externs.iter().filter_map(|e| {
            let w = e.wrap()?;
            Some(w.written(&e.routine_expr()))
        }).collect();
        if items.is_empty() { return String::new() }
        format!("    // Local `.text` C-FFI wrapper stubs (post-call return checks and `&mut` buffer preservation).\n    fn wraps → List<Native::ForeignWrap> {{ [{}] }}\n\n", items.join(", "))
    }

    pub(super) fn foreign_docs_def(&self) -> String {
        let mut docs: Vec<(usize, String)> = self.externs.iter().filter_map(|e| {
            let ExternKind::C { foreign_idx, signature, return_checks, untested_returns, .. } = &e.kind else { return None };
            let mutates = !e.wrote.is_empty();
            let chks: Vec<String> = return_checks.iter().map(|s| text_literal(s)).collect();
            let unts: Vec<String> = untested_returns.iter().map(|s| text_literal(s)).collect();
            Some((
                *foreign_idx,
                format!(
                    "Native::Header::ForeignDoc::mk({}, {}, {}, {mutates}, [{}], [{}])",
                    short_literal(&e.symbol),
                    short_literal(&e.path),
                    text_literal(signature),
                    chks.join(", "),
                    unts.join(", "),
                ),
            ))
        }).collect();
        if docs.is_empty() { return String::new() }
        docs.sort_by_key(|(idx, _)| *idx);
        let items: Vec<String> = docs.into_iter().map(|(_, s)| s).collect();
        format!(
            "    // External C assumption metadata surfaced in headers, Rust bindings, and contracts.\n    fn foreign_docs → List<Native::Header::ForeignDoc> {{ [{}] }}\n\n",
            items.join(", "),
        )
    }

    pub(super) fn foreign_report_notes(&self) -> [String; 2] {
        let mut c_exts: Vec<(usize, &ExternInfo)> = self.externs.iter().filter_map(|e| match &e.kind {
            ExternKind::C { foreign_idx, .. } => Some((*foreign_idx, e)),
            ExternKind::Heather { .. } => None,
        }).collect();
        c_exts.sort_by_key(|(idx, _)| *idx);
        let (mut tested, mut assumed) = (String::new(), String::new());
        for (_, e) in c_exts {
            let ExternKind::C { signature, return_checks, untested_returns, .. } = &e.kind else { continue };
            if !return_checks.is_empty() {
                tested += &format!("\n  {} (`{}`): {}", e.symbol, e.path, return_checks.join("; "));
            }
            let mut parts: Vec<String> = vec![
                "obeys System V AMD64 ABI, terminates, leaves caller memory untouched outside its `&mut` buffers, and satisfies its Heather axiom".into(),
            ];
            if !e.wrote.is_empty() {
                parts.push("mutates `&mut` buffer(s) in place preserving length".into());
            }
            parts.extend(untested_returns.iter().cloned());
            assumed += &format!("\n  {} (`{signature}`): {}", e.symbol, parts.join("; "));
        }
        [tested, assumed]
    }
}

pub(super) fn refusal(export: &Export<'_>, why: &str) -> io::Error { io::Error::other((export.refuse)(&format!("cannot compile {}: {why}", export.name))) }

/// A function in the compiler's language, and the tests of its preconditions.
pub(super) fn natives(f: &Compiled<'_>, code: &Code) -> String {
    let Compiled { name, before, after, path, signature, is_on, .. } = f;
    let tests = if f.guard.is_some() {
        let guard_ty = if *is_on { "GuardOn" } else { "Guard" };
        format!("    fn {name}::tests → {guard_ty}({name}::native) {{ by read }}\n\n")
    } else {
        String::new()
    };
    // What calls `main` for a program was written for it, and takes something.
    let path = if before.is_empty() { asked(path, signature) } else { path.clone() };
    let head = if *is_on {
        format!("{before}    // `{path}` in the compiler's language (with foreign calls).\n    fn {name}::native → NativeOn({path}) {{ {} }}\n\n", code.native(f))
    } else {
        native_of(name, before, &path, code.native(f))
    };
    head + after + &tests
}

/// Whether a function is declared as `fn seven() → u8`, so that `seven()` is what it gives. `fn seven → u8` is
/// a value, and with parameters it is the function itself that is meant.
pub(super) fn takes_brackets(source: &str) -> bool { source.split(['→', '{']).next().unwrap_or_default().split("->").next().unwrap_or_default().trim_end().ends_with("()") }

/// How the reader is asked about a function.
pub(super) fn asked(path: &str, signature: &str) -> String { if takes_brackets(signature) { format!("{path}()") } else { path.to_owned() } }

pub(super) fn native_of(name: &str, before: &str, path: &str, by: &str) -> String { format!("{before}    // `{path}` in the compiler's language.\n    fn {name}::native → Native({path}) {{ {by} }}\n\n") }

impl Routine {
    /// What others have to know of it, as the proof writes it.
    pub(super) fn facts(&self) -> String {
        let one = |b: &Maybe| format!("Native::Maybe::mk({:?}, {:?})", b.near, b.twins);
        let back: Vec<_> = self.back.iter().map(|way| way.as_ref().map_or("None".into(), |all| format!("Some([{}])", all.iter().map(one).collect::<Vec<_>>().join(", ")))).collect();
        format!("Native::Facts::mk({:?}, [{}], {})", self.wrote, back.join(", "), self.slots)
    }
    /// The whole routine, as the proof writes it.
    pub(super) fn written(&self, code: &str) -> String { self.written_at(code, self.unused, self.start) }
    pub(super) fn written_at(&self, code: &str, unused: usize, start: usize) -> String {
        let relas = if code == "Nil" || self.relas.is_empty() {
            "Nil".into()
        } else {
            format!("[{}]", self.relas.iter().map(|r| {
                let kind = match r.kind {
                    RelaKind::Pc32 => "Elf::RelaKind::pc32",
                    RelaKind::Plt32 => "Elf::RelaKind::plt32",
                };
                format!("Elf::Rela::mk({}, {}, {kind}, {})", r.offset, r.symbol, r.addend)
            }).collect::<Vec<_>>().join(", "))
        };
        format!("Native::Placed::mk({}, {}, {}, {unused}, {start}, {}, {code}, {relas})", short_literal(&self.name), self.part, self.guard, self.facts())
    }

    /// Take apart what `Native::outcome` says after the first byte.
    pub(super) fn fill(&mut self, mut bytes: &[u8]) -> Option<()> {
        self.wrote = listed(&mut bytes)?;
        self.back = (0..byte(&mut bytes)?).map(|_| {
            if byte(&mut bytes)? == 0 { return Some(None) }
            (0..byte(&mut bytes)?).map(|_| Some(Maybe { near: listed(&mut bytes)?, twins: listed(&mut bytes)? })).collect::<Option<_>>().map(Some)
        }).collect::<Option<_>>()?;
        self.pairs = listed(&mut bytes)?;
        self.slots = number_in(&mut bytes)?;
        self.good_starts = listed(&mut bytes)?;
        self.leaves = listed(&mut bytes)?;
        self.tables = (0..four_in(&mut bytes)?).map(|_| { let n = four_in(&mut bytes)?; Some(bytes.split_off(..n)?.to_vec()) }).collect::<Option<_>>()?;
        self.references = (0..four_in(&mut bytes)?).map(|_| four_in(&mut bytes)).collect::<Option<_>>()?;
        self.relas = (0..four_in(&mut bytes)?).map(|_| Some(RelaEntry {
            offset: four_in(&mut bytes)?,
            kind: RelaKind::Pc32,
            symbol: 2,
            addend: number_in(&mut bytes)?,
        })).collect::<Option<_>>()?;
        self.code = bytes.to_vec();
        self.made = true;
        Some(())
    }

    /// Take apart what `Native::outcome_ext` says after the first byte.
    pub(super) fn fill_ext(&mut self, mut bytes: &[u8]) -> Option<()> {
        self.wrote = listed(&mut bytes)?;
        self.back = (0..byte(&mut bytes)?).map(|_| {
            if byte(&mut bytes)? == 0 { return Some(None) }
            (0..byte(&mut bytes)?).map(|_| Some(Maybe { near: listed(&mut bytes)?, twins: listed(&mut bytes)? })).collect::<Option<_>>().map(Some)
        }).collect::<Option<_>>()?;
        self.pairs = listed(&mut bytes)?;
        self.slots = number_in(&mut bytes)?;
        self.good_starts = listed(&mut bytes)?;
        self.leaves = listed(&mut bytes)?;
        self.tables = (0..four_in(&mut bytes)?).map(|_| { let n = four_in(&mut bytes)?; Some(bytes.split_off(..n)?.to_vec()) }).collect::<Option<_>>()?;
        self.references = (0..four_in(&mut bytes)?).map(|_| four_in(&mut bytes)).collect::<Option<_>>()?;
        self.relas = (0..four_in(&mut bytes)?).map(|_| {
            let offset = four_in(&mut bytes)?;
            let kind = match byte(&mut bytes)? {
                0 => RelaKind::Pc32,
                1 => RelaKind::Plt32,
                _ => return None,
            };
            let symbol = four_in(&mut bytes)? as u32;
            let addend = number_in(&mut bytes)?;
            Some(RelaEntry { offset, kind, symbol, addend })
        }).collect::<Option<_>>()?;
        self.code = bytes.to_vec();
        self.made = true;
        Some(())
    }
}

pub(super) fn byte(bytes: &mut &[u8]) -> Option<u8> { bytes.split_off_first().copied() }

pub(super) fn listed(bytes: &mut &[u8]) -> Option<Vec<u8>> {
    let n = byte(bytes)?;
    Some(bytes.split_off(..n as usize)?.to_vec())
}

/// `bytes_until` of `native::machine::starts`: how many bytes to leave out so that a routine starts at one of these places in a line of 64.
pub(super) fn bytes_until(good: &[u8], at: usize) -> usize { (0..64).find(|n| good.contains(&((at + n) as u8 % 64))).unwrap_or(0) }

pub(super) fn four_in(bytes: &mut &[u8]) -> Option<usize> { Some(u32::from_le_bytes(bytes.split_off(..4)?.try_into().ok()?) as usize) }
pub(super) fn number_in(bytes: &mut &[u8]) -> Option<u64> { Some(u64::from_le_bytes(bytes.split_off(..8)?.try_into().ok()?)) }

/// The routine of a function, whichever native code it was made from.
pub(super) fn find<'a>(routines: &'a [Routine], part: &str, number: Option<u64>) -> Option<&'a Routine> {
    routines.iter().find(|r| r.part == part || number.is_some() && r.number == number)
}

