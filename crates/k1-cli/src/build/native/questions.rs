use super::*;

/// What the kernel is asked about: the files of some functions, and the
/// compiler in the library.
pub(super) struct Questions {
    pub(super) files: Vec<files::Source>,
    /// Number of base (non-virtual) files at the prefix of `files`.
    base_count: usize,
    /// Imports of `QUESTIONS` before any chosen routine units are appended.
    base_imports: Vec<String>,
    /// Whether `native::guard::{ Guard }` is imported in `QUESTIONS`.
    guards: bool,
    /// Whether object-file `extern C fn` axioms are permitted in this build.
    allow_extern_c: bool,
    /// `extern C fn` declarations discovered across loaded user modules.
    pub(super) extern_c_decls: Vec<ExternCDecl>,
    /// Concrete function paths discovered by the upfront probe to transitively call `extern C fn`.
    pub(super) extern_c_callers: RefCell<HashSet<String>>,
    /// The module of each function.
    pub(super) modules: Vec<String>,
    /// The modules that got a name here, and what their files are called.
    pub(super) unnamed: Vec<(String, String)>,
    /// The imports that a question starts with.
    pub(super) head: String,
    /// What each question and the proof declare first, once it is known: the functions in the compiler's language.
    pub(super) natives: RefCell<String>,
    /// The rules that the optimizer may use.
    pub(super) rules: String,
    /// What the compiler is made of, with what these import.
    pub(super) compiler: Vec<String>,
    /// The whole names of what is compiled.
    pub(super) exports: Vec<String>,
    /// External routines imported via `--extern <fn>[=<sym>]`.
    pub(super) externs: Vec<ResolvedExtern>,
    /// The functions that this build made routines, which are in a module of their own.
    pub(super) choice: Choice,
    /// Whether all files are right.
    pub(super) opened: Cell<bool>,
    /// Why there is no code, if another routine could help.
    pub(super) stuck: RefCell<Option<Stuck>>,
    /// The generic functions of the program, with the types that they are called with.
    pub(super) given: RefCell<BTreeSet<String>>,
    /// Whether this program gets a memory. See [Self::better].
    pub(super) has_memory: Cell<bool>,
    /// Whether `main` can be a routine that the start of the program calls. A list of arguments can't be passed.
    pub(super) main_fits: Cell<bool>,
}

/// Whether a module can be named in an `import`. A file called `by` or `a b` can't.
pub(super) fn importable(name: &str) -> bool { name.split("::").all(valid) && parse_file(&format!("import {name};")).errors.is_empty() }

/// Discover all `extern C fn` declarations across loaded non-compiler modules.
fn discover_extern_cs(files: &[files::Source]) -> Vec<ExternCDecl> {
    fn collect(file: &files::Source, ast: &Ast<'_>, ids: &[DeclId], scope: &str, out: &mut Vec<ExternCDecl>) {
        for &id in ids {
            match &ast[id].kind.item {
                Item::Namespace(n, inner) => collect(file, ast, inner, &format!("{scope}{}::", ast[n.kind]), out),
                Item::Mutual(inner) => collect(file, ast, inner, scope, out),
                Item::Axiom(h, _) => {
                    let Some((abi, sym)) = ast.extern_fn(id) else { continue };
                    if ast[abi.kind] != "C" { continue }
                    let qualifier: String = heather_elab_v2_arena::Module::qualifier(ast, id)
                        .iter()
                        .map(|n| format!("{}::", ast[n.kind]))
                        .collect();
                    let name = ast[h.name.kind];
                    let path = format!("{}::{scope}{qualifier}{name}", file.name);
                    let symbol = match sym {
                        Some(s) => heather_syntax_v2::extern_symbol_str(ast[s.kind]).unwrap_or(name).to_owned(),
                        None => name.to_owned(),
                    };
                    let digest_bytes = digest(path.as_bytes());
                    let number = u64::from_be_bytes(digest_bytes[..8].try_into().unwrap());
                    out.push(ExternCDecl { path, symbol, number });
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    for file in files.iter().filter(|f| routines::splittable_module(&f.name)) {
        if !file.text.contains("extern") { continue }
        let ast = parse_file(&file.text);
        collect(file, &ast, &ast.roots, "", &mut out);
    }
    out
}

/// Resolve each `--extern <fn>[=<sym>]` against the non-compiler modules loaded in `files`.
fn resolve_externs(files: &[files::Source], exports: &[String], specs: &[ExternSpec<'_>]) -> Result<Vec<ResolvedExtern>, String> {
    if specs.is_empty() { return Ok(vec![]) }
    let mut all_fns: Vec<(String, String, bool, bool)> = Vec::new();
    for file in files.iter().filter(|f| routines::splittable_module(&f.name)) {
        let ast = parse_file(&file.text);
        for (name, id) in functions(&ast) {
            let full = format!("{}::{name}", file.name);
            let generic = matches!(&ast[id].kind.item, Item::Fn(h, ..) if h.params.iter().any(|p| p.kind.generic));
            let (sig, _) = source_of(&file.text, &ast, id);
            all_fns.push((full, file.name.clone(), takes_brackets(&sig), generic));
        }
    }
    let mut resolved = Vec::with_capacity(specs.len());
    let mut seen_paths: HashSet<String> = HashSet::default();
    for spec in specs {
        let exact: Vec<_> = all_fns.iter().filter(|(full, ..)| full == spec.name).collect();
        let candidates: Vec<_> = if !exact.is_empty() {
            exact
        } else {
            all_fns.iter().filter(|(full, ..)| full.strip_suffix(spec.name).is_some_and(|pre| pre.ends_with("::"))).collect()
        };
        let (path, module, called, generic) = match candidates.as_slice() {
            [] => return Err(format!("--extern `{}`: no such function in the module or its imports", spec.name)),
            [one] => (*one).clone(),
            many => {
                let list: Vec<_> = many.iter().map(|(p, ..)| p.as_str()).collect();
                return Err(format!("--extern `{}` is ambiguous (matches {}); qualify with its module name", spec.name, list.join(", ")))
            }
        };
        if generic {
            return Err(format!("--extern `{}`: generic functions cannot be linked as external symbols", spec.name));
        }
        if exports.contains(&path) {
            return Err(format!("`{}` cannot be both --export and --extern", spec.name));
        }
        if !seen_paths.insert(path.clone()) {
            return Err(format!("duplicate --extern `{}` (both resolve to `{path}`)", spec.name));
        }
        resolved.push(ResolvedExtern { path, module, called, symbol: spec.symbol.to_owned(), requested: spec.name.to_owned() });
    }
    Ok(resolved)
}

fn attach_choice(files: &mut Vec<files::Source>, base_imports: &[String], guards: bool, has_extern_c: bool, choice: &Choice) -> String {
    let mut imports = base_imports.to_vec();
    if !choice.chosen.is_empty() {
        for unit in routines::units(files, &choice.chosen) {
            imports.push(unit.name.clone());
            files.push(unit);
        }
    }
    let native_imp = if has_extern_c {
        "import native::native::{ Native, NativeOn };\n"
    } else {
        "import native::native::{ Native };\n"
    };
    let guard_imp = if !guards {
        ""
    } else if has_extern_c {
        "import native::guard::{ Guard, GuardOn };\n"
    } else {
        "import native::guard::{ Guard };\n"
    };
    let head = format!("{native_imp}{guard_imp}{}", imports.iter().map(|m| format!("import {m};\n")).collect::<String>());
    imports.splice(0..0, [&["native::native"][..], if guards { &["native::guard"] } else { &[] }].concat().iter().map(|name| (*name).to_owned()));
    files.push(files::Source { path: QUESTIONS.into(), text: head.clone(), name: QUESTIONS.into(), imports, library: false, entry: false, refused: vec![] });
    head
}

fn check_axioms(files: &[files::Source], build: &heather_k1_modules::Build, allow_extern_c: bool) -> Result<(), String> {
    // Ordinary axioms are never permitted in compiled code; object builds allow declared `extern C fn` axioms only.
    for file in files {
        let declared = build.declared.get(&file.name);
        let extern_c_names: HashSet<&str> = if allow_extern_c {
            declared
                .map(|d| d.extern_fns.iter().filter(|e| e.abi == "C").map(|e| e.name.as_str()).collect())
                .unwrap_or_default()
        } else {
            HashSet::default()
        };
        if let Some(name) = declared.and_then(|d| d.axioms.iter().find(|n| !extern_c_names.contains(n.as_str()))) {
            if declared.is_some_and(|d| d.extern_fns.iter().any(|e| e.name == *name)) {
                return Err(format!(
                    "{} declares `extern C fn {name}`, which can only be compiled into an object file (`heather build`), not a standalone executable or `heather run`",
                    files::label(&file.path),
                ));
            }
            return Err(format!("{} has the axiom `{name}`, and code whose proof may rest on one is never made.\nProve it, or move the function to a file that doesn't import this one", files::label(&file.path)))
        }
        let kernel_axioms = build.modules.get(&file.name).map_or_else(
            || declared.map_or(0, |d| d.kernel_axioms),
            |seg| seg.kernel_axioms(),
        );
        let allowed = extern_c_names.len();
        if kernel_axioms > allowed {
            return Err(format!("{} has {} unexpected kernel axiom(s), and code whose proof may rest on one is never made", files::label(&file.path), kernel_axioms - allowed))
        }
    }
    Ok(())
}

impl Questions {
    pub(super) fn is_extern_path(&self, path: &str) -> bool {
        self.externs.iter().any(|e| e.path == path)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(roots: &files::Roots, exports: &[Export<'_>], extern_specs: &[ExternSpec<'_>], keep_proof: bool, more: &[&[&str]], without: Option<&str>, choice: &Choice, allow_extern_c: bool) -> Result<Self, String> {
        let mut more_list: Vec<&[&str]> = more.to_vec();
        let locate_mod = |module: &[&str]| roots.locate(module).ok_or_else(|| format!("there is no module `{}`{}", module.join("::"), roots.no_module(module)));
        let mut modules: Vec<PathBuf> = LIBRARY.iter().chain(&more_list).map(|m| locate_mod(m)).collect::<Result<_, _>>()?;
        let mut entries: Vec<&Path> = exports.iter().map(|e| e.entry.as_path()).collect();
        entries.sort();
        entries.dedup();
        let own = entries.len();
        let mut all_entries: Vec<PathBuf> = entries.iter().map(|p| p.to_path_buf()).collect();
        all_entries.extend(modules.iter().cloned());
        let mut files = {
            let refs: Vec<&Path> = all_entries.iter().map(PathBuf::as_path).collect();
            files::discover_all(&refs, roots.clone())?
        };
        if allow_extern_c && !more_list.contains(&COMPOSE) && !discover_extern_cs(&files).is_empty() {
            let compose_path = locate_mod(COMPOSE)?;
            more_list.push(COMPOSE);
            modules.push(compose_path.clone());
            all_entries.push(compose_path);
            let refs: Vec<&Path> = all_entries.iter().map(PathBuf::as_path).collect();
            files = files::discover_all(&refs, roots.clone())?;
        }
        // The proof imports these, so each needs a name that can be written. A file
        // outside the import root has none, and nothing else imports it.
        let (mut own_names, mut unnamed) = (Vec::new(), Vec::new());
        for entry in &entries[..own] {
            let path = entry.canonicalize().map_err(|e| format!("{}: {e}", entry.display()))?;
            let at = files.iter().position(|f| f.path == path).ok_or("expected entry file")?;
            if !importable(&files[at].name) {
                let name = format!("file{at}");
                if files.iter().any(|f| f.name == name) { return Err(format!("{}: rename this file, so that a module can import it", entry.display())) }
                if keep_proof { return Err(format!("{}: with --proof, the proof has to import this file, so it needs a name that `import` takes, inside the import root", entry.display())) }
                unnamed.push((name.clone(), path.file_stem().unwrap_or_default().to_string_lossy().into_owned()));
                files[at].name = name;
            }
            own_names.push((path, files[at].name.clone()));
        }
        let module = |entry: &Path| -> Result<String, String> {
            let path = entry.canonicalize().map_err(|e| format!("{}: {e}", entry.display()))?;
            Ok(own_names.iter().find(|f| f.0 == path).ok_or("expected entry file")?.1.clone())
        };
        let modules = exports.iter().map(|e| module(&e.entry)).collect::<Result<Vec<_>, _>>()?;
        let exports_full: Vec<String> = modules.iter().zip(exports).map(|(module, e)| format!("{module}::{}", e.name)).collect();
        let externs = resolve_externs(&files, &exports_full, extern_specs)?;
        let extern_c_decls = discover_extern_cs(&files);
        let compiler: Vec<_> = LIBRARY.iter().chain(&more_list).map(|m| m.join("::")).collect();
        let mut base_imports = compiler.clone();
        for (_, name) in own_names { if !base_imports.contains(&name) { base_imports.push(name) } }
        for ext in &externs { if importable(&ext.module) && !base_imports.contains(&ext.module) { base_imports.push(ext.module.clone()) } }
        // A file with `register native` can have code that these functions call, and
        // the optimizer uses each `rule theorem`.
        for f in &files { if ["register native", "rule theorem"].iter().any(|s| f.text.contains(s)) && importable(&f.name) && !base_imports.contains(&f.name) { base_imports.push(f.name.clone()) } }
        let base_count = files.len();
        let guards = more_list.contains(&OBJECT[0]);
        let has_extern_c = allow_extern_c && !extern_c_decls.is_empty();
        let head = attach_choice(&mut files, &base_imports, guards, has_extern_c, choice);
        Ok(Self { files, base_count, base_imports, guards, allow_extern_c, extern_c_decls, extern_c_callers: RefCell::default(), modules, unnamed, head, natives: RefCell::default(), rules: rules(without), compiler, exports: exports_full, externs, choice: choice.clone(), has_memory: Cell::new(false), main_fits: Cell::new(false), opened: Cell::new(false), stuck: RefCell::new(None), given: RefCell::default() })
    }

    /// Build a copy with a different routine choice without re-reading base files from disk.
    pub(super) fn with_choice(&self, choice: &Choice) -> Self {
        let mut files = self.files[..self.base_count].to_vec();
        let has_extern_c = self.allow_extern_c && !self.extern_c_decls.is_empty();
        let head = attach_choice(&mut files, &self.base_imports, self.guards, has_extern_c, choice);
        Self {
            files,
            base_count: self.base_count,
            base_imports: self.base_imports.clone(),
            guards: self.guards,
            allow_extern_c: self.allow_extern_c,
            extern_c_decls: self.extern_c_decls.clone(),
            extern_c_callers: RefCell::new(self.extern_c_callers.borrow().clone()),
            modules: self.modules.clone(),
            unnamed: self.unnamed.clone(),
            head,
            natives: RefCell::default(),
            rules: self.rules.clone(),
            compiler: self.compiler.clone(),
            exports: self.exports.clone(),
            externs: self.externs.clone(),
            choice: choice.clone(),
            has_memory: Cell::new(false),
            main_fits: Cell::new(false),
            opened: Cell::new(false),
            stuck: RefCell::new(None),
            given: RefCell::default(),
        }
    }

    /// The name of a declaration as someone knows it who wrote its file.
    pub(super) fn known(&self, name: &str) -> String {
        let of_file = |(module, file): &(String, String)| Some(format!("{file}{}", name.strip_prefix(module.as_str()).filter(|rest| rest.starts_with("::"))?));
        self.unnamed.iter().find_map(of_file).unwrap_or_else(|| name.to_owned())
    }

    /// All that the result depends on: the texts, what is asked of them, and this program itself.
    pub(super) fn identity(&self, exports: &[Export<'_>], wanted: &str) -> Option<Hash> {
        let own = std::env::current_exe().and_then(fs::metadata).ok()?;
        let since = own.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?;
        let mut all = format!("{wanted}\0{}\0{since:?}\0{}\0{}\0{:?}\0{:?}", own.len(), self.head, self.rules, self.modules, exports.iter().map(|e| e.name).collect::<Vec<_>>()).into_bytes();
        for (file, text) in self.files.iter().zip(heather_k1_modules::map(&self.files, |f| digest(f.text.as_bytes()))) {
            all.extend(file.name.as_bytes());
            all.push(0);
            all.extend(text);
        }
        Some(digest(&all))
    }

    /// Cycle-free pre-emission receipt digest (`heather-source-v1:sha256:<64-hex>`) committing to
    /// the user's source files and build specification prior to ELF or `proof.hthr` emission.
    /// Independent of `--proof`, output paths, and emitted bytes.
    pub(super) fn source_receipt(&self, exports: &[Export<'_>], spec: &str) -> String {
        use std::fmt::Write as _;
        let mut sources: Vec<(&str, &str)> = self
            .files
            .iter()
            .filter(|f| (!f.library || f.entry) && f.name != QUESTIONS && !f.name.starts_with(routines::UNIT_PREFIX))
            .map(|f| {
                let label = self
                    .unnamed
                    .iter()
                    .find(|(m, _)| m == &f.name)
                    .map_or(f.name.as_str(), |(_, stem)| stem.as_str());
                (label, f.text.as_str())
            })
            .collect();
        sources.sort_by_key(|(label, _)| *label);
        let mut data = format!("heather-source-v1\0{spec}\0").into_bytes();
        for e in exports {
            data.extend(e.name.as_bytes());
            data.push(0);
        }
        data.push(0);
        for (label, text) in sources {
            data.extend(label.as_bytes());
            data.push(0);
            data.extend(digest(text.as_bytes()));
        }
        let hash = digest(&data);
        let mut out = String::from("heather-source-v1:sha256:");
        for b in hash {
            let _ = write!(out, "{b:02x}");
        }
        out
    }

    /// Base (compiler + library + user) files without generated `chosen_routines::u_*` or `QUESTIONS`.
    pub(super) fn base_files(&self) -> &[files::Source] { &self.files[..self.base_count] }

    /// The compiler and library subset of `base_files` in topological import order.
    fn shared_library_files(&self) -> Vec<files::Source> {
        let base = self.base_files();
        let mut wanted: heather_k1::hash::HashSet<&str> = self.compiler.iter().map(String::as_str).collect();
        for file in base {
            if file.library { wanted.insert(file.name.as_str()); }
        }
        // `base` is in topological import order, so one reverse pass closes transitive imports.
        let mut keep = vec![false; base.len()];
        for (i, file) in base.iter().enumerate().rev() {
            if wanted.contains(file.name.as_str()) {
                keep[i] = true;
                for dep in &file.imports { wanted.insert(dep.as_str()); }
            }
        }
        base.iter().zip(keep).filter(|&(_, k)| k).map(|(f, _)| f.clone()).collect()
    }

    /// Open all base (compiler + library + user) modules once, serializing first-time
    /// checking of the compiler across concurrent `heather build` processes.
    pub(super) fn open_base<'a>(&'a self, workspace: &Workspace) -> Result<heather_k1_modules::Opened<'a>, String> {
        let shared = self.shared_library_files();
        if heather_k1_modules::unchecked(workspace.caches(), &shared) > 0 {
            // Coordinate concurrent first builds so only one checks the compiler while the rest wait.
            let _guard = heather_k1_modules::lock_library(&workspace.library).map_err(|e| e.to_string())?;
            let remaining = heather_k1_modules::unchecked(workspace.caches(), &shared);
            if remaining > 100 {
                eprintln!("Checking the compiler, which is a part of the library, before its first use. This takes a minute or more, once.");
            }
            if remaining > 0 {
                let opening = trace::phase("open the library");
                match workspace.check(&shared, false)? {
                    Ok(_) => {}
                    Err(found) => return Err(found.without(QUESTIONS).report()),
                }
                drop(opening);
            }
        }
        let opening = trace::phase("open the library");
        let base = self.base_files();
        let opened = match workspace.open_checked(base)? {
            Ok(opened) => opened,
            Err(found) => return Err(found.without(QUESTIONS).report()),
        };
        drop(opening);
        check_axioms(base, &opened, self.allow_extern_c)?;
        Ok(opened)
    }

    /// Ask with an already-opened base build, opening only the generated `chosen_routines::u_*`
    /// units and `QUESTIONS` for this round. Returns `Ok(Err(failed_units))` if extending failed
    /// exclusively on generated `chosen_routines::u_*` unit modules.
    pub(super) fn ask_on<T>(
        &self,
        workspace: &Workspace,
        base: &heather_k1_modules::Opened<'_>,
        answer: impl FnOnce(&Client<'_>) -> io::Result<T>,
    ) -> Result<Result<T, Vec<String>>, String> {
        let extra = &self.files[self.base_count..];
        let opening = trace::phase("open the library");
        let extended = match workspace.extend_checked(base, extra) {
            Ok(Ok(extended)) => extended,
            Ok(Err(found)) => {
                if !self.choice.chosen.is_empty() {
                    let failed: Vec<String> = found.failed_files().into_iter().map(str::to_owned).collect();
                    if let Some(ext) = self.externs.iter().find(|ext| failed.iter().any(|u| *u == routines::unit_module(&ext.path))) {
                        return Err(format!("cannot use `{}` with --extern:\n{}", ext.requested, found.without(QUESTIONS).report()));
                    }
                    if !failed.is_empty() && failed.iter().all(|f| f.starts_with(routines::UNIT_PREFIX)) {
                        return Ok(Err(failed));
                    }
                }
                return Err(found.without(QUESTIONS).report());
            }
            Err(text) => return Err(text),
        };
        drop(opening);
        self.opened.set(true);
        check_axioms(extra, &extended, self.allow_extern_c)?;
        extended.with_client(QUESTIONS, answer).map(Ok).map_err(|e| e.to_string())
    }

    /// A proof that needs no virtual modules of this build: all chosen routines are inlined into
    /// a single `namespace chosen_routines { ... }` block, and any extra defining/type modules are imported.
    pub(super) fn alone(&self, mut proof: String) -> String {
        if self.choice.chosen.is_empty() { return proof }
        let mut extra_imports = String::new();
        for c in &self.choice.chosen {
            for m in std::iter::once(&c.module).chain(&c.type_modules) {
                if !m.is_empty() && importable(m) {
                    let line = format!("import {m};\n");
                    if !proof.contains(&line) && !extra_imports.contains(&line) {
                        extra_imports += &line;
                    }
                }
            }
        }
        let chosen = format!("{extra_imports}\n// These functions have routines of their own, since all in one would be too much for a proof, or they call themselves.\nnamespace {} {{\n{}}}\n", routines::MODULE, routines::declarations(&self.choice.chosen));
        let mut inserted = false;
        for c in &self.choice.chosen {
            let unit = routines::unit_module(&c.path);
            let imp = format!("import {unit};\n");
            if !inserted {
                if proof.contains(&imp) {
                    proof = proof.replacen(&imp, &chosen, 1);
                    inserted = true;
                }
            } else {
                proof = proof.replace(&imp, "");
            }
            proof = proof.replace(&format!("{unit}::"), &format!("{}::", routines::MODULE));
        }
        proof
    }

    /// What the reader says if there is no code. If a function calls itself, a routine helps, and if reading takes too
    /// much, one for a part of it does.
    pub(super) fn unread(&self, client: &Client<'_>, module: &str, before: &str, path: &str, why: String) -> String {
        let name = why.split_once("can't make code for `").and_then(|(_, rest)| rest.split_once("`: this function calls itself"));
        let stuck = match name {
            Some((name, _)) => Some(Stuck::CallsItself(name.to_owned(), module.to_owned())),
            // The function that Linux starts isn't one of the source.
            None if why.contains("exceeded its limit (fuel)") => Some(Stuck::TooLarge(self.exports.iter().find(|e| *e == path).unwrap_or(&self.exports[0]).clone())),
            None => None,
        };
        if stuck.is_some() {
            *self.stuck.borrow_mut() = stuck;
            if let Ok(trial) = ask(client, "find the types of its calls", &self.question(&format!("{before}    fn types → {path} = {path} {{ Refl() }}\n"))) { self.learn(&trial, trial.len() - 1) }
        }
        why
    }

    /// How many steps the kernel may take to compile it.
    pub(super) fn most_of(&self, code: &Code, routine: &Routine) -> u64 { if routine.guard { STEPS } else { self.most(&self.whose(code, routine)) } }

    /// The function that this is the routine of.
    pub(super) fn whose(&self, code: &Code, routine: &Routine) -> String {
        code.called.iter().find(|c| c.part() == routine.part).map_or_else(|| self.exports[routine.of].clone(), |c| c.of.clone())
    }

    /// Find out with which types the function is run that declaration `i` is the code of.
    pub(super) fn learn(&self, trial: &Elaborated<'_>, i: usize) {
        let own = routines::modules(self);
        self.given.borrow_mut().extend(trial.given_types(i, &|module| own.contains(module)));
    }

    /// This routine is too much for one proof.
    pub(super) fn too_large(&self, code: &Code, routine: &Routine) { *self.stuck.borrow_mut() = Some(Stuck::TooLarge(self.whose(code, routine))); }

    /// The signature and the parameters of a function, as its file has them.
    pub(super) fn source(&self, export: &Export<'_>, module: &str) -> io::Result<(String, Vec<(String, String)>)> {
        let refuse = |why: &str| refusal(export, why);
        let file = self.files.iter().find(|f| f.name == *module).unwrap();
        let ast = parse_file(&file.text);
        let Some(id) = function(&ast, export.name) else {
            let near = files::nearest(export.name, ast.symbols.iter().copied().filter(|name| function(&ast, name).is_some()));
            let hint = near.map_or(String::new(), |near| format!("\nDid you mean `{}{near}`?", export.prefix));
            return Err(refuse(&format!("{} has no `fn` of this name, and only a function has code{hint}", files::label(&file.path))))
        };
        Ok(source_of(&file.text, &ast, id))
    }

    /// Read a function, and find the native code that it calls.
    pub(super) fn read<'a>(&self, client: &Client<'_>, export: &Export<'a>, module: &str, code: &mut Code) -> io::Result<Compiled<'a>> {
        let refuse = |why: &str| refusal(export, why);
        let path = format!("{module}::{}", export.name);
        let (signature, params) = self.source(export, module)?;
        if let Some((_, text)) = params.iter().find(|p| program::only_here(&p.1, &params)) {
            return Err(refuse(&format!("only a program can lend it `{text}`. `fn main` becomes a program: `heather run main.hthr` starts it")))
        }
        let mentions_nat = params.iter().map(|p| p.1.as_str()).chain(signature.rsplit(')').next()).any(|text| text.split(|c: char| !c.is_alphanumeric()).any(|word| word == "Nat"));
        let advice = if mentions_nat { "\nA `Nat` can be larger than any register. Use a word, such as `u64`" } else { "" };
        // The module can have a name that nobody wrote.
        let said = |e: io::Error| e.to_string().replace(&format!("{module}::"), "");
        let term = asked(&path, &signature);
        let mut is_on = self.allow_extern_c
            && !self.extern_c_decls.is_empty()
            && self.extern_c_callers.borrow().contains(&path);
        let ask_read = |on: bool| {
            let (nt, gt) = if on { ("NativeOn", "GuardOn") } else { ("Native", "Guard") };
            ask(client, "read the function", &self.question(&format!("    fn code → {nt}({term}) {{ by read }}\n    fn guard → {gt}(code) {{ by read }}\n")))
        };
        let mut trial = match ask_read(is_on) {
            Ok(trial) => trial,
            Err(e) if !is_on && self.allow_extern_c && !self.extern_c_decls.is_empty() => {
                let msg = e.to_string();
                if msg.contains("requires `NativeOn`") || msg.contains("must be read as `NativeOn`") {
                    is_on = true;
                    ask_read(true).map_err(|e2| refuse(&(self.unread(client, module, "", &term, said(e2)) + advice)))?
                } else {
                    return Err(refuse(&(self.unread(client, module, "", &term, said(e)) + advice)));
                }
            }
            Err(e) => return Err(refuse(&(self.unread(client, module, "", &term, said(e)) + advice))),
        };
        let odd = || refuse("the reader's answer isn't code");
        let mut code_idx = trial.find("Proof::code").ok_or_else(odd)?;
        let mut guard_idx = trial.find("Proof::guard").ok_or_else(odd)?;
        // issues/native-reader-long-functions.md
        if trial.body(code_idx).is_some_and(|body| wire::encode(&[Decl::Def { univ_params: 0, ty: Node::Nat.expr(), body: body.clone(), reducible: true }]).is_err()) {
            return Err(refuse("it is too long: what the reader makes of it is nested more deeply than a proof may be.\nSplit the function into shorter ones"))
        }
        if trial.body(code_idx).is_some_and(|body| takes_blocks(&trial, body)) { return Err(refuse(NO_HEAP)) }
        self.learn(&trial, code_idx);
        let owner_expr = format!("{}::native", short(export.name));
        let (mut calls, mut direct_needs) = {
            let body = trial.body(code_idx).ok_or_else(odd)?.clone();
            code.resolve_needs(&mut trial, &body, is_on, &owner_expr, &self.extern_c_decls, &self.exports)
                .map_err(|e| refuse(&e))?
        };
        // If an upfront probe flagged an `extern C fn` only in dead code that `by read` pruned,
        // drop back to plain `Native` so pure builds never carry empty foreign wrappers.
        if is_on && !direct_needs.iter().any(|n| match n {
            DirectNeed::Foreign(_) => true,
            DirectNeed::Called(c) => code.called[*c].is_on,
        }) {
            is_on = false;
            trial = ask_read(false).map_err(|e| refuse(&(self.unread(client, module, "", &term, said(e)) + advice)))?;
            code_idx = trial.find("Proof::code").ok_or_else(odd)?;
            guard_idx = trial.find("Proof::guard").ok_or_else(odd)?;
            let body = trial.body(code_idx).ok_or_else(odd)?.clone();
            (calls, direct_needs) = code.resolve_needs(&mut trial, &body, false, &owner_expr, &self.extern_c_decls, &self.exports)
                .map_err(|e| refuse(&e))?;
        }
        let remarks = trial.remarks();
        let number = trial.body(code_idx).and_then(number);
        let (tested, open) = trial.body(guard_idx).and_then(|guard| Some((bits(&trial, guard, TESTED)?, bits(&trial, guard, OPEN)?))).ok_or_else(odd)?;
        let guard_number = trial.body(guard_idx).and_then(|guard| match &**guard.spine().1.get(3)? {
            &Node::NatLit(n) => Some(n),
            _ => None,
        });
        let guard = if tested.contains(&true) { Some(Guard { tested: tested.clone(), calls: code.callees(&mut trial, guard_idx, GUARD_NEEDS).ok_or_else(odd)?, number: guard_number }) } else { None };
        let shape = trial.body(code_idx).and_then(|body| shape(&trial, body)).filter(|shape| shape.passed.len() == params.len())
            .ok_or_else(|| refuse("it isn't clear what a call passes"))?;
        // What isn't passed is a precondition, and that speaks of what is.
        if let Some((_, text)) = params.iter().zip(&shape.passed).find_map(|(p, how)| matches!(how, Passed::Nothing { closed: true }).then_some(p)) {
            return Err(refuse(&format!("a call can't pass `{text}`, and it says nothing about the other arguments{advice}")))
        }
        let (mut tested_iter, mut open_iter) = (tested.iter().copied(), open.iter().copied());
        let mut params = params.into_iter().zip(shape.passed).map(|((name, text), passed)| {
            let (passed, erased, open) = match passed {
                Passed::These(types) => (types, false, open_iter.next() == Some(true)),
                Passed::Nothing { .. } => (vec![], true, false),
            };
            let proofs = if tested_iter.next() == Some(true) { Proofs::Tested } else if open { Proofs::None } else { Proofs::Assumed(String::new()) };
            Param { name, text, passed, erased, proofs }
        }).collect::<Vec<_>>();
        let names: String = params.iter().enumerate().map(|(i, p)| if p.name == "_" { format!(", arg{}", i + 1) } else { format!(", {}", p.name) }).collect();
        let (nt, gt) = if is_on { ("NativeOn", "GuardOn") } else { ("Native", "Guard") };
        for (i, p) in params.iter_mut().enumerate() {
            let Proofs::Assumed(reason) = &mut p.proofs else { continue };
            let why = ask(client, "read a precondition", &self.question(&format!("    fn code → {nt}({term}) {{ by read }}\n    fn guard → {gt}(code) {{ by read({i}{names}) }}\n"))).err();
            if let Some(e) = why { let e = said(e); *reason = e.rsplit_once("error: ").map_or(e.as_str(), |(_, why)| why).lines().next().unwrap_or_default().to_owned(); }
        }
        let answer = Answer { tested, open, ..Answer::default() };
        Ok(Compiled { name: short(export.name), before: String::new(), after: String::new(), path, signature, params, ways: shape.ways, number, remarks, is_on, calls, direct_needs, guard, separate: None, answer })
    }

    /// Read and validate each `--extern` function (`Native` + `Guard` + `AllOpen` + non-heap).
    pub(super) fn read_externs(&self, client: &Client<'_>, code: &mut Code) -> io::Result<()> {
        for ext in &self.externs {
            let refuse = |why: &str| io::Error::other(format!("cannot use `{}` with --extern: {why}", ext.requested));
            if let Some(other) = code.externs.iter().find(|e| e.symbol == ext.symbol) {
                return Err(refuse(&format!("ELF symbol `{}` collides with external routine `{}`", ext.symbol, other.path)));
            }
            let odd = || refuse("the reader's answer isn't code");
            let term = if ext.called { format!("{}()", ext.path) } else { ext.path.clone() };
            let native_expr = if self.choice.chosen.iter().any(|c| c.path == ext.path) {
                format!("{}::{}::native", routines::unit_module(&ext.path), routines::decl_name(&ext.path))
            } else if let Some(c) = code.called.iter().find(|c| c.of == ext.path) {
                c.name.clone()
            } else {
                "by read".into()
            };
            let mut trial = ask(
                client,
                "read external function",
                &self.question(&format!("    fn code → Native({term}) {{ {native_expr} }}\n    fn guard → Guard(code) {{ by read }}\n")),
            ).map_err(|e| refuse(&e.to_string()))?;
            let code_idx = trial.find("Proof::code").ok_or_else(odd)?;
            let guard_idx = trial.find("Proof::guard").ok_or_else(odd)?;
            let code_body = {
                let raw = trial.body(code_idx).ok_or_else(odd)?;
                if let Node::Const(id, _) = &**raw {
                    trial.imported_value(*id, &mut Fuel::new(STEPS)).map_err(|_| odd())?
                } else {
                    raw.clone()
                }
            };
            if takes_blocks(&trial, &code_body) { return Err(refuse(NO_HEAP)) }
            let Some(sh) = shape(&trial, &code_body) else {
                return Err(refuse("unsupported native ABI signature"));
            };
            if sh.passed.iter().any(|p| matches!(p, Passed::Nothing { .. })) {
                return Err(refuse("external functions cannot have erased precondition parameters (must satisfy AllOpen)"));
            }
            let open = trial.body(guard_idx).and_then(|g| bits(&trial, g, OPEN)).ok_or_else(odd)?;
            if open.len() != sh.passed.len() || !open.iter().all(|&b| b) {
                return Err(refuse("external functions must accept all values of their parameter types (untested/restricted domain)"));
            }
            let num = number(&code_body);
            let direct = needs(&trial, &code_body, NEEDS).ok_or_else(odd)?;
            let calls = direct.into_iter().map(|n| code.callee(&mut trial, n)).collect::<Option<Vec<_>>>().ok_or_else(odd)?;
            let index = code.externs.len();
            code.externs.push(ExternInfo {
                index,
                symbol: ext.symbol.clone(),
                path: ext.path.clone(),
                number: num,
                kind: ExternKind::Heather {
                    term,
                    native_expr,
                    calls,
                    open_len: open.len(),
                },
                wrote: vec![],
                back: vec![],
            });
        }
        Ok(())
    }

    /// Evaluate `Native::extern_facts_outcome` for every `--extern` Heather function after `begin()`.
    pub(super) fn read_extern_facts(&self, client: &Client<'_>, code: &mut Code) -> io::Result<()> {
        if !code.externs.iter().any(|e| !e.is_c()) { return Ok(()) }
        fn collect_helpers(code: &Code, calls: &[usize], skip_num: Option<u64>, seen: &mut Vec<usize>, out: &mut Vec<String>) {
            for &c in calls {
                if seen.contains(&c) { continue }
                seen.push(c);
                let callee = &code.called[c];
                if skip_num.is_some() && callee.number == skip_num { continue }
                collect_helpers(code, &callee.calls, skip_num, seen, out);
                out.push(callee.part());
            }
        }
        let mut decls = self.rules.clone();
        for ext in &code.externs {
            let ExternKind::Heather { calls, .. } = &ext.kind else { continue };
            let (mut seen, mut helpers) = (Vec::new(), Vec::new());
            collect_helpers(code, calls, ext.number, &mut seen, &mut helpers);
            decls += &format!(
                "    fn ext_facts_{} → Nat {{ Native::extern_facts_outcome(rules, [{}], {}) }}\n",
                ext.index,
                helpers.join(", "),
                ext.part().unwrap(),
            );
        }
        let mut trial = ask(client, "analyze external functions", &self.question(&decls))?;
        for ext in &mut code.externs {
            if ext.is_c() { continue }
            let idx = trial.find(&format!("Proof::ext_facts_{}", ext.index)).ok_or_else(|| io::Error::other("the compiler gave no answer about external functions"))?;
            let answer = text(&mut trial, idx).map_err(io::Error::other)?;
            let req = self.externs.iter().find(|e| e.path == ext.path).map_or(ext.path.as_str(), |e| e.requested.as_str());
            match &answer[..] {
                [0, ..] => return Err(io::Error::other(format!("cannot use `{req}` with --extern: external functions must be pure (no world/owned-heap values and no returning constant buffer pointers)"))),
                [1, rest @ ..] => {
                    type ExternFacts = (Vec<u8>, Vec<Option<Vec<Maybe>>>);
                    let mut bytes = rest;
                    let mut parse = || -> Option<ExternFacts> {
                        let wrote = listed(&mut bytes)?;
                        let back = (0..byte(&mut bytes)?).map(|_| {
                            if byte(&mut bytes)? == 0 { return Some(None) }
                            (0..byte(&mut bytes)?).map(|_| Some(Maybe { near: listed(&mut bytes)?, twins: listed(&mut bytes)? })).collect::<Option<_>>().map(Some)
                        }).collect::<Option<_>>()?;
                        Some((wrote, back))
                    };
                    let (wrote, back) = parse().ok_or_else(|| io::Error::other("the compiler gave no answer about external functions"))?;
                    ext.wrote = wrote;
                    ext.back = back;
                }
                _ => return Err(io::Error::other("the compiler gave no answer about external functions")),
            }
        }
        Ok(())
    }

    /// The source of a question.
    pub(super) fn question(&self, declarations: &str) -> String { format!("{}namespace Proof {{\n{}{declarations}}}\n", self.head, self.natives.borrow()) }

    /// Read these functions for good. No later question reads them again.
    pub(super) fn begin<'c>(&self, client: &'c Client<'_>, natives: String) -> io::Result<Elaborated<'c>> {
        *self.natives.borrow_mut() = natives;
        let _phase = trace::phase_of("question", "read the functions");
        let read = client.begin(&self.question(""));
        if read.is_err() { self.natives.borrow_mut().clear(); }
        read
    }

    /// What the optimizer says about the exported functions, and then about those that they call.
    pub(super) fn reports(&self, client: &Client<'_>, functions: &[Compiled<'_>], code: &Code) -> Vec<Result<Report, String>> {
        let mut all: Vec<_> = functions.iter().map(|f| {
            let params: Vec<_> = f.params.iter().map(|p| p.name.as_str()).collect();
            self.report(client, code, About { path: &f.path, part: &f.part(), names: &f.value_names(), params: &params }).map(|mut report| { report.remarks.clone_from(&f.remarks); report })
        }).collect();
        // Nobody asked for the names of these parameters. The source has them where a place is found.
        for c in &code.called { if !functions.iter().any(|f| f.path == c.of) && !code.is_extern_number(c.number) { all.push(self.report(client, code, About { path: &c.of, part: &c.part(), names: "[]", params: &[] }).map(|mut r| {
            r.routine = self.choice.chosen.iter().find(|f| f.path == c.of).map(|f| f.why.clone());
            if c.of.contains('<') { r.name = routines::shown(&c.of) }
            r
        })) } }
        all
    }

    pub(super) fn report(&self, client: &Client<'_>, code: &Code, about: About<'_>) -> Result<Report, String> {
        let About { path, part, names, params } = about;
        let question = format!("{rules}    fn report → Nat {{ Native::answer(Native::Optimize::Report::everything(rules, {names}, {part})) }}\n", rules = self.rules);
        let said = ask(client, "say what the optimizer did", &self.question(&question)).map_err(|e| e.to_string()).and_then(|mut trial| { let last = trial.len() - 1; Ok(text_within(&mut trial, last, 4 * STEPS)?.0) });
        let source = self.files.iter().find_map(|file| Some((file, path.strip_prefix(&file.name)?.strip_prefix("::")?)));
        let source = source.and_then(|(file, name)| {
            let ast = parse_file(&file.text);
            let id = function(&ast, name)?;
            let Item::Fn(_, _, body) = ast[id].kind.item else { return None };
            let names: Vec<_> = source_of(&file.text, &ast, id).1.into_iter().map(|p| p.0).collect();
            Some((file, ast[body].span, names, ast))
        });
        let find = |shown: &str, count: usize| {
            let (file, body, names, ast) = source.as_ref()?;
            let found = place::find(ast, *body, place::Params { source: names, used: params, count }, shown)?;
            let at = found.span.map(|span| {
                let (line, column) = files::position(&file.text, span.start as usize);
                (report::Place { file: files::label(&file.path), line, column }, file.text[span.start as usize..span.end as usize].to_owned())
            });
            Some(report::Found { at, names: found.names })
        };
        let steps = code.routines.iter().find(|r| r.part == part).map_or(0, |r| r.steps);
        // A file outside the import root has a name that only the questions use.
        let path = if self.unnamed.iter().any(|u| path.strip_prefix(&u.0).is_some_and(|rest| rest.starts_with("::"))) { short(path) } else { path };
        said.and_then(|said| Report::read(path, steps, &String::from_utf8_lossy(&said), find).ok_or_else(|| "it gave no answer".into()))
            .map_err(|why| format!("{path}: can't say what the optimizer did: {why}"))
    }

    /// Let the kernel compile some routines, and put them at the end. Each is compiled by itself, with
    /// what is known of those that it calls. So all whose calls are compiled go at once.
    pub(super) fn compile(&self, client: &Client<'_>, exports: &[Export<'_>], code: &mut Code, routines: Vec<Routine>) -> io::Result<()> {
        let new = code.routines.len()..code.routines.len() + routines.len();
        code.routines.extend(routines);
        loop {
            let ready: Vec<usize> = new.clone().filter(|&k| {
                let r = &code.routines[k];
                !r.made && r.calls.iter().all(|&c| code.called(c).is_none_or(|c| c.made))
            }).collect();
            if ready.is_empty() { break }
            self.compile_these(client, exports, code, &ready)?;
        }
        for k in new {
            if !code.routines[k].made { return Err(refusal(&exports[code.routines[k].of], "the compiler gave no answer")) }
            let lost = || io::Error::other("the compiler gave no answer about what a routine refers to");
            if !code.link(k).ok_or_else(lost)? {
                (code.routines[k].whole, code.routines[k].made) = (true, false);
                self.compile_these(client, exports, code, &[k])?;
                if !code.link(k).ok_or_else(lost)? { return Err(lost()) }
            }
        }
        Ok(())
    }

    pub(super) fn compile_these(&self, client: &Client<'_>, exports: &[Export<'_>], code: &mut Code, these: &[usize]) -> io::Result<()> {
        let has_externs = !code.externs.is_empty();
        let routines: Vec<_> = these.iter().map(|&k| &code.routines[k]).collect();
        let mut declarations = format!("{}{}", self.rules, code.front());
        if has_externs {
            declarations += &code.foreigns_def();
            declarations += &code.externs_def();
        }
        for (i, r) in routines.iter().enumerate() {
            // Include depth-2 callees after direct callees so two-pass bottom-up inlining sees
            // the same `bodies2` in `Native::outcome` as in the whole-program `made_k` proof.
            // Direct callees stay at indices `0..` so `Code::link`'s `CALLED + i * APART` mapping is unchanged.
            let mut seen: Vec<usize> = r.calls.clone();
            for &c in &r.calls {
                if let Some(callee) = code.called(c) {
                    for &d in &callee.calls {
                        if !seen.contains(&d) && code.called(d).is_some_and(|cc| cc.part != r.part) {
                            seen.push(d);
                        }
                    }
                }
            }
            let before: Vec<_> = seen.iter().filter_map(|&c| code.called(c)).zip((CALLED..).step_by(APART as usize)).map(|(c, start)| c.written_at("Nil", 0, start as usize)).collect();
            // A question says no more than what the code depends on. Then its answer is still
            // known after other parts of the program have changed, and in other programs.
            let tables = if r.whole { "Some(tables)" } else { "None" };
            if has_externs {
                declarations += &format!("    fn outcome_{i} → Nat {{ Native::outcome_ext(rules, {tables}, doors, [{}], externs, {}, {}) }}\n", before.join(", "), r.guard, r.part);
            } else {
                declarations += &format!("    fn outcome_{i} → Nat {{ Native::outcome(rules, {tables}, doors, [{}], {}, {}) }}\n", before.join(", "), r.guard, r.part);
            }
        }
        let mut trial = ask(client, "compile a routine", &self.question(&declarations))?;
        let most: Vec<_> = routines.iter().enumerate().map(|(i, r)| {
            let idx = trial.find(&format!("Proof::outcome_{i}")).ok_or_else(|| io::Error::other("the compiler gave no answer"))?;
            Ok((idx, self.most_of(code, r)))
        }).collect::<io::Result<_>>()?;
        let answers = trial.numbers(&most);
        for (&k, answer) in these.iter().zip(answers) {
            let routine = &code.routines[k];
            let refuse = |why: &str| refusal(&exports[routine.of], &format!("{}{why}", routine.trouble));
            let path = self.whose(code, routine);
            let (answer, steps) = bytes_of(answer).map_err(|e| {
                if e != too_long(THIS) { return refuse(&e) }
                *self.stuck.borrow_mut() = Some(if self.most_of(code, routine) < STEPS { Stuck::NoHelp } else { Stuck::TooLarge(path.clone()) });
                refuse(&too_long(&format!("`{}`", routine.name)))
            })?;
            if !routine.guard && let Some(stuck) = self.better(&path, steps) {
                *self.stuck.borrow_mut() = Some(stuck);
                return Err(refuse("another choice of its routines could be better"))
            }
            let routine = &mut code.routines[k];
            routine.steps = steps;
            match &answer[..] {
                [0, why @ ..] => return Err(refusal(&exports[routine.of], &format!("{}{}", routine.trouble, String::from_utf8_lossy(why)))),
                [1, rest @ ..] => if has_externs { routine.fill_ext(rest) } else { routine.fill(rest) },
                _ => None,
            }.ok_or_else(|| refusal(&exports[routine.of], "the compiler gave no answer"))?;
        }
        Ok(())
    }

    /// What comes before all routines. Its size has to be known before there is any code.
    pub(super) fn front(&self, client: &Client<'_>, code: &mut Code, all: &[Routine]) -> io::Result<()> {
        let parts: Vec<_> = all.iter().map(|r| r.part.as_str()).collect();
        let mut trial = ask(client, "find the tables", &self.question(&format!("    fn front → Nat {{ Native::front_outcome([{}]) }}\n", parts.join(", "))))?;
        let last = trial.len() - 1;
        let answer = text(&mut trial, last).map_err(io::Error::other)?;
        let mut rest = &answer[..];
        let given = byte(&mut rest).and_then(|n| (0..n).map(|_| Some((byte(&mut rest)?, four_in(&mut rest)?))).collect::<Option<_>>());
        let (given, size) = given.zip(number_in(&mut rest)).ok_or_else(|| io::Error::other("the compiler gave no answer about the tables of constants"))?;
        (code.given, code.entrances, code.tables) = (given, size as usize, rest.to_vec());
        Ok(())
    }

    /// Compile the functions, the tests in front of them, and all that they call.
    pub(super) fn compile_all<'a>(&self, client: &Client<'_>, exports: &[Export<'a>], functions: &[Compiled<'a>], code: &mut Code) -> io::Result<()> {
        let mut all: Vec<Routine> = Vec::new();
        for (of, f) in functions.iter().enumerate() {
            let (name, path) = (f.name, &f.path);
            code.add_called(&mut all, &f.calls, of, CALLS);
            if let Some(c) = code.registered(f) { code.add_called(&mut all, &[c], of, "") } else {
                all.push(Routine { name: path.clone(), part: f.part(), about: format!("The code of `{path}`."), number: f.number, calls: f.calls.clone(), of, ..Routine::default() })
            }
            if let Some(guard) = &f.guard {
                code.add_called(&mut all, &guard.calls, of, "its preconditions can't be tested: it calls a function without machine code: ");
                let guard_part = if f.is_on {
                    format!("Native::guard_part_on({name}::tests)")
                } else {
                    format!("Native::guard_part({name}::tests)")
                };
                all.push(Routine {
                    name: format!("{path}::preconditions"), part: guard_part, about: format!("Tests the preconditions of `{path}`."), calls: guard.calls.clone(), of,
                    trouble: "its preconditions can't be tested: ", guard: true, ..Routine::default()
                })
            }
        }
        for r in &mut all { r.name = self.known(&r.name) }
        self.front(client, code, &all)?;
        self.compile(client, exports, code, all)
    }

    /// Compile the tests that the buffers of a call are separate. Functions with the same buffers share one.
    pub(super) fn separate<'a>(&self, client: &Client<'_>, exports: &[Export<'a>], functions: &mut [Compiled<'a>], code: &mut Code) -> io::Result<()> {
        let (mut tests, mut tested) = (Vec::new(), Vec::new());
        for (of, f) in functions.iter_mut().enumerate() {
            let own = code.routine(f).ok_or_else(|| refusal(&exports[of], "the compiler gave no answer"))?;
            f.answer.wrote.clone_from(&own.wrote);
            if own.pairs.is_empty() { continue }
            let known = tested.iter().position(|pairs| *pairs == own.pairs);
            f.separate = known.or(Some(tested.len()));
            if known.is_some() { continue }
            let part = format!("Native::separate_part({}, {}, {}::native.routine)", tested.len(), own.facts(), f.name);
            tests.push(Routine { name: self.known(&format!("{}::separate", f.path)), part, about: format!("Tests that buffers are separate, for `{}` and others like it.", f.path), of, guard: true, ..Routine::default() });
            tested.push(own.pairs.clone());
        }
        self.compile(client, exports, code, tests)
    }
}

