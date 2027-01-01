use super::*;

impl Code {
    /// Put a routine behind the one before it, and let its code say how far the things outside of it
    /// are from there. Whether this is right is for the proof to say. False if it can't be said which
    /// table is meant: one can begin with another, and the two be apart in this program.
    pub(super) fn link(&mut self, k: usize) -> Option<bool> {
        let sizes = |of: &[u8]| self.given.iter().filter(|g| of.contains(&g.0)).map(|g| g.1).sum::<usize>();
        let entrances = sizes(&self.given.iter().map(|g| g.0).collect::<Vec<_>>());
        let at = k.checked_sub(1).map_or(entrances + self.entrances, |last| self.routines[last].start + self.routines[last].code.len());
        let r = &self.routines[k];
        let unused = bytes_until(&r.good_starts, at);
        let start = at + unused;
        // By itself, it has only its own tables, and the routines that it calls. A
        // table that is somewhere in those before it isn't there twice. As `find_bytes` and `with_table`
        // of the compiler, each begins at a multiple of 16.
        let find = |all: &[u8], table: &[u8]| (0..=all.len()).step_by(16).find(|&at| all[at..].starts_with(table));
        let mut own: Vec<u8> = if r.whole { self.tables.clone() } else { vec![] };
        for table in &r.tables { if find(&own, table).is_none() { own.resize(own.len().next_multiple_of(16), 0); own.extend(table) } }
        let Some(mut moved) = r.tables.iter().map(|table| Some((find(&own, table)?, find(&self.tables, table)?))).collect::<Option<Vec<_>>>() else { return Some(false) };
        moved.sort_unstable();
        moved.dedup();
        if moved.windows(2).any(|two| two[0].0 == two[1].0) { return Some(false) }
        let own_entrances = sizes(&r.leaves);
        let place = |to: u32| Some(match to {
            ALONE => start,
            CALLED.. => {
                let c = r.calls.iter().filter_map(|&c| self.called(c)).nth(((to - CALLED) / APART) as usize)?;
                if !(to - CALLED).is_multiple_of(APART) { return None }
                c.start
            }
            _ if to as usize >= own_entrances => to as usize - own_entrances + entrances,
            _ => {
                let (mut own, mut there) = (0usize, 0usize);
                self.given.iter().find_map(|&(number, size)| {
                    let found = (r.leaves.contains(&number) && own == to as usize).then_some(there);
                    if r.leaves.contains(&number) { own += size }
                    there += size;
                    found
                })?
            }
        });
        let mut code = r.code.clone();
        for &at in &r.references {
            let next = at + 4;
            if code.get(at.checked_sub(1)?) != Some(&0xe8) { return None }
            let field = code.get_mut(at..next)?;
            let far = u32::from_le_bytes((&*field).try_into().ok()?);
            let to = place(far.wrapping_add(ALONE + next as u32))?;
            field.copy_from_slice(&(to as u32).wrapping_sub((start + next) as u32).to_le_bytes());
        }
        let relas: Vec<RelaEntry> = r.relas.iter().map(|entry| match entry.kind {
            RelaKind::Pc32 => {
                let i_own = entry.addend.wrapping_add(4) as usize;
                let i_global = moved.iter().find(|m| m.0 == i_own)?.1;
                Some(RelaEntry {
                    offset: start + entry.offset,
                    kind: RelaKind::Pc32,
                    symbol: 2,
                    addend: (i_global as u64).wrapping_sub(4),
                })
            }
            RelaKind::Plt32 => Some(RelaEntry {
                offset: start + entry.offset,
                kind: RelaKind::Plt32,
                symbol: entry.symbol,
                addend: entry.addend,
            }),
        }).collect::<Option<_>>()?;
        let r = &mut self.routines[k];
        (r.unused, r.start, r.code, r.relas) = (unused, start, code, relas);
        Some(true)
    }
    /// Resolve `R_X86_64_PLT32` relocations once all routines and guards are placed:
    /// - calls to wrapped `extern C fn`s are patched directly to their local `.text` wrapper stub
    ///   (dropping the caller's `PLT32` entry; the wrapper stub emits the single `PLT32` call to C),
    /// - calls to unwrapped externs have their 0-based symbol index shifted by `Native::extern_sym_base(all, exports)`.
    pub(super) fn stamp_extern_relas(&mut self, functions: &[Compiled<'_>], stub_starts: &[u32]) -> io::Result<()> {
        if self.externs.is_empty() { return Ok(()) }
        let wrap_indices = self.wrap_indices();
        if wrap_indices.len() != stub_starts.len() {
            return Err(io::Error::other("the compiler gave the wrong number of foreign wrapper stub offsets"));
        }
        let wrap_start: heather_k1::hash::HashMap<u32, u32> = wrap_indices
            .into_iter()
            .zip(stub_starts.iter().copied())
            .map(|(ext_idx, st)| (ext_idx as u32, st))
            .collect();
        let unguarded_starts: HashSet<usize> = functions
            .iter()
            .filter(|f| f.separate.is_none() && f.guard.is_none())
            .filter_map(|f| self.routine(f).map(|r| r.start))
            .collect();
        let local_routines = self.routines.iter().filter(|r| !unguarded_starts.contains(&r.start)).count();
        let sym_base = (5 + self.given.len() + local_routines + usize::from(!self.tables.is_empty()) + functions.len()) as u32;
        for r in &mut self.routines {
            let mut kept = Vec::with_capacity(r.relas.len());
            for mut rela in std::mem::take(&mut r.relas) {
                if rela.kind == RelaKind::Plt32 {
                    if let Some(&stub_st) = wrap_start.get(&rela.symbol) {
                        let rel_off = rela.offset.checked_sub(r.start)
                            .ok_or_else(|| io::Error::other("foreign wrapper relocation offset precedes routine start"))?;
                        if rel_off == 0 || r.code.get(rel_off - 1) != Some(&0xe8) {
                            return Err(io::Error::other("foreign wrapper relocation does not point at a `call rel32` instruction"));
                        }
                        let field = r.code.get_mut(rel_off..rel_off + 4)
                            .ok_or_else(|| io::Error::other("foreign wrapper relocation falls past routine end"))?;
                        let disp = stub_st.wrapping_sub((rela.offset + 4) as u32);
                        field.copy_from_slice(&disp.to_le_bytes());
                        continue;
                    }
                    rela.symbol += sym_base;
                }
                kept.push(rela);
            }
            r.relas = kept;
        }
        Ok(())
    }
    pub(super) fn front(&self) -> String {
        let tables = if self.tables.is_empty() { "Nil".into() } else { literal(&self.tables) };
        let others = if self.given.is_empty() { "Nil".into() } else { format!("Native::Given::numbered({:?})", self.given.iter().map(|g| g.0).collect::<Vec<_>>()) };
        let enter: Vec<_> = self.called.iter().filter(|c| c.enters).map(Called::part).collect();
        let doors = if enter.is_empty() { "Nil".into() } else { format!("Native::entrances_in([{}])", enter.join(", ")) };
        format!("    // The tables of constants.\n    fn tables → List<u8> {{ {tables} }}\n\n    // The routines that have code of their own.\n    fn others → List<Native::Given> {{ {others} }}\n\n    // The second entrances of routines that work on a part of the memory.\n    fn doors → List<Native::Entrance> {{ {doors} }}\n\n")
    }
    pub(super) fn called(&self, c: usize) -> Option<&Routine> { find(&self.routines, &self.called[c].part(), self.called[c].number) }
    pub(super) fn routine(&self, f: &Compiled<'_>) -> Option<&Routine> { find(&self.routines, &f.part(), f.number) }

    /// The registered code of an exported function, if a function here calls it. The file
    /// has it once.
    pub(super) fn registered(&self, f: &Compiled<'_>) -> Option<usize> { self.called.iter().position(|c| c.id != MAIN && f.number.is_some() && c.number == f.number) }
    pub(super) fn native(&self, f: &Compiled<'_>) -> &str { self.registered(f).map_or("by read", |c| &self.called[c].name) }

    /// Add native code that a function calls, each after that which it calls itself.
    /// External routines imported with `--extern` are skipped so their bodies stay in the callee `.o`.
    pub(super) fn add_called(&self, all: &mut Vec<Routine>, calls: &[usize], of: usize, trouble: &'static str) {
        for &c in calls {
            let Called { name, of: function, number, calls, .. } = &self.called[c];
            if self.is_extern_number(*number) { continue }
            let part = self.called[c].part();
            if find(all, &part, *number).is_some() { continue }
            self.add_called(all, calls, of, if trouble.is_empty() { CALLS } else { trouble });
            all.push(Routine { name: routines::symbol(function), part, about: format!("The code of `{name}`."), number: *number, calls: calls.clone(), of, trouble, ..Routine::default() })
        }
    }

    /// Why there is no proof for the bytes that the compiler has made.
    pub(super) fn unproved(&self, questions: &Questions, exports: &[Export<'_>], e: &io::Error) -> io::Error {
        let e = e.to_string();
        match self.routines.iter().max_by_key(|r| r.code.len()) {
            Some(r) if e.contains("ran out of steps") => {
                questions.too_large(self, r);
                refusal(&exports[r.of], &too_long(&format!("`{}` with {} bytes of code", r.name, r.code.len())))
            }
            _ => io::Error::other(format!("the kernel doesn't accept the proof about this code, which is a mistake in Heather:\n{e}")),
        }
    }

    /// All native code that a pure term made by `by read` calls itself. What that calls is found, too.
    pub(super) fn callees(&mut self, trial: &mut Elaborated<'_>, i: usize, field: usize) -> Option<Vec<usize>> {
        let direct = needs(trial, trial.body(i)?, field)?;
        direct.into_iter().map(|need| self.callee(trial, need)).collect()
    }

    pub(super) fn callee(&mut self, trial: &mut Elaborated<'_>, Need { id, name, of }: Need) -> Option<usize> {
        if let Some(at) = self.called.iter().position(|c| c.id == id) { return Some(at) }
        let code = trial.imported_value(id, &mut Fuel::new(STEPS)).ok()?;
        // A function calls only what has code already, so this ends.
        let (needs, leaves, enters) = (needs(trial, &code, NEEDS)?, leaves(trial, &code), enters(trial, &code).is_some());
        let calls = needs.into_iter().map(|need| self.callee(trial, need)).collect::<Option<Vec<_>>>()?;
        let direct_needs = calls.iter().map(|&c| DirectNeed::Called(c)).collect();
        self.called.push(Called { id, name, of, number: number(&code), is_on: false, calls, direct_needs, leaves, enters });
        Some(self.called.len() - 1)
    }

    /// Resolve all direct and transitive dependencies (`LinkedCode`, `LinkedCodeOn`, `HasForeign`)
    /// of a `Native` or `NativeOn` term, registering any discovered `extern C fn` into `self.externs`.
    pub(super) fn resolve_needs(
        &mut self,
        trial: &mut Elaborated<'_>,
        body: &Expr,
        is_on: bool,
        owner_expr: &str,
        extern_c_decls: &[ExternCDecl],
        exports: &[String],
    ) -> Result<(Vec<usize>, Vec<DirectNeed>), String> {
        let field = if is_on { NEEDS_ON } else { NEEDS };
        let parsed = parse_needs(trial, body, field, is_on)
            .ok_or_else(|| "the reader's answer isn't code".to_owned())?;
        let mut calls = Vec::new();
        let mut direct_needs = Vec::with_capacity(parsed.len());
        for entry in parsed {
            match entry {
                ParsedNeed::Native { id, name, of, is_on: callee_on } => {
                    let idx = self.callee_with_foreigns(trial, Need { id, name, of }, callee_on, extern_c_decls, exports)?;
                    calls.push(idx);
                    direct_needs.push(DirectNeed::Called(idx));
                }
                ParsedNeed::Foreign { number, spec_idx, params, ways } => {
                    let ext_idx = self.register_c_extern(number, owner_expr, spec_idx, (params, ways), extern_c_decls, exports)?;
                    direct_needs.push(DirectNeed::Foreign(ext_idx));
                }
            }
        }
        Ok((calls, direct_needs))
    }

    fn callee_with_foreigns(
        &mut self,
        trial: &mut Elaborated<'_>,
        Need { id, name, of }: Need,
        is_on: bool,
        extern_c_decls: &[ExternCDecl],
        exports: &[String],
    ) -> Result<usize, String> {
        if let Some(at) = self.called.iter().position(|c| c.id == id) { return Ok(at) }
        let code = trial.imported_value(id, &mut Fuel::new(STEPS)).map_err(|_| "the reader's answer isn't code".to_owned())?;
        let (leaves_flag, enters_flag) = if is_on {
            (false, false)
        } else {
            (leaves(trial, &code), enters(trial, &code).is_some())
        };
        let (calls, direct_needs) = self.resolve_needs(trial, &code, is_on, &name, extern_c_decls, exports)?;
        self.called.push(Called {
            id,
            name,
            of,
            number: number(&code),
            is_on,
            calls,
            direct_needs,
            leaves: leaves_flag,
            enters: enters_flag,
        });
        Ok(self.called.len() - 1)
    }

    fn register_c_extern(
        &mut self,
        number: u64,
        owner_expr: &str,
        spec_idx: usize,
        (params, ways): (Vec<Type>, Vec<Vec<Type>>),
        extern_c_decls: &[ExternCDecl],
        exports: &[String],
    ) -> Result<usize, String> {
        if let Some(idx) = self.externs.iter().position(|e| e.number == Some(number)) {
            return Ok(idx);
        }
        let decl = extern_c_decls
            .iter()
            .find(|d| d.number == number)
            .ok_or_else(|| format!("internal error: `extern C fn` routine #{number} was not found among loaded declarations"))?;
        if exports.iter().any(|e| short(e) == decl.symbol) {
            return Err(format!("`extern C fn` symbol `{}` collides with an exported function of the same name", decl.symbol));
        }
        if let Some(other) = self.externs.iter().find(|e| e.symbol == decl.symbol) {
            return Err(format!("`extern C fn` `{}` and `{}` both bind ELF symbol `{}`", other.path, decl.path, decl.symbol));
        }
        let foreign_idx = self.externs.iter().filter(|e| e.is_c()).count();
        let ways_len = ways.len();
        let index = self.externs.len();
        let (display_path, display_sig) = if decl.public {
            (decl.path.clone(), decl.signature.clone())
        } else {
            let tail = decl
                .signature
                .find('(')
                .or_else(|| decl.signature.find('→'))
                .map_or("", |at| &decl.signature[at..]);
            (
                format!("{}::<private>", decl.module),
                format!("priv extern C fn \"{}\" {tail}", decl.symbol).trim_end().to_owned(),
            )
        };
        self.externs.push(ExternInfo {
            index,
            symbol: decl.symbol.clone(),
            path: display_path,
            number: Some(number),
            kind: ExternKind::C {
                owner_expr: owner_expr.to_owned(),
                spec_idx,
                foreign_idx,
                signature: display_sig,
                params,
                ways,
                wrap: None,
                return_checks: vec![],
                untested_returns: vec![],
            },
            wrote: vec![],
            back: (0..ways_len).map(|_| Some(vec![])).collect(),
        });
        Ok(index)
    }
}

/// What was made before from the same files, or what `make` makes now. Whoever measures wants to
/// see it made. `questions` says what is asked with these routines, and first with none chosen.
pub(super) fn once<const N: usize>(workspace: &Workspace, exports: &[Export<'_>], wanted: &str, questions: impl Fn(&Choice) -> Result<Questions, String>,
    make: impl FnOnce(&dyn Fn(&Choice) -> Result<Questions, String>) -> Result<[Vec<u8>; N], String>) -> Result<[Vec<u8>; N], String>
{
    let first = questions(&Choice::default())?;
    let identity = if trace::on() { None } else { first.identity(exports, wanted) };
    if let Some(files) = identity.and_then(|of| heather_k1_modules::kept(&workspace.library, &of)).and_then(|files| files.try_into().ok()) { return Ok(files) }
    let first = RefCell::new(Some(first));
    let made = make(&|choice| first.take().map_or_else(|| questions(choice), Ok))?;
    if let Some(of) = identity { heather_k1_modules::keep(&workspace.library, &of, &made.each_ref().map(|file| &file[..])) }
    Ok(made)
}

/// The name without its namespaces.
pub(in crate::build) fn short(name: &str) -> &str {
    // The types that a function is for have paths of their own, as in `RoomVec::pushed<std::core::u8>`.
    let at = name.split('<').next().unwrap().rfind("::").map_or(0, |i| i + 2);
    &name[at..]
}

/// Let the kernel check some declarations with the compiler at hand. `--timings` shows each question.
pub(super) fn ask<'c>(client: &'c Client<'_>, about: &str, source: &str) -> io::Result<Elaborated<'c>> {
    let _phase = trace::phase_of("question", about);
    client.elaborate(source)
}

/// Like [`ask`], ensuring the `native` and `spec` registration tables are loaded for call-graph probing.
pub(super) fn ask_native<'c>(client: &'c Client<'_>, about: &str, source: &str) -> io::Result<Elaborated<'c>> {
    let _phase = trace::phase_of("question", about);
    client.elaborate_native(source)
}

/// Compile the functions, put them in an object file, and have the kernel
/// check the proof about it.
pub(super) fn make_with<'a>(workspace: &Workspace, exports: &[Export<'a>], wishes: Wishes<'_>, questions: &dyn Fn(&Choice) -> Result<Questions, String>) -> Result<Made<'a>, String> {
    let probe = |questions: &Questions| -> Option<String> {
        let mut decls = String::new();
        for (i, (export, module)) in exports.iter().zip(&questions.modules).enumerate() {
            let (signature, _) = questions.source(export, module).ok()?;
            let path = format!("{module}::{}", export.name);
            let term = asked(&path, &signature);
            decls += &format!("    fn probe_{i} → {term} = {term} {{ Refl() }}\n");
        }
        for (j, ext) in questions.externs.iter().enumerate() {
            let term = if ext.called { format!("{}()", ext.path) } else { ext.path.clone() };
            decls += &format!("    fn probe_ext_{j} → {term} = {term} {{ Refl() }}\n");
        }
        (!decls.is_empty()).then_some(decls)
    };
    routines::choosing(workspace, questions, probe, |questions, client| {
        if let Some(name) = wishes.without {
            let mut trial = ask(client, "find the rule", &questions.question(&format!("{}    fn fewer → Nat {{ 1 * (rules.len() + 1) }}\n    fn all → Nat {{ 1 * ((by rules: Native::Optimize::Rules).len() + 1) }}\n", questions.rules)))?;
            let fewer = trial.find("Proof::fewer").ok_or_else(|| io::Error::other("the compiler gave no answer"))?;
            let all = trial.find("Proof::all").ok_or_else(|| io::Error::other("the compiler gave no answer"))?;
            if text(&mut trial, all).map_err(io::Error::other)? == text(&mut trial, fewer).map_err(io::Error::other)? { return Err(io::Error::other(format!("--without={name}: no rule has this name. `--report=NAME` prints the whole names of those that were used"))) }
        }
        // First let the kernel work out what the bytes are.
        let mut code = Code::default();
        let mut functions = exports.iter().zip(&questions.modules).map(|(export, module)| questions.read(client, export, module, &mut code)).collect::<io::Result<Vec<_>>>()?;
        questions.read_externs(client, &mut code)?;
        questions.analyze_c_extern_returns(client, &mut code)?;
        let mut natives_src: String = functions.iter().map(|f| natives(f, &code)).collect();
        for ext in &code.externs { natives_src += &ext.native_decls(); }
        let mut begin_trial = questions.begin(client, natives_src)?;
        resources::check(questions, client, exports, &functions, &code, &mut begin_trial)?;
        questions.read_extern_facts(client, &mut code)?;
        questions.compile_all(client, exports, &functions, &mut code)?;
        questions.separate(client, exports, &mut functions, &mut code)?;
        let has_externs = !code.externs.is_empty();
        let has_wraps = code.has_wraps();
        if has_wraps {
            let mut probe_defs = definitions(&functions, &code);
            probe_defs += &code.foreigns_def();
            probe_defs += &code.externs_def();
            probe_defs += &code.wraps_def();
            probe_defs += "    fn stub_starts_outcome → Nat { Native::foreign_stub_starts_outcome(all, exports, externs, wraps) }\n";
            let mut stub_trial = ask(client, "locate foreign wrapper stubs", &questions.question(&probe_defs))?;
            let idx = stub_trial.find("Proof::stub_starts_outcome").ok_or_else(|| io::Error::other("the compiler gave no answer about foreign wrapper stubs"))?;
            let raw = text(&mut stub_trial, idx).map_err(io::Error::other)?;
            let (chunks, rem) = raw.as_chunks::<4>();
            if !rem.is_empty() {
                return Err(io::Error::other("the compiler gave invalid foreign wrapper stub offsets"));
            }
            let stub_starts: Vec<u32> = chunks.iter().map(|c| u32::from_le_bytes(*c)).collect();
            code.stamp_extern_relas(&functions, &stub_starts)?;
        } else {
            code.stamp_extern_relas(&functions, &[])?;
        }
        let has_c = code.has_c_externs();
        let reports = if wishes.report { questions.reports(client, &functions, &code) } else { vec![] };
        let mut definitions = definitions(&functions, &code);
        if has_externs {
            definitions += &code.foreigns_def();
            definitions += &code.externs_def();
            if has_wraps {
                definitions += &code.wraps_def();
            }
            if has_c {
                definitions += &code.foreign_docs_def();
            }
        }
        let mut outcomes = if has_externs {
            String::new()
        } else {
            String::from("    fn exports_outcome → Nat { Native::exports_outcome(all, exports) }\n")
        };
        let externs_spec: Vec<_> = wishes.externs.iter().map(|e| (e.name, e.symbol)).collect();
        let receipt = wishes.want_note.then(|| {
            if externs_spec.is_empty() {
                questions.source_receipt(exports, &format!("object {:?}", wishes.without))
            } else {
                questions.source_receipt(exports, &format!("object {:?} externs {:?}", wishes.without, externs_spec))
            }
        });
        definitions += &header_entries(&functions);
        let res_doc = questions.resource_doc.borrow();
        let has_res_doc = res_doc.is_some();
        if let Some(doc) = res_doc.as_ref()
            && (wishes.want_contract || wishes.want_note)
        {
            definitions += &format!(
                "    // Summary of whole-program resource verification and trusted `register resource_primitive` leaves.\n    fn resource_doc → Native::Contract::ResourceDoc {{ {} }}\n\n",
                doc.written(),
            );
        }
        drop(res_doc);
        if has_externs {
            let (wrap_bytes_expr, wrap_plt32_expr) = if has_wraps {
                ("Native::wraps_text_bytes(all, exports, externs, wraps)", "Native::wraps_plt32_count(all, exports, externs, wraps)")
            } else {
                ("0", "0")
            };
            let foreigns_expr = if has_c { "foreign_docs" } else { "[]" };
            if let Some(receipt) = &receipt {
                let file_call = if has_wraps {
                    format!(
                        "Native::file_outcome_ext_w_with_extras(all, exports, externs, wraps, Native::note_extras(Native::Contract::heather_notes(note_payload_val, Some({}))))",
                        text_literal(receipt),
                    )
                } else {
                    format!(
                        "Native::file_outcome_ext_with_extras(all, exports, externs, Native::note_extras(Native::Contract::heather_notes(note_payload_val, Some({}))))",
                        text_literal(receipt),
                    )
                };
                let note_call = if has_res_doc {
                    format!(
                        "Native::Contract::object_note_payload_ext_with_resources(all, Native::Header::resolve_entries_ext(all, header_entries), {wrap_bytes_expr}, {wrap_plt32_expr}, {foreigns_expr}, resource_doc)"
                    )
                } else if has_c {
                    format!(
                        "Native::Contract::object_note_payload_ext(all, Native::Header::resolve_entries_ext(all, header_entries), {wrap_bytes_expr}, {wrap_plt32_expr}, foreign_docs)"
                    )
                } else {
                    "Native::Contract::object_note_payload(all, Native::Header::resolve_entries_ext(all, header_entries))".into()
                };
                outcomes += &format!(
                    "    fn note_payload_val → List<u8> {{ {note_call} }}\n    fn note_payload_outcome → Nat {{ Native::answer(note_payload_val) }}\n    fn file_outcome → Nat {{ {file_call} }}\n"
                );
            } else if has_wraps {
                outcomes += "    fn file_outcome → Nat { Native::file_outcome_ext_w(all, exports, externs, wraps) }\n";
            } else {
                outcomes += "    fn file_outcome → Nat { Native::file_outcome_ext(all, exports, externs) }\n";
            }
            if has_c {
                outcomes += "    fn header_outcome → Nat { Native::header_outcome_ext_foreigns(all, header_entries, foreign_docs) }\n";
                if wishes.want_rust {
                    outcomes += "    fn rust_outcome → Nat { Native::rust_outcome_ext_foreigns(all, header_entries, foreign_docs) }\n";
                }
                if wishes.want_contract {
                    if has_res_doc {
                        outcomes += &format!(
                            "    fn contract_outcome → Nat {{ Native::answer(Native::Contract::render_object_contract_ext_with_resources(all, Native::Header::resolve_entries_ext(all, header_entries), {wrap_bytes_expr}, {wrap_plt32_expr}, foreign_docs, resource_doc)) }}\n"
                        );
                    } else {
                        outcomes += &format!(
                            "    fn contract_outcome → Nat {{ Native::answer(Native::Contract::render_object_contract_ext(all, Native::Header::resolve_entries_ext(all, header_entries), {wrap_bytes_expr}, {wrap_plt32_expr}, foreign_docs)) }}\n"
                        );
                    }
                }
            } else {
                outcomes += "    fn header_outcome → Nat { Native::header_outcome_ext(all, header_entries) }\n";
                if wishes.want_rust {
                    outcomes += "    fn rust_outcome → Nat { Native::rust_outcome_ext(all, header_entries) }\n";
                }
                if wishes.want_contract {
                    if has_res_doc {
                        outcomes += "    fn contract_outcome → Nat { Native::answer(Native::Contract::render_object_contract_ext_with_resources(all, Native::Header::resolve_entries_ext(all, header_entries), 0, 0, [], resource_doc)) }\n";
                    } else {
                        outcomes += "    fn contract_outcome → Nat { Native::answer(Native::Contract::render_object_contract(all, Native::Header::resolve_entries_ext(all, header_entries))) }\n";
                    }
                }
            }
        } else {
            if let Some(receipt) = &receipt {
                let note_expr = if has_res_doc {
                    "Native::Contract::object_note_payload_ext_with_resources(all, Native::Header::resolve_entries(all, header_entries), 0, 0, [], resource_doc)"
                } else {
                    "Native::Contract::object_contents_note_payload(all, header_entries)"
                };
                outcomes += &format!(
                    "    fn note_payload_val → List<u8> {{ {note_expr} }}\n    fn note_payload_outcome → Nat {{ Native::answer(note_payload_val) }}\n    fn file_outcome → Nat {{ Native::file_outcome_with_extras(all, exports, Native::note_extras(Native::Contract::heather_notes(note_payload_val, Some({})))) }}\n",
                    text_literal(receipt),
                );
            } else {
                outcomes += "    fn file_outcome → Nat { Native::file_outcome(all, exports) }\n";
            }
            outcomes += "    fn header_outcome → Nat { Native::header_outcome(all, header_entries) }\n";
            if wishes.want_rust {
                outcomes += "    fn rust_outcome → Nat { Native::rust_outcome(all, header_entries) }\n";
            }
            if wishes.want_contract {
                if has_res_doc {
                    outcomes += "    fn contract_outcome → Nat { Native::Contract::object_contract_ext_with_resources_outcome(all, header_entries, 0, 0, [], resource_doc) }\n";
                } else {
                    outcomes += "    fn contract_outcome → Nat { Native::Contract::object_contract_outcome(all, header_entries) }\n";
                }
            }
        }
        let mut trial = ask(client, "put the file together", &questions.question(&format!("{definitions}{outcomes}")))?;
        let mut outcome = |name| {
            let idx = trial.find(name).ok_or_else(|| io::Error::other("the compiler gave no answer"))?;
            text(&mut trial, idx).map_err(io::Error::other)
        };
        let stacks = if has_externs { vec![] } else { outcome("Proof::exports_outcome")? };
        let (object, header_outcome) = (outcome("Proof::file_outcome")?, outcome("Proof::header_outcome")?);
        if object.is_empty() { return Err(io::Error::other("an object file can't hold these functions: their names or sizes don't fit")) }
        let header = decode_binding(&header_outcome, &functions, exports, false)?;
        let rust = if wishes.want_rust {
            Some(decode_binding(&outcome("Proof::rust_outcome")?, &functions, exports, true)?)
        } else {
            None
        };
        let contract = if wishes.want_contract { Some(outcome("Proof::contract_outcome")?) } else { None };
        let note_payload = if wishes.want_note { Some(outcome("Proof::note_payload_outcome")?) } else { None };
        let archive = if let Some(member) = wishes.archive_member {
            let member_lit = short_literal(member);
            let mut arc_trial = ask(
                client,
                "pack the static archive",
                &questions.question(&format!("    fn archive_outcome → Nat {{ Native::archive_outcome({member_lit}, {}) }}\n", literal(&object))),
            )?;
            let idx = arc_trial.find("Proof::archive_outcome").ok_or_else(|| io::Error::other("the compiler gave no answer about the archive"))?;
            match &text(&mut arc_trial, idx).map_err(io::Error::other)?[..] {
                [1, bytes @ ..] => Some(bytes.to_vec()),
                _ => return Err(io::Error::other(format!("cannot pack `{member}` into a static archive"))),
            }
        } else {
            None
        };
        if !has_externs {
            let mut stacks = &stacks[..];
            for f in &mut functions { f.answer.read(&mut stacks).ok_or_else(|| io::Error::other("the compiler gave no answer"))? }
        }

        // Then have it check that they are, and what follows from that.
        let proof = proof(
            questions,
            &definitions,
            &functions,
            &code,
            Artifacts {
                object: &object,
                header: &header,
                rust: rust.as_deref(),
                contract: contract.as_deref(),
                note: note_payload.as_deref().zip(receipt.as_deref()),
                archive: wishes.archive_member.zip(archive.as_deref()),
            },
        );
        ask(client, "check the proof", &proof).map_err(|e| code.unproved(questions, exports, &e))?;
        let [foreign_tested, foreign_assumed] = code.foreign_report_notes();
        Ok(Made { functions, object, header, rust, contract, archive, proof: questions.alone(proof), reports, foreign_tested, foreign_assumed })
    })
}

/// Decode the bytes returned by `Native::header_outcome` or `Native::rust_outcome`.
fn decode_binding(bytes: &[u8], functions: &[Compiled<'_>], exports: &[Export<'_>], for_rust: bool) -> io::Result<Vec<u8>> {
    let what = if for_rust { "Rust bindings" } else { "header" };
    let by_name = |name: &str| {
        functions.iter().zip(exports).find(|(f, _)| f.name == name).map_or(&exports[0], |(_, e)| e)
    };
    let by_ctor = |name: &str| {
        functions.iter().zip(exports)
            .rfind(|(f, _)| f.ways.len() > 1 && f.ways.iter().any(|(c, _)| format!("{}_{c}", f.name) == name))
            .map(|(_, e)| e)
    };
    match bytes {
        [1, emitted @ ..] => Ok(emitted.to_vec()),
        [0, 1, rest @ ..] => {
            let bad = String::from_utf8_lossy(rest);
            if let Some(export) = by_ctor(&bad) {
                Err(refusal(export, &format!("the {what} needs the name `{bad}` for a constructor of its result, and C names have only letters, digits and `_`")))
            } else {
                Err(refusal(by_name(&bad), "C names have only letters, digits and `_`. Rename the function"))
            }
        }
        [0, 2, rest @ ..] => {
            let bad = String::from_utf8_lossy(rest);
            Err(refusal(by_name(&bad), "C has another meaning for this name. Rename the function"))
        }
        [0, 3, rest @ ..] => {
            let bad = String::from_utf8_lossy(rest);
            Err(refusal(by_name(&bad), &format!("the C library already uses `{bad}`. Rename the function")))
        }
        [0, 4, rest @ ..] => {
            let bad = String::from_utf8_lossy(rest);
            if let Some(export) = by_ctor(&bad) {
                Err(refusal(export, &format!("the {what} would have `{bad}` twice, once for a constructor of its result. Rename one of them")))
            } else if for_rust {
                let export = functions.iter().zip(exports).rfind(|(f, _)| f.name == &*bad || format!("{}_", f.name) == *bad).map_or(&exports[0], |(_, e)| e);
                Err(io::Error::other((export.refuse)(&format!("two exports both become `{bad}` in Rust, and Rust needs different names"))))
            } else {
                let export = functions.iter().zip(exports).rfind(|(f, _)| f.name == &*bad).map_or(&exports[0], |(_, e)| e);
                Err(io::Error::other((export.refuse)(&format!("two exports are called {bad}, and C needs different names"))))
            }
        }
        [0, 5, rest @ ..] => {
            let name = String::from_utf8_lossy(rest);
            Err(refusal(by_name(&name), &format!("the {what} parameters do not match the compiled routine, which is a mistake in Heather")))
        }
        [0, 6, rest @ ..] => {
            let name = String::from_utf8_lossy(rest);
            Err(refusal(by_name(&name), "the constructor names do not match the compiled return type, which is a mistake in Heather"))
        }
        [0, 7, many, rest @ ..] => {
            let mut rest = rest;
            let words = number_in(&mut rest).ok_or_else(|| io::Error::other(format!("the compiler gave no answer about the {what}")))?;
            let name = String::from_utf8_lossy(rest);
            let why = if *many != 0 {
                format!("its result takes {words} words and the number of the constructor, and C can receive two words in all")
            } else {
                format!("its result takes {words} words, and C can receive two")
            };
            Err(refusal(by_name(&name), &why))
        }
        _ => Err(io::Error::other(format!("the compiler gave no answer about the {what}"))),
    }
}

/// Functions in an object file, which the kernel has checked.
pub(crate) struct Made<'a> {
    pub functions: Vec<Compiled<'a>>,
    object: Vec<u8>,
    header: Vec<u8>,
    rust: Option<Vec<u8>>,
    contract: Option<Vec<u8>>,
    archive: Option<Vec<u8>>,
    proof: String,
    reports: Vec<Result<Report, String>>,
    foreign_tested: String,
    foreign_assumed: String,
}

/// The object file, the header, optional Rust bindings, contract, archive, and the proof.
pub(in crate::build) fn build(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'_>], wishes: Wishes<'_>) -> Result<Output, String> {
    if wishes.report { return build_anew(workspace, exports, wishes, &|choice| wishes.questions(roots, exports, choice)) }
    let wanted = if wishes.externs.is_empty() {
        format!(
            "object-v2 {} {} {} {} {:?} {:?}",
            wishes.keep_proof, wishes.want_rust, wishes.want_contract, wishes.want_note, wishes.archive_member, wishes.without,
        )
    } else {
        let exts: Vec<_> = wishes.externs.iter().map(|e| (e.name, e.symbol)).collect();
        format!(
            "object-v2 {} {} {} {} {:?} {:?} externs {:?}",
            wishes.keep_proof, wishes.want_rust, wishes.want_contract, wishes.want_note, wishes.archive_member, wishes.without, exts,
        )
    };
    let mut kept = once(workspace, exports, &wanted, |choice| wishes.questions(roots, exports, choice), |questions| {
        let made = build_anew(workspace, exports, wishes, questions)?;
        Ok([
            made.object,
            made.archive,
            made.header.into(),
            made.rust.into(),
            made.contract.into(),
            made.proof.into(),
            made.tested.into(),
            made.assumed.into(),
            made.foreign_tested.into(),
            made.foreign_assumed.into(),
        ])
    })?.into_iter();
    let object = kept.next().unwrap();
    let archive = kept.next().unwrap();
    let [header, rust, contract, proof, tested, assumed, foreign_tested, foreign_assumed] = [(); 8].map(|()| String::from_utf8(kept.next().unwrap()));
    let odd = |_| "what the cache has of this build isn't text".to_owned();
    Ok(Output {
        object,
        archive,
        header: header.map_err(odd)?,
        rust: rust.map_err(odd)?,
        contract: contract.map_err(odd)?,
        proof: proof.map_err(odd)?,
        reports: vec![],
        tested: tested.map_err(odd)?,
        assumed: assumed.map_err(odd)?,
        foreign_tested: foreign_tested.map_err(odd)?,
        foreign_assumed: foreign_assumed.map_err(odd)?,
    })
}

pub(super) fn build_anew(workspace: &Workspace, exports: &[Export<'_>], wishes: Wishes<'_>, questions: &dyn Fn(&Choice) -> Result<Questions, String>) -> Result<Output, String> {
    let made = make_with(workspace, exports, wishes, questions)?;
    let header = String::from_utf8(made.header).map_err(|_| "the header the compiler made isn't text".to_owned())?;
    let rust = match made.rust {
        Some(bytes) => String::from_utf8(bytes).map_err(|_| "the Rust bindings the compiler made aren't text".to_owned())?,
        None => String::new(),
    };
    let contract = match made.contract {
        Some(bytes) => String::from_utf8(bytes).map_err(|_| "the contract the compiler made isn't text".to_owned())?,
        None => String::new(),
    };
    let archive = made.archive.unwrap_or_default();
    let about: Vec<_> = made.functions.iter().map(Compiled::report_notes).collect();
    let [tested, assumed] = [0, 1].map(|i| {
        made.functions.iter().zip(&about).filter(|(_, a)| !a[i].is_empty()).map(|(f, a)| format!("\n  {}: {}", f.name, a[i].join("; "))).collect()
    });
    Ok(Output {
        header,
        rust,
        contract,
        archive,
        tested,
        assumed,
        foreign_tested: made.foreign_tested,
        foreign_assumed: made.foreign_assumed,
        reports: made.reports,
        object: made.object,
        proof: made.proof,
    })
}

/// `reports` has what the optimizer says about each function, if someone asked.
pub(in crate::build) struct Output {
    pub object: Vec<u8>,
    pub archive: Vec<u8>,
    pub header: String,
    pub rust: String,
    pub contract: String,
    pub proof: String,
    pub reports: Vec<Result<Report, String>>,
    tested: String,
    assumed: String,
    foreign_tested: String,
    foreign_assumed: String,
}

/// What was made, and what someone who uses it can rely on.
pub(in crate::build) fn report(made: &Output, count: usize) -> String {
    let these = if count == 1 { "the function in the object file does what the one in Heather says" } else { "the functions in the object file do what the ones in Heather say" };
    let proved = if made.foreign_assumed.is_empty() { "Proved" } else { "Proved (assuming the external C axioms below)" };
    let tested = if made.tested.is_empty() { String::new() } else { format!("\nTested at each call, which stops the program if it doesn't hold:{}", made.tested) };
    let assumed = if made.assumed.is_empty() { String::new() } else { format!("\nAssumed about the caller:{}", made.assumed) };
    let foreign_tested = if made.foreign_tested.is_empty() { String::new() } else { format!("\nChecked after each external C call, trapping with SIGILL if it doesn't hold:{}", made.foreign_tested) };
    let foreign_assumed = if made.foreign_assumed.is_empty() { String::new() } else { format!("\nAssumed about imported external C functions (axioms, not proved by Heather):{}", made.foreign_assumed) };
    let rust_note = if made.rust.is_empty() { "" } else { ", and the Rust bindings match the Rust #[repr(C)]/System V ABI" };
    let archive_note = if made.archive.is_empty() { "" } else { ", and the static archive symbol table matches the exported symbols" };
    format!("{TARGET}\n{proved}: {these}, for all arguments, and the header matches the C99/System V ABI{rust_note}{archive_note}.\ndocs/trust-base.md lists what is assumed about the C compiler, the linker and the system.{tested}{assumed}{foreign_tested}{foreign_assumed}")
}

impl Answer {
    /// Take one function off what `Native::exports_outcome` says.
    pub(super) fn read(&mut self, bytes: &mut &[u8]) -> Option<()> {
        let fixed = byte(bytes)? == 1;
        self.below = fixed.then_some(number_in(bytes)?);
        Some(())
    }
}

// Where the terms made by `by read` have these fields. The types come first.
pub(super) const ROUTINE: usize = 2;
pub(super) const CODE: usize = 4;
pub(super) const NEEDS: usize = 5;
pub(super) const NEEDS_ON: usize = 6;
pub(super) const GUARD_NEEDS: usize = 6;
pub(super) const TESTED: usize = 8;
pub(super) const OPEN: usize = 11;

/// A list of bits in a term made by `by read`.
pub(super) fn bits(trial: &Elaborated<'_>, term: &Expr, field: usize) -> Option<Vec<bool>> {
    let (mut rest, mut out) = (term.spine().1.get(field)?.clone(), Vec::new());
    loop {
        let (_, args) = rest.spine();
        let [_, bit, more] = &args[..] else { return Some(out) };
        let Node::Const(id, _) = &**bit else { return None };
        out.push(trial.import(*id)?.name.ends_with("true"));
        rest = more.clone();
    }
}

// For a program, the step that puts the memory in is in native/with_memory.rs.
pub(super) const NO_HEAP: &str = "it takes blocks of memory, as `Slots::new` does. A program with a `main` gets memory from Linux for them, and an object file has none";

/// Whether the code in a term made by `by read` takes blocks, changes them or reads them: the operation is `Op::owning`.
pub(super) fn takes_blocks(trial: &Elaborated<'_>, code: &Expr) -> bool {
    let (mut todo, mut seen) = (code.spine().1.get(CODE).cloned().into_iter().collect::<Vec<_>>(), HashSet::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(&raw const *e) { continue }
        if let Node::Const(id, _) = &*e && trial.import(*id).is_some_and(|s| s.module == "native::op" && s.name == "Native::owning") { return true }
        let _ = e.map(&mut todo, |todo, x, _| { todo.push(x.clone()); Ok(x.clone()) }, |_, l| Ok(l.clone()));
    }
    false
}

/// The number of the routine in a term made by `by read`.
pub(super) fn number(code: &Expr) -> Option<u64> {
    let routine = code.spine().1.get(ROUTINE)?.clone();
    let (_, fields) = routine.spine();
    match &**fields.first()? { &Node::NatLit(n) => Some(n), _ => None }
}

/// Native code that other code calls: the number and the name of its constant,
/// and the function that it is the code of.
pub(super) struct Need { pub(super) id: u32, pub(super) name: String, pub(super) of: String }

/// One conjunct in `needs` of a `NativeCode` or `NativeCodeOn` term.
pub(super) enum ParsedNeed {
    Native { id: u32, name: String, of: String, is_on: bool },
    Foreign { number: u64, spec_idx: usize, params: Vec<Type>, ways: Vec<Vec<Type>> },
}

fn call_head<'a>(trial: &'a Elaborated<'a>, e: &Expr) -> Option<(&'a str, Vec<Expr>)> {
    let (head, args) = e.spine();
    let Node::Const(id, _) = &**head else { return None };
    Some((trial.import(*id)?.name.as_str(), args))
}

fn parse_expr_list(trial: &Elaborated<'_>, mut e: Expr) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    loop {
        let (name, args) = call_head(trial, &e)?;
        if name == "Nil" || name == "List::Nil" { return Some(out) }
        let [_, head, tail] = &args[..] else { return None };
        out.push(head.clone());
        e = tail.clone();
    }
}

fn parse_ty_list(trial: &Elaborated<'_>, e: &Expr) -> Option<Vec<Type>> {
    parse_expr_list(trial, e.clone())?.iter().map(|t| {
        let (name, args) = call_head(trial, t)?;
        let bits = || Some(match call_head(trial, args.first()?)?.0.rsplit("::").next()? {
            "w8" => 8, "w16" => 16, "w32" => 32, "w64" => 64, _ => return None,
        });
        Some(match name.rsplit("::").next()? {
            "bit" => Type::Bit,
            "word" => Type::Word(bits()?),
            "buffer" => Type::Buffer(bits()?),
            _ => return None,
        })
    }).collect()
}

/// Parse `needs` of either a pure `NativeCode` (`λ p => ...`) or a `NativeCodeOn` (`λ fe p => ...`).
pub(super) fn parse_needs(trial: &Elaborated<'_>, code: &Expr, field: usize, is_on: bool) -> Option<Vec<ParsedNeed>> {
    let named = |e: &Expr| {
        let Node::Const(id, _) = &**e else { return None };
        let symbol = trial.import(*id)?;
        Some((*id, format!("{}::{}", symbol.module, symbol.name)))
    };
    if !is_on && let Some(inside) = enters(trial, code) {
        let (id, name) = named(&inside[2])?;
        let of = trial.in_source(&inside[1]).unwrap_or_else(|| name.clone());
        return Some(vec![ParsedNeed::Native { id, name, of, is_on: false }])
    }
    let (_, args) = code.spine();
    let all = if is_on {
        let Node::Lam(_, inner) = &**args.get(field)? else { return None };
        let Node::Lam(_, body) = &**inner else { return None };
        body.clone()
    } else {
        let Node::Lam(_, body) = &**args.get(field)? else { return None };
        body.clone()
    };
    let (mut rest, mut out) = (all, Vec::new());
    if !is_on && leaves(trial, code) { return Some(out) }
    let mut spec_idx = 0usize;
    loop {
        let (_, args) = rest.spine();
        let [one, more] = &args[..] else { return Some(out) };
        let (head, linked) = one.spine();
        let Node::Const(head_id, _) = &**head else { return None };
        match trial.import(*head_id)?.name.as_str() {
            "Native::LinkedCode" => {
                let (id, name) = named(linked.get(2)?)?;
                let of = trial.in_source(&linked[1]).unwrap_or_else(|| name.clone());
                out.push(ParsedNeed::Native { id, name, of, is_on: false });
            }
            "Native::LinkedCodeOn" => {
                let (id, name) = named(linked.get(2)?)?;
                let of = trial.in_source(&linked[1]).unwrap_or_else(|| name.clone());
                out.push(ParsedNeed::Native { id, name, of, is_on: true });
            }
            "Native::HasForeign" => {
                let spec = linked.first()?;
                let (_, spec_fields) = spec.spine();
                let routine = spec_fields.first()?;
                let (_, r_fields) = routine.spine();
                let &Node::NatLit(num) = &**r_fields.first()? else { return None };
                let params = parse_ty_list(trial, r_fields.get(1)?)?;
                let ways = parse_expr_list(trial, r_fields.get(2)?.clone())?
                    .iter()
                    .map(|w| parse_ty_list(trial, w))
                    .collect::<Option<Vec<_>>>()?;
                out.push(ParsedNeed::Foreign { number: num, spec_idx, params, ways });
                spec_idx += 1;
            }
            _ => return None,
        }
        rest = more.clone();
    }
}

/// What a pure term made by `by read` calls. `needs` is a function of the program,
/// and gives pairs that say of each one that the program has it.
pub(super) fn needs(trial: &Elaborated<'_>, code: &Expr, field: usize) -> Option<Vec<Need>> {
    let parsed = parse_needs(trial, code, field, false)?;
    parsed.into_iter().map(|entry| match entry {
        ParsedNeed::Native { id, name, of, is_on: false } => Some(Need { id, name, of }),
        _ => None,
    }).collect()
}

/// What native code says of the routine that it calls through its second entrance, if it is such a
/// call: its type, the function, and its code (`Entered` and `EnteredItems` in lib/native/growing.hthr).
pub(super) fn enters(trial: &Elaborated<'_>, code: &Expr) -> Option<Vec<Expr>> {
    let needs = code.spine().1.get(NEEDS)?.clone();
    let (head, args) = needs.spine();
    let Node::Const(id, _) = &**head else { return None };
    matches!(trial.import(*id)?.name.as_str(), "Native::Entered" | "Native::EnteredItems").then_some(args)
}

/// Whether native code only asks that the program has no routine of its own in the place of one that
/// the compiler doesn't make (lib/native/program.hthr).
pub(super) fn leaves(trial: &Elaborated<'_>, code: &Expr) -> bool {
    let Some(needs) = code.spine().1.get(NEEDS).cloned() else { return false };
    let Node::Lam(_, asked) = &*needs else { return false };
    matches!(&**asked.spine().0, Node::Const(id, _) if trial.import(*id).is_some_and(|s| s.name == "Native::Leaves"))
}

pub(super) const THIS: &str = "this one";

pub(super) fn too_long(what: &str) -> String {
    format!("the kernel has to run the compiler for the proof, and {what} takes more than the {} million steps that one proof may take.\nSplit the function into shorter ones", STEPS / 1_000_000)
}

/// The bytes that a number stands for. It starts with a 1 for those that begin with zeros.
pub(super) fn text(trial: &mut Elaborated<'_>, i: usize) -> Result<Vec<u8>, String> { Ok(text_within(trial, i, STEPS)?.0) }

/// The same with another limit, which is for what no proof is about, and with the steps that the kernel needed.
pub(super) fn text_within(trial: &mut Elaborated<'_>, i: usize, most: u64) -> Result<(Vec<u8>, u64), String> { bytes_of(trial.number(i, most)) }

/// A text that the compiler gives as a number, and the steps that this took.
pub(super) fn bytes_of(answer: heather_k1::Result<Option<Number>>) -> Result<(Vec<u8>, u64), String> {
    let (words, steps) = answer.map_err(|e| match e {
        heather_k1::Error::Fuel => too_long(THIS),
        e => format!("the kernel can't run the compiler on it ({e:?})"),
    })?.ok_or("the compiler gave no answer")?;
    let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    while bytes.last() == Some(&0) { bytes.pop(); }
    bytes.pop();
    bytes.reverse();
    Ok((bytes, steps))
}

// ## What a call passes

/// What a call passes for a parameter. `closed` is a type that mentions no other parameter.
pub(super) enum Passed { These(Vec<Type>), Nothing { closed: bool } }

pub(super) struct Shape { pub(super) passed: Vec<Passed>, pub(super) ways: Vec<(String, Vec<Type>)> }

/// Read it off the term that `by read` made, whose parts are written out.
pub(super) fn shape(trial: &Elaborated<'_>, body: &Expr) -> Option<Shape> {
    let (_, parts) = call_head(trial, body)?;
    let (mut how, mut passed, mut ctx) = (parts.get(3)?.clone(), Vec::new(), Vec::new());
    loop {
        let (name, args) = call_head(trial, &how)?;
        let rest = match name.rsplit("::").next()? {
            "takes" => { passed.push(Passed::These(parse_ty_list(trial, &args[1])?)); &args[6] }
            "knows" => { passed.push(Passed::Nothing { closed: args[0].loose_bvars() == 0 }); &args[4] }
            _ => {
                let ways = parse_expr_list(trial, args[1].clone())?.iter().map(|w| parse_ty_list(trial, w)).collect::<Option<Vec<_>>>()?;
                let ctors = if ways.len() > 1 { trial.constructors_of_in(&ctx, &args[0]) } else { None };
                let names = ctors.filter(|names| names.len() == ways.len()).unwrap_or_else(|| vec![String::new(); ways.len()]);
                return Some(Shape { passed, ways: names.into_iter().zip(ways).collect() })
            }
        };
        let Node::Lam(dom, inner) = &**rest else { return None };
        ctx.push(dom.clone());
        how = inner.clone();
    }
}

/// The functions of a file. Their names include their namespaces.
pub(super) fn functions<'a>(ast: &'a Ast<'a>) -> Vec<(String, DeclId)> {
    pub(super) fn add(ast: &Ast<'_>, ids: &[DeclId], scope: &str, all: &mut Vec<(String, DeclId)>) {
        for &id in ids {
            match &ast[id].kind.item {
                Item::Namespace(n, inner) => add(ast, inner, &format!("{scope}{}::", ast[n.kind]), all),
                Item::Mutual(inner) => add(ast, inner, scope, all),
                Item::Fn(h, ..) => {
                    let qualifier: String = heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect();
                    all.push((format!("{scope}{qualifier}{}", ast[h.name.kind]), id))
                }
                _ => {}
            }
        }
    }
    let mut all = vec![];
    add(ast, &ast.roots, "", &mut all);
    all
}

/// The declaration of a function. Its name includes its namespaces.
pub(super) fn function(ast: &Ast<'_>, name: &str) -> Option<DeclId> { functions(ast).into_iter().find(|f| f.0 == name).map(|f| f.1) }

/// The signature of a function as its source has it, and its parameters: each
/// name, and what was written for it.
pub(super) fn source_of(source: &str, ast: &Ast<'_>, id: DeclId) -> (String, Vec<(String, String)>) {
    let Item::Fn(h, _, body) = &ast[id].kind.item else { unreachable!("`function` finds only these") };
    let text = |from: u32, to: u32| source.get(from as usize..to as usize).unwrap_or("").split_whitespace().collect::<Vec<_>>().join(" ");
    let signature = text(ast[id].span.start, ast[*body].span.start);
    let params = h.params.iter().map(|p| {
        let (name, ty) = (ast[p.kind.name.kind], ast[p.kind.ty].span);
        (name.to_owned(), format!("{name}: {}", text(ty.start, ty.end)))
    }).collect();
    (signature.trim_end_matches('{').trim_end().to_owned(), params)
}

// ## The proof

/// Bytes as Heather writes them. A long string would be a term that is nested
/// as deeply as it has bytes, so there are lines of them.
pub(super) fn literal(bytes: &[u8]) -> String {
    lines(bytes.chunks(32).map(|line| format!("b\"{}\"", line.iter().map(|b| format!("\\x{b:02x}")).collect::<String>())))
}

pub(super) fn lines(each: impl Iterator<Item = String>) -> String { format!("Elf::lines([\n        {}\n    ])", each.collect::<Vec<_>>().join(",\n        ")) }

/// The same for a name, which someone may want to read.
pub(super) fn short_literal(name: &str) -> String {
    let plain = |b: u8| if matches!(b, b' '..=b'~') && !matches!(b, b'"' | b'\\') { char::from(b).to_string() } else { format!("\\x{b:02x}") };
    format!("b\"{}\"", name.bytes().map(plain).collect::<String>())
}

/// Like [`short_literal`], split into `Elf::lines` chunks when long so the term stays shallow.
pub(super) fn text_literal(text: &str) -> String {
    let chunk = |bytes: &[u8]| {
        let plain = |b: u8| if matches!(b, b' '..=b'~') && !matches!(b, b'"' | b'\\') { char::from(b).to_string() } else { format!("\\x{b:02x}") };
        format!("b\"{}\"", bytes.iter().copied().map(plain).collect::<String>())
    };
    if text.len() <= 64 { chunk(text.as_bytes()) } else { format!("Elf::lines([{}])", text.as_bytes().chunks(32).map(chunk).collect::<Vec<_>>().join(", ")) }
}

/// The exports paired with their source signatures, parameters, and constructor names, for the C header.
fn header_entries(functions: &[Compiled<'_>]) -> String {
    let entries: Vec<_> = functions.iter().map(|f| {
        let params: Vec<_> = f.params.iter().map(|p| {
            let passed = if p.erased {
                "None".into()
            } else {
                let types: Vec<_> = p.passed.iter().map(|t| t.written()).collect();
                format!("Some([{}])", types.join(", "))
            };
            format!(
                "Native::Header::ParamDoc::mk({}, {}, {passed}, {})",
                short_literal(&p.name),
                text_literal(&p.text),
                p.text.contains(": &mut "),
            )
        }).collect();
        let ctors: Vec<_> = if f.ways.len() > 1 {
            f.ways.iter().map(|(name, _)| short_literal(name)).collect()
        } else {
            vec![]
        };
        let doc = format!("Native::Header::ExportDoc::mk({}, [{}], [{}])", text_literal(&f.signature), params.join(", "), ctors.join(", "));
        format!("Native::Header::ContentsEntry::mk({}, {:?}, {:?}, {doc})", f.exported(), f.answer.tested, f.answer.open)
    }).collect();
    format!("    // The functions and their source signatures, for the C header.\n    fn header_entries → List<Native::Header::ContentsEntry> {{ [{}] }}\n\n", entries.join(", "))
}

/// The routines of a file, for the last question and for the proof.
pub(super) fn routines(code: &Code) -> String {
    let mut out = code.front();
    out += "    // ## The routines\n    // Each one has the place where it starts, what others have to know of it, and its code.\n";
    for (k, r) in code.routines.iter().enumerate() { out += &format!("    // {}\n    fn routine_{k} → Native::Placed {{ {} }}\n\n", r.about, r.written(&literal(&r.code))) }
    let all: Vec<_> = (0..code.routines.len()).map(|k| format!("routine_{k}")).collect();
    out + &format!("    fn all → Native::Contents {{ Native::Contents::mk(tables, others, [{}], doors) }}\n\n", all.join(", "))
}

/// The same with the names that other files can use.
pub(super) fn definitions(functions: &[Compiled<'_>], code: &Code) -> String {
    let exports: Vec<_> = functions.iter().map(Compiled::exported).collect();
    format!("{}    // The functions that other files can call.\n    fn exports → List<Native::Export> {{ [{}] }}\n\n", routines(code), exports.join(", "))
}

/// A proof for each routine that the compiler makes its bytes, and the term with all of them. More
/// routines make none of these longer. `asks`: whether they may ask the system.
pub(super) fn made(code: &Code, asks: bool) -> (String, String) {
    let count = code.routines.len();
    let each = (0..count).map(|k| format!("    theorem made_{k}: Native::made(Native::Optimize::in_program(rules, Native::routines(all)), others, all.entrances, Native::layout_in({asks}, all), routine_{k}) = true {{ chain(Refl(), Refl()) }}\n\n")).collect();
    (each, format!("{}(){}", (0..count).map(|k| format!("(made_{k}, ")).collect::<String>(), ")".repeat(count)))
}

/// Same as [`made`] for an object file importing external routines (`Native::made_ext`).
fn made_ext(code: &Code) -> (String, String) {
    let count = code.routines.len();
    let each = (0..count).map(|k| format!("    theorem made_{k}: Native::made_ext(Native::Optimize::in_program(rules, Native::routines(all)), others, all, externs, Native::extern_sym_base(all, exports), routine_{k}) = true {{ chain(Refl(), Refl()) }}\n\n")).collect();
    (each, format!("{}(){}", (0..count).map(|k| format!("(made_{k}, ")).collect::<String>(), ")".repeat(count)))
}

/// Same as [`made_ext`] for an object file with local `.text` C-FFI wrapper stubs (`Native::made_ext_w`).
fn made_ext_w(code: &Code) -> (String, String) {
    let count = code.routines.len();
    let each = (0..count).map(|k| format!("    theorem made_{k}: Native::made_ext_w(Native::Optimize::in_program(rules, Native::routines(all)), others, all, externs, Native::extern_sym_base(all, exports), Native::foreign_stubs_base(all, exports), wraps, routine_{k}) = true {{ chain(Refl(), Refl()) }}\n\n")).collect();
    (each, format!("{}(){}", (0..count).map(|k| format!("(made_{k}, ")).collect::<String>(), ")".repeat(count)))
}

/// That the program has all code of some functions, as `link` takes it.
pub(super) fn linked(calls: &[usize]) -> String { format!("{}(){}", calls.iter().map(|c| format!("(called_{c}, ")).collect::<String>(), ")".repeat(calls.len())) }

/// That `(foreign, program)` satisfies every conjunct (`LinkedCode`, `LinkedCodeOn`, `HasForeign`) in order.
pub(super) fn linked_direct(needs: &[DirectNeed]) -> String {
    let items: Vec<String> = needs
        .iter()
        .map(|n| match n {
            DirectNeed::Called(c) => format!("called_{c}"),
            DirectNeed::Foreign(_) => "Native::HasForeign::mk(Refl(), Refl(), Refl(), Refl())".into(),
        })
        .collect();
    format!("{}(){}", items.iter().map(|s| format!("({s}, ")).collect::<String>(), ")".repeat(items.len()))
}

/// The same for each function that others call. The theorems speak of a `program` (and `foreign` when `is_on`).
pub(super) fn links(code: &Code) -> String {
    code.called
        .iter()
        .enumerate()
        .map(|(k, c)| {
            if c.is_on {
                let needs = linked_direct(&c.direct_needs);
                format!(
                    "\n    theorem called_{k}: Native::LinkedCodeOn(_, _, {}, foreign, program) {{ Native::link_on({}, foreign, program, Refl(), {needs}) }}\n",
                    c.name, c.name
                )
            } else {
                let needs = if c.leaves {
                    "Refl()".into()
                } else if c.enters {
                    format!("(Refl(), called_{})", c.calls[0])
                } else {
                    linked(&c.calls)
                };
                format!(
                    "\n    theorem called_{k}: Native::LinkedCode(_, _, {}, program) {{ Native::link({}, program, Refl(), {needs}) }}\n",
                    c.name, c.name
                )
            }
        })
        .collect()
}

/// The emitted artifact byte slices pinned into the proof module.
pub(super) struct Artifacts<'a> {
    pub(super) object: &'a [u8],
    pub(super) header: &'a [u8],
    pub(super) rust: Option<&'a [u8]>,
    pub(super) contract: Option<&'a [u8]>,
    pub(super) note: Option<(&'a [u8], &'a str)>,
    pub(super) archive: Option<(&'a str, &'a [u8])>,
}

pub(super) fn proof(questions: &Questions, definitions: &str, functions: &[Compiled<'_>], code: &Code, artifacts: Artifacts<'_>) -> String {
    if !code.externs.is_empty() {
        return proof_with_externs(questions, definitions, functions, code, artifacts);
    }
    let res_proof = questions.resource_proof.borrow();
    let has_res_doc = questions.resource_doc.borrow().is_some();
    let mut out = format!("// `heather build` wrote this together with an object file. It says what that file is, and\n// `heather check` proves it again.\n{}\nnamespace Proof {{\n{}{}\n{definitions}{res_proof}    // The compiler makes this code.\n", questions.head, questions.natives.borrow(), questions.rules);
    let (each, made) = made(code, false);
    out += &each;
    if let Some((note_payload, receipt)) = artifacts.note {
        let note_proof = if has_res_doc {
            "    theorem note_payload_right: Native::Contract::is_object_note_ext_with_resources(all, header_entries, 0, 0, [], resource_doc, note_payload) = true { chain(Refl(), Refl()) }\n\n    theorem note_payload_is: Native::Contract::object_note_payload_ext_with_resources(all, Native::Header::resolve_entries(all, header_entries), 0, 0, [], resource_doc) = note_payload { Native::Contract::object_note_ext_with_resources_is(all, header_entries, 0, 0, [], resource_doc, note_payload, note_payload_right) }\n\n"
        } else {
            "    theorem note_payload_right: Native::Contract::is_object_note(all, header_entries, note_payload) = true { chain(Refl(), Refl()) }\n\n    theorem note_payload_is: Native::Contract::object_contents_note_payload(all, header_entries) = note_payload { Native::Contract::object_note_is(all, header_entries, note_payload, note_payload_right) }\n\n"
        };
        out += &format!(
            "    // The compact ELF note contract payload and pre-emission source receipt embedded in `.note.heather`.\n    fn note_payload → List<u8> {{ {} }}\n\n{note_proof}    fn notes → List<Elf::Note> {{ Native::Contract::heather_notes(note_payload, Some({})) }}\n\n    // The object file (carrying `.note.heather`).\n    fn file → List<u8> {{ {} }}\n\n    theorem file_right: Native::file_ok_with_extras(all, exports, Native::note_extras(notes), file) = true {{ chain(Refl(), Refl()) }}\n\n    theorem written: Native::FileMadeWithExtras(all, exports, Native::note_extras(notes), file) {{ Native::file_made_with_extras(rules, all, exports, Native::note_extras(notes), file, {made}, file_right) }}\n\n    theorem notes_read: Native::FileNotesRead(notes, file) {{ Native::file_notes_read(written, chain(Refl(), Refl())) }}\n\n",
            literal(note_payload), text_literal(receipt), literal(artifacts.object),
        );
    } else {
        out += &format!("    // The object file.\n    fn file → List<u8> {{ {} }}\n\n    theorem file_right: Native::file_ok(all, exports, file) = true {{ chain(Refl(), Refl()) }}\n\n    theorem written: Native::FileMade(all, exports, file) {{ Native::file_made(rules, all, exports, file, {made}, file_right) }}\n\n", literal(artifacts.object));
    }
    out += &format!("    // The C99 header, emitted and proved against Heather's C99/SysV ABI model.\n    fn header → List<u8> {{ {} }}\n\n    theorem header_right: Native::Header::is_header(all, header_entries, header) = true {{ chain(Refl(), Refl()) }}\n\n    theorem header_valid: Native::Header::HeaderValid(Native::Header::resolve_entries(all, header_entries)) {{ Native::Header::contents_header_ok_valid(all, header_entries, header, Native::Header::header_is(all, header_entries, header, header_right)) }}\n\n    theorem header_abi_sound: Native::CAbi::HeaderAbiSound(Native::Header::resolve_entries(all, header_entries)) {{ Native::CAbi::header_abi_sound(Native::Header::resolve_entries(all, header_entries), header_valid) }}\n\n", literal(artifacts.header));
    if let Some(rust) = artifacts.rust {
        out += &format!("    // The Rust Edition 2024 bindings, emitted and proved against Heather's Rust #[repr(C)] / SysV ABI model.\n    fn rust_bindings → List<u8> {{ {} }}\n\n    theorem rust_right: Native::Rust::is_rust(all, header_entries, rust_bindings) = true {{ chain(Refl(), Refl()) }}\n\n    theorem rust_abi_sound: Native::Rust::RustAbiSound(Native::Header::resolve_entries(all, header_entries)) {{ Native::Rust::contents_rust_abi_sound(all, header_entries, rust_bindings, Native::Rust::rust_is(all, header_entries, rust_bindings, rust_right)) }}\n\n", literal(rust));
    }
    if let Some(contract) = artifacts.contract {
        if has_res_doc {
            out += &format!("    // The system contract, rendered from `all`, `header_entries`, and `resource_doc`.\n    fn contract → List<u8> {{ {} }}\n\n    theorem contract_right: Native::Contract::is_object_contract_ext_with_resources(all, header_entries, 0, 0, [], resource_doc, contract) = true {{ chain(Refl(), Refl()) }}\n\n    theorem contract_is: Native::Contract::render_object_contract_ext_with_resources(all, Native::Header::resolve_entries(all, header_entries), 0, 0, [], resource_doc) = contract {{ Native::Contract::object_contract_ext_with_resources_is(all, header_entries, 0, 0, [], resource_doc, contract, contract_right) }}\n\n", literal(contract));
        } else {
            out += &format!("    // The system contract, rendered from `all` and `header_entries`.\n    fn contract → List<u8> {{ {} }}\n\n    theorem contract_right: Native::Contract::is_object_contract(all, header_entries, contract) = true {{ chain(Refl(), Refl()) }}\n\n    theorem contract_is: Native::Contract::render_object_contents_contract(all, header_entries) = contract {{ Native::Contract::object_contract_is(all, header_entries, contract, contract_right) }}\n\n", literal(contract));
        }
    }
    if let Some((member, archive)) = artifacts.archive {
        let member_lit = short_literal(member);
        out += &format!("    // The static archive, packing `file` with a proved `\"/\"` symbol table.\n    fn archive → List<u8> {{ {} }}\n\n    theorem archive_right: Native::is_archive({member_lit}, file, archive) = true {{ chain(Refl(), Refl()) }}\n\n    theorem archive_symtab_sound: Native::ArchiveSound({member_lit}, file, archive) {{ Native::archive_symtab_sound({member_lit}, file, archive, archive_right) }}\n\n", literal(archive));
    }
    out += "    fn program → Native::Program { Native::program_of(Native::routines(all)) }\n";
    out += &links(code);
    let (exported_fn, exported_tested_fn) = if artifacts.note.is_some() {
        ("exported_with_extras", "exported_tested_with_extras")
    } else {
        ("exported", "exported_tested")
    };
    for (i, f) in functions.iter().enumerate() {
        let name = f.name;
        let stack = f.answer.below.map_or("None".into(), |n| format!("Some({n})"));
        let facts = code.routine(f).expect("compiled").facts();
        let right = format!("Elf::Right::mk({i}, Refl(), Refl(), Refl(), chain(Refl(), Refl()), chain(Refl(), Refl()))");
        let link = format!("Native::link({name}::native, program, Refl(), {})", linked(code.registered(f).map_or(&f.calls, |c| &code.called[c].calls)));
        let (note, tested, by) = match &f.guard {
            None => ("", "Nil".into(), format!("{exported_fn}(written, {name}::native, {right}, {link})")),
            Some(guard) => ("    // If a precondition that is tested doesn't hold, the call stops the program. The list says which are.\n",
                format!("{:?}", guard.tested), format!("{exported_tested_fn}(written, {name}::native, {name}::tests, {right}, {link}, Refl(), {})", linked(&guard.calls))),
        };
        out += &format!("\n    // Whoever links and loads the file and calls `{name}` gets what `{}` returns.\n{note}    theorem {name}::exported: Elf::Exported(file, tables, b\"{name}\", {name}::native, {facts}, {tested}, {stack}) {{ Elf::{by} }}\n", f.path);
    }
    out + "}\n"
}

fn proof_with_externs(questions: &Questions, definitions: &str, functions: &[Compiled<'_>], code: &Code, artifacts: Artifacts<'_>) -> String {
    let has_c = code.has_c_externs();
    let has_wraps = code.has_wraps();
    let mut header_comment = if has_c {
        let mut c = if has_wraps {
            String::from("// `heather build` wrote this together with an object file importing `extern C fn` symbols.\n// Because external C functions are axioms, `heather check --allow-axioms` checks this proof.\n// It establishes `Elf::ExportedWithExternsOnW` (with verified local `.text` C-FFI wrapper stubs in `wraps`)\n// conditioned on each imported C symbol matching its axiom and SysV AMD64 ABI.\n")
        } else {
            String::from("// `heather build` wrote this together with an object file importing `extern C fn` symbols.\n// Because external C functions are axioms, `heather check --allow-axioms` checks this proof.\n// It establishes `Elf::ExportedWithExternsOn` conditioned on each imported C symbol matching its axiom and SysV AMD64 ABI.\n")
        };
        c += "// Imported `extern C fn` assumptions (obey SysV AMD64 ABI, terminate, preserve memory outside `&mut` buffers, satisfy axiom):\n";
        for ext in &code.externs {
            let ExternKind::C { signature, return_checks, untested_returns, .. } = &ext.kind else { continue };
            c += &format!("//   - `{}` (`{}`): `{signature}`\n", ext.symbol, ext.path);
            if !return_checks.is_empty() {
                c += &format!("//       checked after call (ud2 on violation): {}\n", return_checks.join("; "));
            }
            if !untested_returns.is_empty() {
                c += &format!("//       untested return invariants (assumed of C): {}\n", untested_returns.join("; "));
            }
        }
        c
    } else {
        String::from("// `heather build --extern` wrote this together with an object file importing external symbols.\n// It establishes `Elf::ExportedWithExterns` so downstream proofs can compose `.o` files with zero axioms.\n")
    };
    let _ = &mut header_comment;
    let res_proof = questions.resource_proof.borrow();
    let has_res_doc = questions.resource_doc.borrow().is_some();
    let mut out = format!("{header_comment}{}\nnamespace Proof {{\n{}{}\n{definitions}{res_proof}    // The compiler makes this code (with `R_X86_64_PLT32` relocations for `externs`).\n", questions.head, questions.natives.borrow(), questions.rules);
    let (each, made) = if has_wraps { made_ext_w(code) } else { made_ext(code) };
    out += &each;
    out += "    fn resolved_entries → List<Native::Header::ExportEntry> { Native::Header::resolve_entries_ext(all, header_entries) }\n\n";
    let (wrap_bytes_expr, wrap_plt32_expr) = if has_wraps {
        ("Native::wraps_text_bytes(all, exports, externs, wraps)", "Native::wraps_plt32_count(all, exports, externs, wraps)")
    } else {
        ("0", "0")
    };
    let foreigns_expr = if has_c { "foreign_docs" } else { "[]" };
    if let Some((note_payload, receipt)) = artifacts.note {
        let note_expr = if has_res_doc {
            format!("Native::Contract::object_note_payload_ext_with_resources(all, resolved_entries, {wrap_bytes_expr}, {wrap_plt32_expr}, {foreigns_expr}, resource_doc)")
        } else if has_c {
            format!("Native::Contract::object_note_payload_ext(all, resolved_entries, {wrap_bytes_expr}, {wrap_plt32_expr}, foreign_docs)")
        } else {
            "Native::Contract::object_note_payload(all, resolved_entries)".into()
        };
        if has_wraps {
            out += &format!(
                "    // The compact ELF note contract payload and pre-emission source receipt embedded in `.note.heather`.\n    fn note_payload → List<u8> {{ {} }}\n\n    theorem note_payload_right: Native::Header::bytes_eq({note_expr}, note_payload) = true {{ chain(Refl(), Refl()) }}\n\n    theorem note_payload_is: {note_expr} = note_payload {{ Native::Header::bytes_dec_eq.yes({note_expr}, note_payload, note_payload_right) }}\n\n    fn notes → List<Elf::Note> {{ Native::Contract::heather_notes(note_payload, Some({})) }}\n\n    // The object file (carrying `SHN_UNDEF` externs, `R_X86_64_PLT32` relocations, C-FFI wrapper stubs, and `.note.heather`).\n    fn file → List<u8> {{ {} }}\n\n    theorem file_right: Native::file_ok_ext_w_with_extras(all, exports, externs, wraps, Native::note_extras(notes), file) = true {{ chain(Refl(), Refl()) }}\n\n    theorem written: Native::FileMadeExtWWithExtras(all, exports, externs, wraps, Native::note_extras(notes), file) {{ Native::file_made_ext_w_with_extras(rules, all, exports, externs, wraps, Native::note_extras(notes), file, {made}, file_right) }}\n\n    theorem notes_read: Native::FileNotesRead(notes, file) {{ Native::file_ext_w_notes_read(written, chain(Refl(), Refl())) }}\n\n",
                literal(note_payload), text_literal(receipt), literal(artifacts.object),
            );
        } else {
            out += &format!(
                "    // The compact ELF note contract payload and pre-emission source receipt embedded in `.note.heather`.\n    fn note_payload → List<u8> {{ {} }}\n\n    theorem note_payload_right: Native::Header::bytes_eq({note_expr}, note_payload) = true {{ chain(Refl(), Refl()) }}\n\n    theorem note_payload_is: {note_expr} = note_payload {{ Native::Header::bytes_dec_eq.yes({note_expr}, note_payload, note_payload_right) }}\n\n    fn notes → List<Elf::Note> {{ Native::Contract::heather_notes(note_payload, Some({})) }}\n\n    // The object file (carrying `SHN_UNDEF` externs, `R_X86_64_PLT32` relocations, and `.note.heather`).\n    fn file → List<u8> {{ {} }}\n\n    theorem file_right: Native::file_ok_ext_with_extras(all, exports, externs, Native::note_extras(notes), file) = true {{ chain(Refl(), Refl()) }}\n\n    theorem written: Native::FileMadeExtWithExtras(all, exports, externs, Native::note_extras(notes), file) {{ Native::file_made_ext_with_extras(rules, all, exports, externs, Native::note_extras(notes), file, {made}, file_right) }}\n\n    theorem notes_read: Native::FileNotesRead(notes, file) {{ Native::file_ext_notes_read(written, chain(Refl(), Refl())) }}\n\n",
                literal(note_payload), text_literal(receipt), literal(artifacts.object),
            );
        }
    } else if has_wraps {
        out += &format!("    // The object file (carrying `SHN_UNDEF` externs, `R_X86_64_PLT32` relocations, and C-FFI wrapper stubs).\n    fn file → List<u8> {{ {} }}\n\n    theorem file_right: Native::file_ok_ext_w(all, exports, externs, wraps, file) = true {{ chain(Refl(), Refl()) }}\n\n    theorem written: Native::FileMadeExtW(all, exports, externs, wraps, file) {{ Native::file_made_ext_w(rules, all, exports, externs, wraps, file, {made}, file_right) }}\n\n", literal(artifacts.object));
    } else {
        out += &format!("    // The object file (carrying `SHN_UNDEF` externs and `R_X86_64_PLT32` relocations).\n    fn file → List<u8> {{ {} }}\n\n    theorem file_right: Native::file_ok_ext(all, exports, externs, file) = true {{ chain(Refl(), Refl()) }}\n\n    theorem written: Native::FileMadeExt(all, exports, externs, file) {{ Native::file_made_ext(rules, all, exports, externs, file, {made}, file_right) }}\n\n", literal(artifacts.object));
    }
    if has_c {
        out += &format!("    // The C99 header (with external C assumption notes), emitted and proved against Heather's C99/SysV ABI model.\n    fn header → List<u8> {{ {} }}\n\n    theorem header_right: Native::Header::ok_bytes(Native::Header::emit_header_with_foreigns(resolved_entries, foreign_docs), header) = true {{ chain(Refl(), Refl()) }}\n\n    theorem header_valid: Native::Header::HeaderValid(resolved_entries) {{ Native::Header::header_with_foreigns_ok_valid(resolved_entries, foreign_docs, header, Native::Header::ok_bytes_eq(Native::Header::emit_header_with_foreigns(resolved_entries, foreign_docs), header, header_right)) }}\n\n    theorem header_abi_sound: Native::CAbi::HeaderAbiSound(resolved_entries) {{ Native::CAbi::header_abi_sound(resolved_entries, header_valid) }}\n\n", literal(artifacts.header));
        if let Some(rust) = artifacts.rust {
            out += &format!("    // The Rust Edition 2024 bindings (`unsafe` wrappers with `# Safety` foreign C docs), proved against Heather's Rust #[repr(C)] / SysV ABI model.\n    fn rust_bindings → List<u8> {{ {} }}\n\n    theorem rust_right: Native::Header::ok_bytes(Native::Rust::emit_rust_with_foreigns(resolved_entries, foreign_docs), rust_bindings) = true {{ chain(Refl(), Refl()) }}\n\n    theorem rust_abi_sound: Native::Rust::RustAbiSound(resolved_entries) {{ Native::Rust::emit_rust_with_foreigns_abi_sound(resolved_entries, foreign_docs, rust_bindings, Native::Header::ok_bytes_eq(Native::Rust::emit_rust_with_foreigns(resolved_entries, foreign_docs), rust_bindings, rust_right)) }}\n\n", literal(rust));
        }
        if let Some(contract) = artifacts.contract {
            let c_expr = if has_res_doc {
                format!("Native::Contract::render_object_contract_ext_with_resources(all, resolved_entries, {wrap_bytes_expr}, {wrap_plt32_expr}, foreign_docs, resource_doc)")
            } else {
                format!("Native::Contract::render_object_contract_ext(all, resolved_entries, {wrap_bytes_expr}, {wrap_plt32_expr}, foreign_docs)")
            };
            out += &format!("    // The system contract, rendered from `all`, `resolved_entries`, and `foreign_docs`.\n    fn contract → List<u8> {{ {} }}\n\n    theorem contract_right: Native::Header::bytes_eq({c_expr}, contract) = true {{ chain(Refl(), Refl()) }}\n\n    theorem contract_is: {c_expr} = contract {{ Native::Header::bytes_dec_eq.yes({c_expr}, contract, contract_right) }}\n\n", literal(contract));
        }
    } else {
        out += &format!("    // The C99 header, emitted and proved against Heather's C99/SysV ABI model.\n    fn header → List<u8> {{ {} }}\n\n    theorem header_right: Native::Header::ok_bytes(Native::Header::emit_header(resolved_entries), header) = true {{ chain(Refl(), Refl()) }}\n\n    theorem header_valid: Native::Header::HeaderValid(resolved_entries) {{ Native::Header::header_ok_valid(resolved_entries, header, Native::Header::ok_bytes_eq(Native::Header::emit_header(resolved_entries), header, header_right)) }}\n\n    theorem header_abi_sound: Native::CAbi::HeaderAbiSound(resolved_entries) {{ Native::CAbi::header_abi_sound(resolved_entries, header_valid) }}\n\n", literal(artifacts.header));
        if let Some(rust) = artifacts.rust {
            out += &format!("    // The Rust Edition 2024 bindings, emitted and proved against Heather's Rust #[repr(C)] / SysV ABI model.\n    fn rust_bindings → List<u8> {{ {} }}\n\n    theorem rust_right: Native::Header::ok_bytes(Native::Rust::emit_rust(resolved_entries), rust_bindings) = true {{ chain(Refl(), Refl()) }}\n\n    theorem rust_abi_sound: Native::Rust::RustAbiSound(resolved_entries) {{ Native::Rust::emit_rust_abi_sound(resolved_entries, rust_bindings, Native::Header::ok_bytes_eq(Native::Rust::emit_rust(resolved_entries), rust_bindings, rust_right)) }}\n\n", literal(rust));
        }
        if let Some(contract) = artifacts.contract {
            let c_expr = if has_res_doc {
                "Native::Contract::render_object_contract_ext_with_resources(all, resolved_entries, 0, 0, [], resource_doc)"
            } else {
                "Native::Contract::render_object_contract(all, resolved_entries)"
            };
            out += &format!("    // The system contract, rendered from `all` and `resolved_entries`.\n    fn contract → List<u8> {{ {} }}\n\n    theorem contract_right: Native::Header::bytes_eq({c_expr}, contract) = true {{ chain(Refl(), Refl()) }}\n\n    theorem contract_is: {c_expr} = contract {{ Native::Header::bytes_dec_eq.yes({c_expr}, contract, contract_right) }}\n\n", literal(contract));
        }
    }
    if let Some((member, archive)) = artifacts.archive {
        let member_lit = short_literal(member);
        out += &format!("    // The static archive, packing `file` with a proved `\"/\"` symbol table.\n    fn archive → List<u8> {{ {} }}\n\n    theorem archive_right: Native::is_archive({member_lit}, file, archive) = true {{ chain(Refl(), Refl()) }}\n\n    theorem archive_symtab_sound: Native::ArchiveSound({member_lit}, file, archive) {{ Native::archive_symtab_sound({member_lit}, file, archive, archive_right) }}\n\n", literal(archive));
    }
    // Collect external Heather parts and any transitive helper parts not compiled into `all`.
    // (`extern C fn` symbols are foreign axioms bound by `foreign`, not Heather `Part`s.)
    let mut ext_parts: Vec<String> = Vec::new();
    let mut ext_nums: Vec<u64> = Vec::new();
    for c in &code.called {
        if find(&code.routines, &c.part(), c.number).is_some() { continue }
        if c.number.is_some_and(|n| ext_nums.contains(&n)) { continue }
        if let Some(n) = c.number { ext_nums.push(n); }
        ext_parts.push(c.part());
    }
    for ext in &code.externs {
        let Some(part) = ext.part() else { continue };
        if find(&code.routines, &part, ext.number).is_some() { continue }
        if ext.number.is_some_and(|n| ext_nums.contains(&n)) { continue }
        if let Some(n) = ext.number { ext_nums.push(n); }
        ext_parts.push(part);
    }
    out += &format!("    fn extern_parts → List<Native::Part> {{ [{}] }}\n\n", ext_parts.join(", "));
    out += "    fn program → Native::Program { Native::program_of(Native::routines(all) ++ extern_parts) }\n";
    out += &links(code);
    for ext in &code.externs {
        let ExternKind::Heather { calls, .. } = &ext.kind else { continue };
        let i = ext.index;
        let linked_term = if let Some(k) = code.called.iter().position(|c| ext.number.is_some() && c.number == ext.number) {
            format!("called_{k}")
        } else {
            format!("Native::link(extern_{i}::native, program, Refl(), {})", linked(calls))
        };
        out += &format!("\n    theorem extern_{i}::runs: Native::Runs(extern_{i}::native, program) {{ Native::runs(extern_{i}::native, program, {linked_term}) }}\n");
    }
    let clean = "(Refl(): Native::extern_parts_clean(extern_parts) = true)";
    if has_c {
        let (exported_fn, exported_tested_fn) = match (has_wraps, artifacts.note.is_some()) {
            (true, true) => ("exported_with_externs_on_w_extras", "exported_tested_with_externs_on_w_extras"),
            (true, false) => ("exported_with_externs_on_w", "exported_tested_with_externs_on_w"),
            (false, true) => ("exported_with_externs_on_extras", "exported_tested_with_externs_on_extras"),
            (false, false) => ("exported_with_externs_on", "exported_tested_with_externs_on"),
        };
        for (i, f) in functions.iter().enumerate() {
            let name = f.name;
            let facts = code.routine(f).expect("compiled").facts();
            let right = format!("Elf::RightExt::mk({i}, Refl(), Refl(), Refl(), chain(Refl(), Refl()))");
            let native_term = if f.is_on {
                format!("{name}::native")
            } else {
                format!("Native::to_on({name}::native)")
            };
            let needs = linked_direct(code.registered(f).map_or(&f.direct_needs, |c| &code.called[c].direct_needs));
            let (note, tested, by) = match &f.guard {
                None => ("", "Nil".into(), format!("{exported_fn}(foreign_env, {clean}, written, {native_term}, {right}, Refl(), {needs})")),
                Some(guard) => {
                    let tests_term = if f.is_on {
                        format!("{name}::tests")
                    } else {
                        format!("Native::guard_to_on({name}::tests)")
                    };
                    (
                        "    // If a precondition that is tested doesn't hold, the call stops the program. The list says which are.\n",
                        format!("{:?}", guard.tested),
                        format!("{exported_tested_fn}(foreign_env, {clean}, written, {native_term}, {tests_term}, {right}, Refl(), {needs}, Refl(), {})", linked(&guard.calls)),
                    )
                }
            };
            if has_wraps {
                out += &format!("\n    // Whoever links this file with objects satisfying `externs` (and `foreign` C axioms) and calls `{name}` gets what `{}` returns.\n{note}    theorem {name}::exported: Elf::ExportedWithExternsOnW(file, all, exports, b\"{name}\", foreign, program, externs, wraps, {native_term}, {facts}, {tested}, None) {{ Elf::{by} }}\n", f.path);
            } else {
                out += &format!("\n    // Whoever links this file with objects satisfying `externs` (and `foreign` C axioms) and calls `{name}` gets what `{}` returns.\n{note}    theorem {name}::exported: Elf::ExportedWithExternsOn(file, tables, b\"{name}\", foreign, program, externs, {native_term}, {facts}, {tested}, None) {{ Elf::{by} }}\n", f.path);
            }
        }
    } else {
        let (exported_fn, exported_tested_fn) = if artifacts.note.is_some() {
            ("exported_with_externs_extras", "exported_tested_with_externs_extras")
        } else {
            ("exported_with_externs", "exported_tested_with_externs")
        };
        for (i, f) in functions.iter().enumerate() {
            let name = f.name;
            let facts = code.routine(f).expect("compiled").facts();
            let right = format!("Elf::RightExt::mk({i}, Refl(), Refl(), Refl(), chain(Refl(), Refl()))");
            let needs = linked(code.registered(f).map_or(&f.calls, |c| &code.called[c].calls));
            let (note, tested, by) = match &f.guard {
                None => ("", "Nil".into(), format!("{exported_fn}({clean}, written, {name}::native, {right}, Refl(), {needs})")),
                Some(guard) => ("    // If a precondition that is tested doesn't hold, the call stops the program. The list says which are.\n",
                    format!("{:?}", guard.tested), format!("{exported_tested_fn}({clean}, written, {name}::native, {name}::tests, {right}, Refl(), {needs}, Refl(), {})", linked(&guard.calls))),
            };
            out += &format!("\n    // Whoever links this file with objects satisfying `externs` and calls `{name}` gets what `{}` returns.\n{note}    theorem {name}::exported: Elf::ExportedWithExterns(file, tables, b\"{name}\", program, externs, {name}::native, {facts}, {tested}, None) {{ Elf::{by} }}\n", f.path);
        }
    }
    out + "}\n"
}

