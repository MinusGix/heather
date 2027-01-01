//! Copy only reachable, solved terms to the checked arena.
use super::*;
use k1_arena::{ExprId as K, Tag as T};

impl Arena {
    pub fn import(&mut self, module: &Module, x: K, args: u32, d: usize) -> Result<E> {
        let args = self.levels.canonical_args(args)?;
        self.import_raw(module, x, args, d)
    }

    pub(crate) fn import_raw(&mut self, module: &Module, x: K, args: u32, d: usize) -> Result<E> {
        self.tick(d)?;
        if x == module.nat { return self.put(Nat); }
        let n = module.db.borrow().view(x).ok_or("invalid signature")?;
        let [i, j, len, ..] = n.operands;
        let node = match n.tag {
            T::Nat => Nat,
            T::Var => Var(i),
            T::NatLit => Lit(i as u64 | ((j as u64) << 32)),
            T::NatBig => self.number(module.db.borrow().number_at(x).ok_or("invalid literal")?)?,
            T::Const if len == 0 => Global(i, 0),
            T::Const => {
                let ls = {
                    let db = module.db.borrow();
                    db.const_levels(x)
                        .ok_or("invalid signature leaf")?
                        .map(|l| self.levels.instantiate(l, args))
                        .collect::<Result<Vec<_>>>()?
                };
                let ls = self.levels.list(ls)?;
                if module.recursors.contains_key(&i) { Rec(i, ls) } else { Global(i, ls) }
            }
            tag => {
                if let Some(y) = self.imported(x, args) { return Ok(y) }
                let level = if i < 2 || !solve::Node::at_level(tag) {
                    i
                } else {
                    let db = module.db.borrow();
                    let l = db.level_at(x).ok_or("invalid signature leaf")?;
                    self.levels.instantiate(l, args)?
                };
                let mut kids = n.children();
                solve::Node::from_tag(tag, level, || self.import_raw(module, kids.next().unwrap(), args, d + 1))?
            }
        };
        let y = self.put(node)?;
        if n.children().next().is_some() { self.remember_import(x, args, y); }
        Ok(y)
    }
    pub fn export(
        &mut self,
        module: &mut Module,
        x: E,
        memo: &mut Vec<Option<K>>,
        d: usize,
    ) -> Result<K> {
        if memo.len() < self.nodes.len() {
            memo.resize(self.nodes.len(), None);
        }
        let mut level_memo = vec![None; self.levels.expr_count()];
        self.export_inner(module, x, memo, &mut level_memo, d)
    }

    fn export_level(
        &mut self,
        module: &mut Module,
        l: u32,
        level_memo: &mut [Option<k1_arena::LevelId>],
    ) -> Result<k1_arena::LevelId> {
        if let Some(Some(id)) = level_memo.get(l as usize) {
            return Ok(*id);
        }
        let value = self.levels.closed(l)?;
        let id = module.db.get_mut().intern_level(&value).map_err(|_| "level")?;
        if let Some(slot) = level_memo.get_mut(l as usize) {
            *slot = Some(id);
        }
        Ok(id)
    }

    fn export_inner(
        &mut self,
        module: &mut Module,
        x: E,
        memo: &mut [Option<K>],
        level_memo: &mut [Option<k1_arena::LevelId>],
        d: usize,
    ) -> Result<K> {
        self.tick(d)?;
        let i = x.index();
        if x == E::NAT { return Ok(module.nat); }
        if let Some(y) = memo[i] {
            return Ok(y);
        }
        let node = self.get(x);
        let y = match node {
            Var(i) if (i as usize) < module.vars.len() => return Ok(module.vars[i as usize]),
            Var(i) => module.db.get_mut().var(i),
            Global(i, 0) => module.db.get_mut().constant(i, &[]),
            Global(i, args) | Rec(i, args) => {
                let n_args = self.levels.args(args).len();
                if n_args == 0 {
                    module.db.get_mut().constant(i, &[])
                } else if n_args <= 8 {
                    let first = self.export_level(module, self.levels.args(args)[0], level_memo)?;
                    let mut ls = [first; 8];
                    for (j, slot) in ls.iter_mut().enumerate().take(n_args).skip(1) {
                        *slot = self.export_level(module, self.levels.args(args)[j], level_memo)?;
                    }
                    module.db.get_mut().constant(i, &ls[..n_args])
                } else {
                    let mut ls = Vec::with_capacity(n_args);
                    for j in 0..n_args {
                        ls.push(self.export_level(module, self.levels.args(args)[j], level_memo)?);
                    }
                    module.db.get_mut().constant(i, &ls)
                }
            }
            Nat => Ok(module.nat),
            Lit(i) => module.db.get_mut().literal(i),
            Big(_) => module.db.get_mut().number(&self.words(node).unwrap()),
            Meta(_) => return Err("unresolved meta".into()),
            _ => {
                let tag = node.tag().unwrap();
                if let Some(i) = node.level() {
                    let l = self.export_level(module, i, level_memo)?;
                    module.db.get_mut().at_level(tag, l)
                } else {
                    let mut kids = [module.nat; 4];
                    let children = node.children();
                    let n = children.len();
                    for (slot, child) in kids.iter_mut().zip(children) {
                        *slot = self.export_inner(module, child, memo, level_memo, d + 1)?;
                    }
                    module.db.get_mut().make(tag, &kids[..n])
                }
            }
        }
        .map_err(|_| "arena overflow")?;
        memo[i] = Some(y);
        Ok(y)
    }
}

#[test]
fn repeated_rejections_keep_inputs_flat_and_slots_dense() {
    use heather_syntax_v2::parse_file;
    let mut m = Module::default();
    m.extend_with(&parse_file("axiom seed: Nat;"), drop).unwrap();
    let nodes = m.arena().nodes().to_vec();
    let nat = m.arena().decl_type(0).unwrap();
    for i in 1..=500 {
        let bad = format!("theorem v{i}(A: Sort({})): 0 == {i} {{ Refl() }}", i + 2);
        let result = m.extend_with(&parse_file(&bad), |_| panic!());
        assert_eq!(result.unwrap_err().message, "K1 rejected declaration");
        assert!(m.arena().decl_type(i).is_err());
        let good = format!("axiom v{i}: Nat;");
        m.extend_with(&parse_file(&good), drop).unwrap();
        assert_eq!(m.len(), i as usize + 1);
        assert_eq!(m.arena().decl_type(i).unwrap(), nat);
        assert_eq!(m.arena().nodes(), nodes);
    }
}

#[test]
fn repeated_sorts_reimport_in_any_order() {
    let mut m = Module::default();
    let ast = s::parse_file("axiom A: Sort(7); axiom B: Sort(3); axiom C: Sort(7);
        fn reuse -> Sort(3) { B }");
    m.extend_with(&ast, drop).unwrap();
    assert_eq!(m.len(), 4);
}

#[test]
fn all_kernel_tags_round_trip_with_ordered_children() -> Result<()> {
    assert_eq!(T::ALL.len(), 31);
    let mut m = Module::default();
    let mut a = Arena::default();
    a.reset();
    let level = m.db.get_mut().intern_level(&k::LevelExpr::constant(7)).unwrap();
    for &tag in T::ALL {
        let root = match tag {
            T::Const => m.db.get_mut().constant(7, &[level, level]),
            T::Var => m.db.get_mut().var(4),
            T::NatLit => m.db.get_mut().literal(u64::MAX),
            T::NatBig => m.db.get_mut().number(&[0, 1]),
            t if solve::Node::at_level(t) => m.db.get_mut().at_level(t, level),
            t => {
                let children: Vec<_> = (0..t.arity()).map(|i| m.db.get_mut().var(i as u32).unwrap()).collect();
                m.db.get_mut().make(t, &children)
            }
        }.unwrap();
        let x = a.import(&m, root, 0, 0)?;
        assert_eq!(a.get(x).tag(), Some(tag));
        let y = a.export(&mut m, x, &mut vec![], 0)?;
        assert!(m.db.get_mut().equal(root, y), "{tag:?}");
    }
    Ok(())
}

impl Module {
    /// Convert a contiguous run of callbacks for K1 wire encoding. Pass
    /// the module length before the first callback, since one nominal
    /// declaration can occupy several slots. The slot also disambiguates
    /// shared type roots with different unused universe parameters.
    pub fn reference_batch(&self, start: usize, batch: &[Checked]) -> k::Result<Vec<k::Decl>> {
        let mut id = u32::try_from(start).map_err(|_| k::Error::Overflow)?;
        let mut out = Vec::with_capacity(batch.len());
        // A loop and the proof of its equation often have the same
        // body in both declarations. Preserve that sharing as on the wire.
        let db = self.db.borrow();
        let mut reference = Reference { export: db.exporter() };
        for decl in batch {
            let exported = reference.input(decl, self.arity(id))?;
            id = id.checked_add(u32::try_from(decl.width()).map_err(|_| k::Error::Overflow)?)
                .filter(|&n| n as usize <= self.len()).ok_or(k::Error::InvalidBlock)?;
            out.push(exported);
        }
        Ok(out)
    }

    pub(super) fn reference_input(&self, decl: &Checked, univ_params: u16) -> k::Result<k::Decl> {
        Reference { export: self.db.borrow().exporter() }.input(decl, univ_params)
    }
}

struct Reference<F> { export: F }

impl<F: FnMut(K) -> k::Result<k::Expr>> Reference<F> {
    fn list(&mut self, xs: &[K]) -> k::Result<Vec<k::Expr>> {
        xs.iter().copied().map(&mut self.export).collect()
    }

    fn fields(&mut self, fs: &[k1_arena::check::FieldDecl]) -> k::Result<Vec<k::FieldDecl>> {
        use k1_arena::check::FieldDecl;
        fs.iter().map(|f| Ok(match f {
            FieldDecl::Plain(t) => k::FieldDecl::Plain((self.export)(*t)?),
            FieldDecl::Rec { member, tele, indices } => k::FieldDecl::Rec {
                member: *member, tele: self.list(tele)?, indices: self.list(indices)?,
            },
        })).collect()
    }

    fn input(&mut self, decl: &Checked, univ_params: u16) -> k::Result<k::Decl> {
        Ok(match decl {
            Checked::Term(CheckedTerm { decl: Decl::Axiom(t), .. }) => k::Decl::Axiom { univ_params, ty: (self.export)(*t)? },
            Checked::Term(CheckedTerm { decl: d @ (Decl::Def(t,b) | Decl::Theorem(t,b)), .. }) => k::Decl::Def {
                univ_params, ty: (self.export)(*t)?, body: (self.export)(*b)?, reducible: matches!(d, Decl::Def(..)),
            },
            Checked::Coind(b) => k::Decl::CoInd(k::CoIndDecl {
                univ_params: b.univ_params, params: self.list(&b.params)?, indices: self.list(&b.indices)?,
                sort: b.sort.clone(), fields: self.fields(&b.fields)?,
            }),
            Checked::Block(b) => {
                let mut members = vec![];
                for m in &b.members {
                    let mut ctors = vec![];
                    for c in &m.ctors {
                        ctors.push(k::CtorDecl {
                            fields: self.fields(&c.fields)?, result_indices: self.list(&c.result_indices)?,
                        });
                    }
                    members.push(k::IndDecl { indices: self.list(&m.indices)?, sort: m.sort.clone(), ctors });
                }
                k::Decl::IndBlock(k::IndBlock { eta: b.eta, univ_params: b.univ_params, params: self.list(&b.params)?, members })
            }
        })
    }
}

#[test]
fn exporting_a_batch_preserves_sharing_without_changing_the_wire() {
    let mut m = Module::with_interning(true);
    let mut batch = Vec::new();
    let source = "fn f(n: Nat) → Nat { Succ(n) } fn g(n: Nat) → Nat { Succ(n) }";
    m.extend_with(&s::parse_file(source), |d| batch.push(d)).unwrap();
    let together = m.reference_batch(0, &batch).unwrap();
    let separate: Vec<_> = batch.iter().map(|d| m.reference_input(d, 0).unwrap()).collect();
    assert_eq!(k::wire::encode(&together).unwrap(), k::wire::encode(&separate).unwrap());
    let [k::Decl::Def { body: f, .. }, k::Decl::Def { body: g, .. }] = together.as_slice() else { panic!() };
    assert!(std::ptr::eq(&**f, &**g));
    let mut small = k::Env::default();
    for d in &together { small.add(d, 100_000).unwrap(); }
    k1_arena::check_decls_doubting(&together, 1).unwrap();
}
