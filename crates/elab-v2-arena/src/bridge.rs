//! Copy only reachable, solved terms to the checked arena.
use super::*;
use k1_arena::{ExprId as K, Tag as T};

impl Arena {
    // The kernel exports a leaf through a general graph traversal. Cache
    // the raw, closed signature leaf, never its context-specific instance.
    fn leaf(&mut self, module: &Module, x: K) -> Result<k::Expr> {
        if let Some((_, leaf)) = self.leaves.iter().rev().find(|(id, _)| *id == x) {
            return Ok(leaf.clone());
        }
        let leaf = module.db.borrow().export(x).map_err(|_| "invalid signature leaf")?;
        if self.leaves.len() == 32 { self.leaves.clear(); }
        self.leaves.push((x, leaf.clone()));
        Ok(leaf)
    }

    pub fn import(&mut self, module: &Module, x: K, args: u32, d: usize) -> Result<E> {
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
                // Argument slices and generated signature levels are private
                // to K1. Export only the leaf, never the enclosing DAG.
                let leaf = self.leaf(module, x)?;
                let k::Node::Const(_, ls) = &*leaf else { unreachable!() };
                let ls = ls.iter().map(|l| self.levels.instantiate(l, args)).collect::<Result<_>>()?;
                let ls = self.levels.list(ls)?;
                if module.recursors.contains_key(&i) { Rec(i, ls) } else { Global(i, ls) }
            }
            tag => {
                let level = if i < 2 || !solve::Node::at_level(tag) {
                    i
                } else {
                    let leaf = self.leaf(module, x)?;
                    use k::Node as N;
                    let (N::Sort(l) | N::Empty(l) | N::Unit(l) | N::Triv(l) | N::SEmpty(l)) = &*leaf
                        else { unreachable!() };
                    self.levels.instantiate(l, args)?
                };
                let mut kids = n.children();
                solve::Node::from_tag(tag, level, || self.import(module, kids.next().unwrap(), args, d + 1))?
            }
        };
        self.put(node)
    }
    pub fn export(
        &mut self,
        module: &mut Module,
        x: E,
        memo: &mut Vec<Option<K>>,
        d: usize,
    ) -> Result<K> {
        self.tick(d)?;
        let i = x.index();
        if x == E::NAT { return Ok(module.nat); }
        if let Some(Some(y)) = memo.get(i) {
            return Ok(*y);
        }
        let node = self.get(x);
        let y = match node {
            // Keep small declarations contiguous. Large telescopes reuse
            // the same indices across many projections and applications.
            Var(i) if self.sharing() && (i as usize) < module.vars.len() => return Ok(module.vars[i as usize]),
            Var(i) => module.db.get_mut().var(i),
            Global(i, 0) => module.db.get_mut().constant(i, &[]),
            Global(i, args) | Rec(i, args) => {
                let mut ls = Vec::with_capacity(self.levels.args(args).len());
                for j in 0..self.levels.args(args).len() {
                    let l = self.levels.closed(self.levels.args(args)[j])?;
                    ls.push(module.db.get_mut().intern_level(&l).map_err(|_| "level")?);
                }
                module.db.get_mut().constant(i, &ls)
            }
            Nat => Ok(module.nat),
            Lit(i) => module.db.get_mut().literal(i),
            Big(_) => module.db.get_mut().number(&self.words(node).unwrap()),
            Meta(_) => return Err("unresolved meta".into()),
            _ => {
                let tag = node.tag().unwrap();
                if let Some(i) = node.level() {
                    let value = self.levels.closed(i)?;
                    let l = module.db.get_mut().intern_level(&value).map_err(|_| "level")?;
                    module.db.get_mut().at_level(tag, l)
                } else {
                    let mut kids = [module.nat; 4];
                    let children = node.children();
                    let n = children.len();
                    for (slot, child) in kids.iter_mut().zip(children) {
                        *slot = self.export(module, child, memo, d + 1)?;
                    }
                    module.db.get_mut().make(tag, &kids[..n])
                }
            }
        }
        .map_err(|_| "arena overflow")?;
        if memo.len() <= i {
            memo.resize(i + 1, None)
        }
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
        let bad = format!("theorem v{i}(A: Sort({})): 0 == {i} = Refl();", i + 2);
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
                let arity = k1_arena::Node { tag, loose_bvars: 0, operands: [0; 4] }.children().count();
                let children: Vec<_> = (0..arity).map(|i| m.db.get_mut().var(i as u32).unwrap()).collect();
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
        for decl in batch {
            let exported = self.reference_input(decl, self.arity(id))?;
            let slots = match decl {
                Checked::Term(_) => 1,
                Checked::Coind(b) => 2 + b.fields.len(),
                Checked::Block(b) => if b.eta { 2 + b.members[0].ctors[0].fields.len() } else { b.members.iter().map(|m| 2 + m.ctors.len()).sum() },
            };
            id = id.checked_add(u32::try_from(slots).map_err(|_| k::Error::Overflow)?)
                .filter(|&n| n as usize <= self.len()).ok_or(k::Error::InvalidBlock)?;
            out.push(exported);
        }
        Ok(out)
    }

    pub(super) fn reference_input(&self, decl: &Checked, univ_params: u16) -> k::Result<k::Decl> {
        use k1_arena::check::FieldDecl;
        let export = |x| self.db.borrow().export(x);
        let list = |xs: &[K]| xs.iter().copied().map(export).collect::<k::Result<Vec<_>>>();
        let fields = |fs: &[FieldDecl]| fs.iter().map(|f| Ok(match f {
            FieldDecl::Plain(t) => k::FieldDecl::Plain(export(*t)?),
            FieldDecl::Rec { member, tele, indices } => k::FieldDecl::Rec {
                member: *member, tele: list(tele)?, indices: list(indices)?,
            },
        })).collect::<k::Result<Vec<_>>>();
        Ok(match decl {
            Checked::Term(CheckedTerm { decl: Decl::Axiom(t), .. }) => k::Decl::Axiom { univ_params, ty: export(*t)? },
            Checked::Term(CheckedTerm { decl: d @ (Decl::Def(t,b) | Decl::Theorem(t,b)), .. }) => k::Decl::Def {
                univ_params, ty: export(*t)?, body: export(*b)?, reducible: matches!(d, Decl::Def(..)),
            },
            Checked::Coind(b) => k::Decl::CoInd(k::CoIndDecl {
                univ_params: b.univ_params, params: list(&b.params)?, indices: list(&b.indices)?,
                sort: b.sort.clone(), fields: fields(&b.fields)?,
            }),
            Checked::Block(b) => {
                let mut members = vec![];
                for m in &b.members {
                    let mut ctors = vec![];
                    for c in &m.ctors {
                        ctors.push(k::CtorDecl {
                            fields: fields(&c.fields)?, result_indices: list(&c.result_indices)?,
                        });
                    }
                    members.push(k::IndDecl { indices: list(&m.indices)?, sort: m.sort.clone(), ctors });
                }
                k::Decl::IndBlock(k::IndBlock { eta: b.eta, univ_params: b.univ_params, params: list(&b.params)?, members })
            }
        })
    }
}
