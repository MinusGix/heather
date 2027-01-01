//! Let the kernel evaluate finished terms. The elaborator's own evaluator
//! copies terms and repeats work, which is fine for the few steps most types
//! need. Sums and programs can need millions. So once a term has cost a lot,
//! or nested too deeply, ask the kernel. Local variables and holes go along as
//! variables, so the kernel stops where their values would matter.
//!
//! Questions and answers live in a flat, declaration-scoped hash-consed
//! [`QuestionPool`] that survives `solve::Arena::rollback`, talking directly
//! to `k1_arena::Arena` via `evaluate_with` / `agree_with` / `matching_with`
//! with zero intermediate `k1::Expr` (`Arc<k1::Node>`) allocations.
//!
//! This only affects what the elaborator tries. The kernel still checks the
//! finished declaration.
use super::*;
use heather_k1::hash::HashSet;
use k1_arena::Tag;

/// Steps to spend on a term before asking.
const PATIENCE: usize = 1000;
/// Ask at once for a term nested this deeply inside others. Nesting stops at
/// 160, and every level may repeat the ones below it.
const DEEP: usize = 32;
/// Give up on finding out whether a larger term is finished.
const NODES: usize = 4096;

/// Handle into a declaration-local [`QuestionPool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct QId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum QNode {
    Var(u32),
    /// Constant (`decl_id`, `level_list_id`; `0` means empty level list).
    Const(u32, u32),
    Lit(u64),
    /// Multi-word Nat literal index into `QuestionPool::big`.
    Big(u32),
    /// `Tag::Nat` or `Tag::Zero`.
    Atom(Tag),
    /// `Sort`, `Unit`, `Triv`, `Empty`, `SEmpty` (`level_id`; `0` means `LevelExpr::zero()`).
    Level(Tag, u32),
    Unary(Tag, QId),
    Binary(Tag, QId, QId),
    Ternary(Tag, QId, QId, QId),
    ElimNat(QId, QId, QId, QId),
}

fn level_max_param(l: &k::LevelExpr) -> Option<u16> {
    let mut p = 0u16;
    for &(idx, _) in l.offsets() {
        p = p.max(idx.checked_add(1)?);
    }
    Some(p)
}

fn zero_level() -> &'static k::LevelExpr {
    static ZERO: std::sync::OnceLock<k::LevelExpr> = std::sync::OnceLock::new();
    ZERO.get_or_init(k::LevelExpr::zero)
}

/// Compact flat hash-consed term pool backing [`Questions`].
/// Cleared once per declaration; survives `solve::Arena::rollback`.
#[derive(Default)]
struct QuestionPool {
    nodes: Vec<QNode>,
    /// Minimal `univ_params` bound covering every universe parameter in each node.
    /// `u16::MAX` sentinel denotes overflow (`needed_params` returns `None`).
    max_param: Vec<u16>,
    intern: HashMap<QNode, QId>,
    /// Non-zero universe levels (`id == 0` is implicitly `LevelExpr::zero()`).
    levels: Vec<k::LevelExpr>,
    level_params: Vec<u16>,
    level_ids: HashMap<k::LevelExpr, u32>,
    /// Non-empty universe level lists (`id == 0` is implicitly `&[]`).
    level_lists: Vec<Vec<u32>>,
    level_list_params: Vec<u16>,
    level_list_ids: HashMap<Vec<u32>, u32>,
    big: Vec<Vec<u64>>,
    big_ids: HashMap<Vec<u64>, u32>,
    /// Reusable generation-stamped maps for zero-allocation `QId -> k1_arena::ExprId` emission.
    emit_epoch: u32,
    emit_map: Vec<(u32, Option<k1_arena::ExprId>)>,
    emit_level_map: Vec<(u32, Option<k1_arena::LevelId>)>,
    emit_stack: Vec<(QId, bool)>,
    /// Reusable scratch for `k1_arena::ExprId -> QId` read-back.
    import_memo: HashMap<k1_arena::ExprId, QId>,
    import_stack: Vec<(k1_arena::ExprId, bool)>,
    /// Reusable generation-stamped scratch for `QId -> solve::ExprId` read-back.
    q_to_e_epoch: u32,
    q_to_e_map: Vec<(u32, E)>,
    q_to_e_stack: Vec<(QId, bool)>,
    /// Reusable stack for `solve::ExprId -> QId` export (`send`; `Vec::clear` is O(1)).
    send_stack: Vec<(E, u32, bool)>,
}

impl QuestionPool {
    fn clear(&mut self) {
        self.nodes.clear();
        self.max_param.clear();
        self.intern.clear();
        self.levels.clear();
        self.level_params.clear();
        self.level_ids.clear();
        self.level_lists.clear();
        self.level_list_params.clear();
        self.level_list_ids.clear();
        self.big.clear();
        self.big_ids.clear();
        self.emit_epoch = 0;
        self.emit_map.clear();
        self.emit_level_map.clear();
        self.emit_stack.clear();
        self.import_memo.clear();
        self.import_stack.clear();
        self.q_to_e_epoch = 0;
        self.q_to_e_map.clear();
        self.q_to_e_stack.clear();
        self.send_stack.clear();
    }

    fn start_q_to_e(&mut self) -> u32 {
        if self.q_to_e_epoch == u32::MAX {
            self.q_to_e_epoch = 1;
            self.q_to_e_map.clear();
        } else {
            self.q_to_e_epoch += 1;
        }
        if self.q_to_e_map.len() < self.nodes.len() {
            self.q_to_e_map.resize(self.nodes.len(), (0, E::NAT));
        }
        self.q_to_e_stack.clear();
        self.q_to_e_epoch
    }

    #[inline]
    fn level_ref(&self, id: u32) -> &k::LevelExpr {
        if id == 0 { zero_level() } else { &self.levels[id as usize - 1] }
    }

    #[inline]
    fn level_list_ref(&self, id: u32) -> &[u32] {
        if id == 0 { &[] } else { &self.level_lists[id as usize - 1] }
    }

    #[inline]
    fn max_param(&self, id: QId) -> u16 {
        self.max_param[id.0 as usize]
    }

    fn intern_level(&mut self, l: &k::LevelExpr) -> k::Result<u32> {
        if l.const_only() && l.floor() == 0 {
            return Ok(0);
        }
        if let Some(&id) = self.level_ids.get(l) {
            return Ok(id);
        }
        let param = level_max_param(l).ok_or(k::Error::Overflow)?;
        if param == u16::MAX {
            return Err(k::Error::Overflow);
        }
        let id = u32::try_from(self.levels.len() + 1).map_err(|_| k::Error::Overflow)?;
        self.levels.push(l.clone());
        self.level_params.push(param);
        self.level_ids.insert(l.clone(), id);
        Ok(id)
    }

    fn intern_level_list(&mut self, ids: Vec<u32>) -> k::Result<u32> {
        if ids.is_empty() {
            return Ok(0);
        }
        if let Some(&id) = self.level_list_ids.get(&ids) {
            return Ok(id);
        }
        let mut param = 0u16;
        for &lid in &ids {
            if lid != 0 {
                param = param.max(self.level_params[lid as usize - 1]);
            }
        }
        let id = u32::try_from(self.level_lists.len() + 1).map_err(|_| k::Error::Overflow)?;
        self.level_list_ids.insert(ids.clone(), id);
        self.level_lists.push(ids);
        self.level_list_params.push(param);
        Ok(id)
    }

    fn intern_big(&mut self, words: &[u64]) -> k::Result<QId> {
        let idx = if let Some(&i) = self.big_ids.get(words) {
            i
        } else {
            let i = u32::try_from(self.big.len()).map_err(|_| k::Error::Overflow)?;
            let owned = words.to_vec();
            self.big_ids.insert(owned.clone(), i);
            self.big.push(owned);
            i
        };
        self.push(QNode::Big(idx))
    }

    #[inline]
    fn push(&mut self, node: QNode) -> k::Result<QId> {
        if let Some(&id) = self.intern.get(&node) {
            return Ok(id);
        }
        let mp = match node {
            QNode::Var(_) | QNode::Lit(_) | QNode::Big(_) | QNode::Atom(_) => 0,
            QNode::Const(_, ls) => if ls == 0 { 0 } else { self.level_list_params[ls as usize - 1] },
            QNode::Level(_, lid) => if lid == 0 { 0 } else { self.level_params[lid as usize - 1] },
            QNode::Unary(_, a) => self.max_param[a.0 as usize],
            QNode::Binary(_, a, b) => self.max_param[a.0 as usize].max(self.max_param[b.0 as usize]),
            QNode::Ternary(_, a, b, c) => self.max_param[a.0 as usize]
                .max(self.max_param[b.0 as usize])
                .max(self.max_param[c.0 as usize]),
            QNode::ElimNat(a, b, c, d) => self.max_param[a.0 as usize]
                .max(self.max_param[b.0 as usize])
                .max(self.max_param[c.0 as usize])
                .max(self.max_param[d.0 as usize]),
        };
        let id = QId(u32::try_from(self.nodes.len()).map_err(|_| k::Error::Overflow)?);
        self.nodes.push(node);
        self.max_param.push(mp);
        self.intern.insert(node, id);
        Ok(id)
    }

    fn start_emit(&mut self) {
        if self.emit_epoch == u32::MAX {
            self.emit_epoch = 1;
            self.emit_map.clear();
            self.emit_level_map.clear();
        } else {
            self.emit_epoch += 1;
        }
        if self.emit_map.len() < self.nodes.len() {
            self.emit_map.resize(self.nodes.len(), (0, None));
        }
        let needed_l = self.levels.len() + 1;
        if self.emit_level_map.len() < needed_l {
            self.emit_level_map.resize(needed_l, (0, None));
        }
    }

    #[inline]
    fn emit_level(&mut self, db: &mut k1_arena::Arena, lid: u32) -> k::Result<k1_arena::LevelId> {
        let epoch = self.emit_epoch;
        let idx = lid as usize;
        if self.emit_level_map[idx].0 == epoch
            && let Some(id) = self.emit_level_map[idx].1
        {
            return Ok(id);
        }
        let id = db.intern_level(self.level_ref(lid))?;
        self.emit_level_map[idx] = (epoch, Some(id));
        Ok(id)
    }

    fn emit_one(&mut self, db: &mut k1_arena::Arena, root: QId) -> k::Result<k1_arena::ExprId> {
        let epoch = self.emit_epoch;
        if self.emit_map[root.0 as usize].0 == epoch
            && let Some(e) = self.emit_map[root.0 as usize].1
        {
            return Ok(e);
        }
        self.emit_stack.clear();
        self.emit_stack.push((root, false));
        while let Some((cur, ready)) = self.emit_stack.pop() {
            let idx = cur.0 as usize;
            if self.emit_map[idx].0 == epoch {
                continue;
            }
            let node = self.nodes[idx];
            if !ready {
                match node {
                    QNode::Var(i) => {
                        let e = db.var(i)?;
                        self.emit_map[idx] = (epoch, Some(e));
                    }
                    QNode::Lit(n) => {
                        let e = db.literal(n)?;
                        self.emit_map[idx] = (epoch, Some(e));
                    }
                    QNode::Big(bi) => {
                        let e = db.number(&self.big[bi as usize])?;
                        self.emit_map[idx] = (epoch, Some(e));
                    }
                    QNode::Atom(tag) => {
                        let e = db.make(tag, &[])?;
                        self.emit_map[idx] = (epoch, Some(e));
                    }
                    QNode::Level(tag, lid) => {
                        let l = self.emit_level(db, lid)?;
                        let e = db.at_level(tag, l)?;
                        self.emit_map[idx] = (epoch, Some(e));
                    }
                    QNode::Const(id, 0) => {
                        let e = db.constant(id, &[])?;
                        self.emit_map[idx] = (epoch, Some(e));
                    }
                    QNode::Const(id, ls) => {
                        let n_args = self.level_list_ref(ls).len();
                        let e = if n_args <= 8 {
                            let first_lid = self.level_lists[ls as usize - 1][0];
                            let first = self.emit_level(db, first_lid)?;
                            let mut buf = [first; 8];
                            for (j, slot) in buf.iter_mut().enumerate().take(n_args).skip(1) {
                                let lid = self.level_lists[ls as usize - 1][j];
                                *slot = self.emit_level(db, lid)?;
                            }
                            db.constant(id, &buf[..n_args])?
                        } else {
                            let mut buf = Vec::with_capacity(n_args);
                            for j in 0..n_args {
                                let lid = self.level_lists[ls as usize - 1][j];
                                buf.push(self.emit_level(db, lid)?);
                            }
                            db.constant(id, &buf)?
                        };
                        self.emit_map[idx] = (epoch, Some(e));
                    }
                    QNode::Unary(_, a) => {
                        self.emit_stack.push((cur, true));
                        if self.emit_map[a.0 as usize].0 != epoch {
                            self.emit_stack.push((a, false));
                        }
                    }
                    QNode::Binary(_, a, b) => {
                        self.emit_stack.push((cur, true));
                        if self.emit_map[b.0 as usize].0 != epoch {
                            self.emit_stack.push((b, false));
                        }
                        if self.emit_map[a.0 as usize].0 != epoch {
                            self.emit_stack.push((a, false));
                        }
                    }
                    QNode::Ternary(_, a, b, c) => {
                        self.emit_stack.push((cur, true));
                        if self.emit_map[c.0 as usize].0 != epoch {
                            self.emit_stack.push((c, false));
                        }
                        if self.emit_map[b.0 as usize].0 != epoch {
                            self.emit_stack.push((b, false));
                        }
                        if self.emit_map[a.0 as usize].0 != epoch {
                            self.emit_stack.push((a, false));
                        }
                    }
                    QNode::ElimNat(a, b, c, d) => {
                        self.emit_stack.push((cur, true));
                        for child in [d, c, b, a] {
                            if self.emit_map[child.0 as usize].0 != epoch {
                                self.emit_stack.push((child, false));
                            }
                        }
                    }
                }
            } else {
                let e = match node {
                    QNode::Unary(tag, a) => db.make(tag, &[self.emit_map[a.0 as usize].1.unwrap()])?,
                    QNode::Binary(tag, a, b) => db.make(
                        tag,
                        &[
                            self.emit_map[a.0 as usize].1.unwrap(),
                            self.emit_map[b.0 as usize].1.unwrap(),
                        ],
                    )?,
                    QNode::Ternary(tag, a, b, c) => db.make(
                        tag,
                        &[
                            self.emit_map[a.0 as usize].1.unwrap(),
                            self.emit_map[b.0 as usize].1.unwrap(),
                            self.emit_map[c.0 as usize].1.unwrap(),
                        ],
                    )?,
                    QNode::ElimNat(a, b, c, d) => db.make(
                        Tag::ElimNat,
                        &[
                            self.emit_map[a.0 as usize].1.unwrap(),
                            self.emit_map[b.0 as usize].1.unwrap(),
                            self.emit_map[c.0 as usize].1.unwrap(),
                            self.emit_map[d.0 as usize].1.unwrap(),
                        ],
                    )?,
                    _ => unreachable!("leaf already emitted"),
                };
                self.emit_map[idx] = (epoch, Some(e));
            }
        }
        Ok(self.emit_map[root.0 as usize].1.unwrap())
    }

    fn start_import(&mut self) {
        if self.import_memo.capacity() > 512 {
            self.import_memo = HashMap::default();
        } else {
            self.import_memo.clear();
        }
    }

    fn import_one(&mut self, db: &k1_arena::Arena, root: k1_arena::ExprId) -> k::Result<QId> {
        if let Some(&q) = self.import_memo.get(&root) {
            return Ok(q);
        }
        self.import_stack.clear();
        self.import_stack.push((root, false));
        while let Some((cur, ready)) = self.import_stack.pop() {
            if self.import_memo.contains_key(&cur) {
                continue;
            }
            let n = db.view(cur).ok_or(k::Error::Overflow)?;
            let [i, j, len, ..] = n.operands;
            if !ready {
                let leaf = match n.tag {
                    Tag::Nat | Tag::Zero => Some(self.push(QNode::Atom(n.tag))?),
                    Tag::Var => Some(self.push(QNode::Var(i))?),
                    Tag::NatLit => Some(self.push(QNode::Lit(u64::from(i) | (u64::from(j) << 32)))?),
                    Tag::NatBig => {
                        let words = db.number_at(cur).ok_or(k::Error::Overflow)?;
                        Some(self.intern_big(&words)?)
                    }
                    Tag::Const if len == 0 => Some(self.push(QNode::Const(i, 0))?),
                    Tag::Const => {
                        let mut ls = Vec::with_capacity(len as usize);
                        for l in db.const_levels(cur).ok_or(k::Error::Overflow)? {
                            ls.push(self.intern_level(l)?);
                        }
                        let list_id = self.intern_level_list(ls)?;
                        Some(self.push(QNode::Const(i, list_id))?)
                    }
                    Tag::Sort | Tag::Unit | Tag::Triv | Tag::Empty | Tag::SEmpty => {
                        let l = db.level_at(cur).ok_or(k::Error::Overflow)?;
                        let lid = self.intern_level(l)?;
                        Some(self.push(QNode::Level(n.tag, lid))?)
                    }
                    _ => None,
                };
                if let Some(q) = leaf {
                    self.import_memo.insert(cur, q);
                } else {
                    self.import_stack.push((cur, true));
                    for child in n.children() {
                        if !self.import_memo.contains_key(&child) {
                            self.import_stack.push((child, false));
                        }
                    }
                }
            } else {
                let mut kids = [QId(0); 4];
                let mut n_kids = 0usize;
                for child in n.children() {
                    kids[n_kids] = self.import_memo[&child];
                    n_kids += 1;
                }
                let qnode = match n_kids {
                    1 => QNode::Unary(n.tag, kids[0]),
                    2 => QNode::Binary(n.tag, kids[0], kids[1]),
                    3 => QNode::Ternary(n.tag, kids[0], kids[1], kids[2]),
                    4 => QNode::ElimNat(kids[0], kids[1], kids[2], kids[3]),
                    _ => return Err(k::Error::Overflow),
                };
                let q = self.push(qnode)?;
                self.import_memo.insert(cur, q);
            }
        }
        Ok(self.import_memo[&root])
    }
}

/// What a term can mention that the kernel has no definition of.
#[derive(Clone, Copy, PartialEq)]
enum Unknown {
    /// A variable, counted from the outermost.
    Local(u32),
    Hole(super::solve::MetaId),
}
/// Two terms to make equal, after the types of the variables in scope there.
pub(super) type Sides = (Vec<E>, E, E);
/// A question, and the unknowns that its variables stand for.
type Export = (Question, Vec<Unknown>);

/// The types of the unknowns, and one term to evaluate or two to compare.
/// The same question often comes up again, once an attempt was undone or for
/// other unknowns.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Question {
    params: u16,
    sealed: bool,
    ctx: Vec<QId>,
    terms: Vec<QId>,
    /// Which unknowns the kernel may take to be whatever makes the terms equal.
    holes: Vec<usize>,
}

#[derive(Clone)]
struct QPair {
    under: Vec<QId>,
    left: QId,
    right: QId,
}

#[derive(Clone)]
enum Answer {
    Head(QId),
    Same(bool),
    /// What has to agree for two terms to be equal, if they can be.
    Matching(Option<Vec<QPair>>),
    /// The kernel can't tell with this many steps.
    Unknown(u64),
    /// The kernel rejected the question outright; more fuel won't change it.
    Rejected,
}

/// What the kernel was asked about one declaration. Undoing an attempt keeps
/// this: the answer only depends on the question.
#[derive(Default)]
pub(super) struct Questions {
    /// Flat pool backing question/answer terms without `k1::Expr` allocations.
    pool: QuestionPool,
    /// One copy of each `k1::Expr` sent by non-question callers (`kernel_expr`, `instances`).
    terms: HashSet<k::Expr>,
    answers: HashMap<Question, Answer>,
    /// Declaration-local cache for closed/ground operator and literal resolution.
    pub(super) operators: declared::OpCache,
    /// Declaration-local cache for closed, local-independent instance search results
    /// (`Some((term, used_ids))` on hit, `None` on cycle-free failure).
    pub(super) instances: HashMap<k::Expr, Option<(k::Expr, Vec<u32>)>>,
}
impl Questions {
    pub(super) fn clear(&mut self) {
        self.pool.clear();
        self.answers.clear();
        self.terms.clear();
        self.operators.clear();
        self.instances.clear();
    }
    pub(crate) fn only(&mut self, t: k::Expr) -> k::Expr {
        if let Some(t) = self.terms.get(&t) { return t.clone() }
        self.terms.insert(t.clone());
        t
    }
}

impl Arena {
    /// Whether to ask now, having started on this term with `start` steps left.
    pub(super) fn impatient(&self, start: usize, d: usize) -> bool {
        (start - self.levels.fuel >= PATIENCE || d >= DEEP) && self.levels.fuel <= self.next_ask
    }

    /// The weak head normal form of `x`, if the kernel can tell. Local
    /// variables and holes in it stand for themselves.
    pub(super) fn ask_head(&mut self, module: &Module, x: E) -> Result<Option<E>> {
        let Some((question, unknowns)) = self.finished(&[x])? else { return Ok(None) };
        let Answer::Head(t) = self.answer(module, question, &[x]) else { return Ok(None) };
        self.read_back(module, t, &unknowns, 0).map(Some)
    }

    /// Convert a `QId` from `self.questions.pool` into `solve::Arena` without `k1::Expr`.
    fn import_q(&mut self, module: &Module, root: QId) -> Result<E> {
        let epoch = self.questions.pool.start_q_to_e();
        self.questions.pool.q_to_e_stack.push((root, false));
        while let Some((cur, ready)) = self.questions.pool.q_to_e_stack.pop() {
            let idx = cur.0 as usize;
            if self.questions.pool.q_to_e_map[idx].0 == epoch {
                continue;
            }
            let qnode = self.questions.pool.nodes[idx];
            if !ready {
                let leaf = match qnode {
                    QNode::Var(i) => Some(Var(i)),
                    QNode::Lit(n) => Some(Lit(n)),
                    QNode::Big(bi) => {
                        let words = self.questions.pool.big[bi as usize].clone();
                        Some(self.number(words)?)
                    }
                    QNode::Atom(Tag::Nat) => Some(Nat),
                    QNode::Atom(Tag::Zero) => Some(Zero),
                    QNode::Atom(_) => return Err("invalid question atom".into()),
                    QNode::Const(id, 0) => {
                        Some(if module.recursors.contains_key(&id) { Rec(id, 0) } else { Global(id, 0) })
                    }
                    QNode::Const(id, ls) => {
                        let list = self.questions.pool.level_list_ref(ls).to_vec();
                        let mut args = Vec::with_capacity(list.len());
                        for lid in list {
                            let l = if lid == 0 {
                                0
                            } else {
                                let expr = self.questions.pool.level_ref(lid).clone();
                                self.levels.proof_level(&expr)?
                            };
                            args.push(l);
                        }
                        let args = self.levels.list(args)?;
                        Some(if module.recursors.contains_key(&id) { Rec(id, args) } else { Global(id, args) })
                    }
                    QNode::Level(tag, lid) => {
                        let l = if lid == 0 {
                            0
                        } else {
                            let expr = self.questions.pool.level_ref(lid).clone();
                            self.levels.proof_level(&expr)?
                        };
                        Some(solve::Node::from_tag(tag, l, || unreachable!())?)
                    }
                    QNode::Unary(_, a) => {
                        self.tick(0)?;
                        self.questions.pool.q_to_e_stack.push((cur, true));
                        if self.questions.pool.q_to_e_map[a.0 as usize].0 != epoch {
                            self.questions.pool.q_to_e_stack.push((a, false));
                        }
                        None
                    }
                    QNode::Binary(_, a, b) => {
                        self.tick(0)?;
                        self.questions.pool.q_to_e_stack.push((cur, true));
                        if self.questions.pool.q_to_e_map[b.0 as usize].0 != epoch {
                            self.questions.pool.q_to_e_stack.push((b, false));
                        }
                        if self.questions.pool.q_to_e_map[a.0 as usize].0 != epoch {
                            self.questions.pool.q_to_e_stack.push((a, false));
                        }
                        None
                    }
                    QNode::Ternary(_, a, b, c) => {
                        self.tick(0)?;
                        self.questions.pool.q_to_e_stack.push((cur, true));
                        if self.questions.pool.q_to_e_map[c.0 as usize].0 != epoch {
                            self.questions.pool.q_to_e_stack.push((c, false));
                        }
                        if self.questions.pool.q_to_e_map[b.0 as usize].0 != epoch {
                            self.questions.pool.q_to_e_stack.push((b, false));
                        }
                        if self.questions.pool.q_to_e_map[a.0 as usize].0 != epoch {
                            self.questions.pool.q_to_e_stack.push((a, false));
                        }
                        None
                    }
                    QNode::ElimNat(a, b, c, d) => {
                        self.tick(0)?;
                        self.questions.pool.q_to_e_stack.push((cur, true));
                        for child in [d, c, b, a] {
                            if self.questions.pool.q_to_e_map[child.0 as usize].0 != epoch {
                                self.questions.pool.q_to_e_stack.push((child, false));
                            }
                        }
                        None
                    }
                };
                if let Some(node) = leaf {
                    let x = self.put(node)?;
                    self.questions.pool.q_to_e_map[idx] = (epoch, x);
                }
            } else {
                let node = match qnode {
                    QNode::Unary(tag, a) => {
                        let a_e = self.questions.pool.q_to_e_map[a.0 as usize].1;
                        let mut it = [a_e].into_iter();
                        solve::Node::from_tag(tag, 0, || Ok(it.next().unwrap()))?
                    }
                    QNode::Binary(tag, a, b) => {
                        let a_e = self.questions.pool.q_to_e_map[a.0 as usize].1;
                        let b_e = self.questions.pool.q_to_e_map[b.0 as usize].1;
                        let mut it = [a_e, b_e].into_iter();
                        solve::Node::from_tag(tag, 0, || Ok(it.next().unwrap()))?
                    }
                    QNode::Ternary(tag, a, b, c) => {
                        let a_e = self.questions.pool.q_to_e_map[a.0 as usize].1;
                        let b_e = self.questions.pool.q_to_e_map[b.0 as usize].1;
                        let c_e = self.questions.pool.q_to_e_map[c.0 as usize].1;
                        let mut it = [a_e, b_e, c_e].into_iter();
                        solve::Node::from_tag(tag, 0, || Ok(it.next().unwrap()))?
                    }
                    QNode::ElimNat(a, b, c, d) => {
                        let a_e = self.questions.pool.q_to_e_map[a.0 as usize].1;
                        let b_e = self.questions.pool.q_to_e_map[b.0 as usize].1;
                        let c_e = self.questions.pool.q_to_e_map[c.0 as usize].1;
                        let d_e = self.questions.pool.q_to_e_map[d.0 as usize].1;
                        solve::Node::ElimNat(a_e, b_e, c_e, d_e)
                    }
                    _ => unreachable!("leaf already imported"),
                };
                let x = self.put(node)?;
                self.questions.pool.q_to_e_map[idx] = (epoch, x);
            }
        }
        Ok(self.questions.pool.q_to_e_map[root.0 as usize].1)
    }

    /// A term of an answer, under `binders` variables of its own.
    fn read_back(&mut self, module: &Module, t: QId, unknowns: &[Unknown], binders: u32) -> Result<E> {
        let x = self.import_q(module, t)?;
        if unknowns.is_empty() { return Ok(x); }
        let n = self.scope.len() as u32 + binders;
        let args = unknowns.iter().map(|u| match *u {
            Unknown::Local(p) => Var(n - 1 - p),
            Unknown::Hole(m) => Meta(m),
        }).chain((0..binders).rev().map(Var)).map(|x| self.put(x)).collect::<Result<Vec<_>>>()?;
        self.instantiate_domain(x, &args)
    }
    /// What has to agree for `x` and `y` to be equal. `None` if they differ or the kernel can't tell.
    pub(super) fn ask_matching(&mut self, module: &Module, x: E, y: E) -> Result<Option<Vec<Sides>>> {
        let Some((mut question, unknowns)) = self.finished(&[x, y])? else { return Ok(None) };
        question.holes = unknowns.iter().enumerate().filter(|(_, u)| matches!(u, Unknown::Hole(_))).map(|(i, _)| i).collect();
        let Answer::Matching(Some(pairs)) = self.answer(module, question, &[x, y]) else { return Ok(None) };
        pairs.iter().map(|p| {
            let mut scope = self.scope.clone();
            for (i, &t) in p.under.iter().enumerate() { scope.push(self.read_back(module, t, &unknowns, i as u32)?); }
            let n = p.under.len() as u32;
            Ok((scope, self.read_back(module, p.left, &unknowns, n)?, self.read_back(module, p.right, &unknowns, n)?))
        }).collect::<Result<_>>().map(Some)
    }
    /// Whether `x` and `y` are equal, if the kernel can tell.
    pub(super) fn ask_same(&mut self, module: &Module, x: E, y: E) -> Result<Option<bool>> {
        let Some((question, unknowns)) = self.finished(&[x, y])? else { return Ok(None) };
        // Terms that differ may still agree once their holes are filled.
        if unknowns.iter().any(|u| matches!(u, Unknown::Hole(_))) { return Ok(None); }
        let Answer::Same(same) = self.answer(module, question, &[x, y]) else { return Ok(None) };
        Ok(Some(same))
    }

    /// The outside of a term, for someone who asks what the kernel is asked.
    fn a_question(&self, module: &Module, x: E) -> String {
        fn write(a: &Arena, module: &Module, x: E, depth: usize, out: &mut String) {
            let mut args = vec![];
            let mut head = a.solved(x);
            while let App(f, x) = a.get(head) { args.push(x); head = a.solved(f); }
            match a.get(head) {
                Global(id, _) => out.push_str(&module.display_name(id).unwrap_or_else(|| format!("#{id}"))),
                Meta(_) => out.push('?'),
                Var(_) => out.push('_'),
                Lam(..) => out.push('λ'),
                Zero => out.push('0'),
                Lit(n) => out.push_str(&n.to_string()),
                _ => out.push('…'),
            }
            if args.is_empty() { return }
            if depth == 0 || out.len() > 200 { return out.push_str("(…)") }
            out.push('(');
            for (i, &x) in args.iter().rev().enumerate() {
                if i != 0 { out.push_str(", ") }
                write(a, module, x, depth - 1, out);
            }
            out.push(')');
        }
        let mut out = String::new();
        write(self, module, x, 3, &mut out);
        out
    }

    fn run_query(
        db: &mut k1_arena::Arena,
        pool: &mut QuestionPool,
        question: &Question,
        fuel: &mut k::Fuel,
    ) -> k::Result<Answer> {
        let Question { params, ctx, terms: sent, holes, .. } = question;
        match &sent[..] {
            [x] => db
                .evaluate_with(
                    *params,
                    fuel,
                    pool,
                    |pool, db| {
                        pool.start_emit();
                        let mut ctx_ids = Vec::with_capacity(ctx.len());
                        for &c in ctx {
                            ctx_ids.push(pool.emit_one(db, c)?);
                        }
                        let e = pool.emit_one(db, *x)?;
                        Ok((ctx_ids, e))
                    },
                    |pool, db, head| {
                        pool.start_import();
                        pool.import_one(db, head)
                    },
                )
                .map(Answer::Head),
            [x, y] if !holes.is_empty() => db
                .matching_with(
                    *params,
                    holes,
                    fuel,
                    pool,
                    |pool, db| {
                        pool.start_emit();
                        let mut ctx_ids = Vec::with_capacity(ctx.len());
                        for &c in ctx {
                            ctx_ids.push(pool.emit_one(db, c)?);
                        }
                        let a = pool.emit_one(db, *x)?;
                        let b = pool.emit_one(db, *y)?;
                        Ok((ctx_ids, a, b))
                    },
                    |pool, db, noted| {
                        pool.start_import();
                        let mut pairs = Vec::with_capacity(noted.len());
                        for (under, l, r) in noted {
                            let mut u = Vec::with_capacity(under.len());
                            for &d in under {
                                u.push(pool.import_one(db, d)?);
                            }
                            let left = pool.import_one(db, *l)?;
                            let right = pool.import_one(db, *r)?;
                            pairs.push(QPair { under: u, left, right });
                        }
                        Ok(pairs)
                    },
                )
                .map(Answer::Matching),
            [x, y] => db
                .agree_with(*params, fuel, pool, |pool, db| {
                    pool.start_emit();
                    let mut ctx_ids = Vec::with_capacity(ctx.len());
                    for &c in ctx {
                        ctx_ids.push(pool.emit_one(db, c)?);
                    }
                    let a = pool.emit_one(db, *x)?;
                    let b = pool.emit_one(db, *y)?;
                    Ok((ctx_ids, a, b))
                })
                .map(Answer::Same),
            _ => unreachable!("one term or two"),
        }
    }

    /// Ask about `terms`, unless the answer is known.
    fn answer(&mut self, module: &Module, mut question: Question, terms: &[E]) -> Answer {
        question.sealed = module.sealed_mode.get() && module.sealed_db.is_some();
        // Keep half the steps, so that a term too slow for the kernel can
        // still be compared some other way.
        let half = (self.levels.fuel / 2) as u64;
        match self.questions.answers.get(&question) {
            Some(Answer::Unknown(steps)) if *steps < half => {}
            Some(known) => return known.clone(),
            None => {}
        }
        let _kernel = trace::phase_of(trace::KERNEL, "questions");
        let mut fuel = k::Fuel::new(half);
        let result = if question.sealed {
            module.sync_sealed().and_then(|()| {
                let mut db = module.sealed_db.as_ref().unwrap().borrow_mut();
                Self::run_query(&mut db, &mut self.questions.pool, &question, &mut fuel)
            })
        } else {
            let mut db = module.db.borrow_mut();
            Self::run_query(&mut db, &mut self.questions.pool, &question, &mut fuel)
        };
        let answer = match result {
            Ok(answer) => answer,
            Err(k::Error::Fuel) => Answer::Unknown(half),
            Err(_) => Answer::Rejected,
        };
        if trace::watched() {
            module.count_opened("questions");
            let detail = terms
                .iter()
                .map(|&x| self.a_question(module, x))
                .collect::<Vec<_>>()
                .join(if question.holes.is_empty() { " =? " } else { " ≟ " });
            let key = question
                .terms
                .iter()
                .fold(0u64, |key, q| key.rotate_left(1) ^ u64::from(q.0));
            let outcome = if matches!(answer, Answer::Unknown(_) | Answer::Rejected) {
                trace::Outcome::Failed
            } else {
                trace::Outcome::Done
            };
            trace::annotate(detail, key, outcome, 0);
        }
        self.levels.fuel -= (half - fuel.remaining()) as usize;
        self.questions.answers.insert(question, answer.clone());
        answer
    }

    /// Export terms, with the types of the variables and holes they mention.
    fn finished(&mut self, roots: &[E]) -> Result<Option<Export>> {
        let start = self.levels.fuel;
        let base = self.scope.len() as u32;
        let mut seen = HashSet::default();
        let mut unknowns = vec![];
        let mut known = true;
        for &x in roots {
            known = known && self.collect(x, base, &mut seen, &mut unknowns)?;
        }
        // Looking may cost at most a quarter of the work done in between, and
        // small terms are quicker to evaluate than to send.
        let gap = (4 * (start - self.levels.fuel)).max(PATIENCE);
        self.next_ask = self.levels.fuel.saturating_sub(gap);
        if !known { return Ok(None); }
        let mut ctx = Vec::with_capacity(unknowns.len());
        let mut params = 0u16;
        for (i, &u) in unknowns.iter().enumerate() {
            let (ty, base) = self.type_of_unknown(u);
            let Some(ty) = self.send(ty, base, &unknowns[..i])? else { return Ok(None) };
            params = params.max(self.questions.pool.max_param(ty));
            ctx.push(ty);
        }
        let mut terms = Vec::with_capacity(roots.len());
        for &root in roots {
            let Some(t) = self.send(root, base, &unknowns)? else { return Ok(None) };
            params = params.max(self.questions.pool.max_param(t));
            terms.push(t);
        }
        Ok(Some((Question { params, sealed: false, ctx, terms, holes: vec![] }, unknowns)))
    }

    /// The type of a variable or hole, and how many variables it can mention.
    fn type_of_unknown(&self, u: Unknown) -> (E, u32) {
        match u {
            Unknown::Local(p) => (self.scope[p as usize], p),
            Unknown::Hole(m) => (self.hole_type(m), 0),
        }
    }

    /// Add the variables and holes of `root` to `out`, each after those that
    /// its type mentions. `root` stands under the first `base` variables.
    fn collect(&mut self, root: E, base: u32, seen: &mut HashSet<(E, u32, u32)>, out: &mut Vec<Unknown>) -> Result<bool> {
        let mut todo = vec![(root, 0)];
        while let Some((x, depth)) = todo.pop() {
            let x = self.solved(x);
            if self.stands_alone(x) || !seen.insert((x, depth, base)) { continue; }
            self.tick(0)?;
            if seen.len() > NODES { return Ok(false); }
            let node = self.get(x);
            let unknown = match node {
                Meta(m) => Unknown::Hole(m),
                Var(i) if i >= depth => match base.checked_sub(i - depth + 1) {
                    Some(p) => Unknown::Local(p),
                    None => return Ok(false),
                },
                _ => {
                    node.map(|y, binds| { todo.push((y, depth + binds)); Ok(y) })?;
                    continue;
                }
            };
            if out.contains(&unknown) { continue; }
            let (ty, base) = self.type_of_unknown(unknown);
            if !self.collect(ty, base, seen, out)? { return Ok(false); }
            out.push(unknown);
        }
        Ok(true)
    }

    /// Convert a leaf `solve::Node` directly into a `QuestionPool` `QId`, or `None` for compound nodes.
    /// Returns `Some(None)` if a universe level is unsolved or overflows.
    fn send_leaf(&mut self, node: solve::Node) -> Option<Option<QId>> {
        match node {
            Var(i) => Some(self.questions.pool.push(QNode::Var(i)).ok()),
            Lit(n) => Some(self.questions.pool.push(QNode::Lit(n)).ok()),
            Big(bi) => {
                let words = self.big[bi as usize].clone();
                Some(self.questions.pool.intern_big(&words).ok())
            }
            Nat => Some(self.questions.pool.push(QNode::Atom(Tag::Nat)).ok()),
            Zero => Some(self.questions.pool.push(QNode::Atom(Tag::Zero)).ok()),
            Global(id, 0) | Rec(id, 0) => Some(self.questions.pool.push(QNode::Const(id, 0)).ok()),
            Global(id, args) | Rec(id, args) => {
                let n_args = self.levels.args(args).len();
                let mut lids = Vec::with_capacity(n_args);
                for j in 0..n_args {
                    let l = self.levels.args(args)[j];
                    let lid = if l == 0 {
                        0
                    } else {
                        let Ok(resolved) = self.levels.tactic_level(l) else { return Some(None) };
                        let Ok(lid) = self.questions.pool.intern_level(&resolved) else { return Some(None) };
                        lid
                    };
                    lids.push(lid);
                }
                let Ok(list_id) = self.questions.pool.intern_level_list(lids) else { return Some(None) };
                Some(self.questions.pool.push(QNode::Const(id, list_id)).ok())
            }
            Meta(_) => Some(None),
            n => {
                let l = n.level()?;
                let Some(tag) = n.tag() else { return Some(None) };
                let lid = if l == 0 {
                    0
                } else {
                    let Ok(resolved) = self.levels.tactic_level(l) else { return Some(None) };
                    let Ok(lid) = self.questions.pool.intern_level(&resolved) else { return Some(None) };
                    lid
                };
                Some(self.questions.pool.push(QNode::Level(tag, lid)).ok())
            }
        }
    }

    /// Convert a compound `solve::Node` into a `QuestionPool` `QId` using children in `sent`.
    fn send_compound(&mut self, node: solve::Node, depth: u32, sent: &HashMap<(E, u32), QId>) -> Option<QId> {
        let tag = node.tag()?;
        let mut kids = [QId(0); 4];
        let mut len = 0usize;
        let _ = node.map(|y, binds| {
            kids[len] = sent[&(self.solved(y), depth + binds)];
            len += 1;
            Ok(y)
        });
        let qnode = match len {
            1 => QNode::Unary(tag, kids[0]),
            2 => QNode::Binary(tag, kids[0], kids[1]),
            3 => QNode::Ternary(tag, kids[0], kids[1], kids[2]),
            4 => QNode::ElimNat(kids[0], kids[1], kids[2], kids[3]),
            _ => return None,
        };
        self.questions.pool.push(qnode).ok()
    }

    /// Export `root`, which stands under `base` variables, to where only
    /// `unknowns` are in scope, directly as a flat `QuestionPool` `QId`.
    fn send(&mut self, root: E, base: u32, unknowns: &[Unknown]) -> Result<Option<QId>> {
        // Values under evaluation can nest far deeper than source terms, so
        // convert the parts of each term before the term itself.
        let root_solved = self.solved(root);
        if self.stands_alone(root_solved)
            && let Some(q) = self.sent_q.get(root_solved)
        {
            return Ok(Some(q));
        }
        let mut sent: HashMap<(E, u32), QId> = HashMap::default();
        self.questions.pool.send_stack.clear();
        self.questions.pool.send_stack.push((root_solved, 0u32, false));
        while let Some((x, depth, ready)) = self.questions.pool.send_stack.pop() {
            if sent.contains_key(&(x, depth)) { continue; }
            let alone = self.stands_alone(x);
            if alone && let Some(q) = self.sent_q.get(x) {
                sent.insert((x, depth), q);
                continue;
            }
            let node = self.get(x);
            let unknown = match node {
                Meta(m) => Some(Unknown::Hole(m)),
                Var(i) if i >= depth => Some(Unknown::Local(base - 1 - (i - depth))),
                _ => None,
            };
            let q = if let Some(u) = unknown {
                let i = unknowns.iter().rev().position(|&v| v == u).ok_or("unknown is not in scope")?;
                let Ok(q) = self.questions.pool.push(QNode::Var(depth + i as u32)) else { return Ok(None) };
                q
            } else if ready {
                let Some(q) = self.send_compound(node, depth, &sent) else { return Ok(None) };
                q
            } else {
                self.tick(0)?;
                if let Some(leaf) = self.send_leaf(node) {
                    let Some(q) = leaf else { return Ok(None) };
                    q
                } else {
                    self.questions.pool.send_stack.push((x, depth, true));
                    let mut kids = [(E::NAT, 0u32); 4];
                    let mut n_kids = 0usize;
                    let _ = node.map(|y, binds| {
                        kids[n_kids] = (self.solved(y), depth + binds);
                        n_kids += 1;
                        Ok(y)
                    });
                    for &(ky, kd) in &kids[..n_kids] {
                        if !sent.contains_key(&(ky, kd)) {
                            self.questions.pool.send_stack.push((ky, kd, false));
                        }
                    }
                    continue;
                }
            };
            if alone && self.questions.pool.max_param(q) == 0 {
                self.sent_q.insert(x, q);
            }
            sent.insert((x, depth), q);
        }
        Ok(Some(sent[&(root_solved, 0)]))
    }
}

#[test]
fn an_answer_outlives_the_attempt_that_asked() -> Result<()> {
    let mut module = Module::default();
    let ast = s::parse_file("fn down(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => down(k) } }");
    module.extend_with(&ast, drop)?;
    let down = module.names.get("down").unwrap();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(GAS as usize);
    let mut ask = |many: u64| -> Result<usize> {
        let (mark, before) = (a.mark(), a.levels.fuel);
        let (f, n) = (a.put(Global(down, 0))?, a.put(Lit(many))?);
        let call = a.put(App(f, n))?;
        let head = a.ask_head(&module, call)?.ok_or("no answer")?;
        assert!(matches!(a.get(head), Zero | Lit(0)));
        a.rollback(mark);
        Ok(before - a.levels.fuel)
    };
    let (first, again) = (ask(200)?, ask(200)?);
    assert!(again < 20 && first > 200, "{first} steps, then {again}");
    // Another number is another question.
    assert!(ask(201)? > 200);
    Ok(())
}

#[test]
fn question_params_ignores_unrelated_level_slots() -> Result<()> {
    let mut module = Module::default();
    let ast = s::parse_file("
        fn down(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => down(k) } }
        fn poly<A>(x: A) -> A { x }
    ");
    module.extend_with(&ast, drop)?;
    let down = module.names.get("down").unwrap();
    let poly = module.names.get("poly").unwrap();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(GAS as usize);
    let (f, n) = (a.put(Global(down, 0))?, a.put(Lit(200))?);
    let call = a.put(App(f, n))?;
    let (q0, _) = a.finished(&[call])?.ok_or("expected question")?;
    assert_eq!(q0.params, 0);
    assert!(a.ask_head(&module, call)?.is_some());
    assert_eq!(a.questions.answers.len(), 1);
    // Allocating unrelated universe slots must not invalidate cached constant-level questions.
    let _ = a.levels.fresh_args(4)?;
    let (q1, _) = a.finished(&[call])?.ok_or("expected question")?;
    assert_eq!(q1.params, 0);
    let before = a.levels.fuel;
    assert!(a.ask_head(&module, call)?.is_some());
    assert_eq!(a.questions.answers.len(), 1);
    assert!(before - a.levels.fuel < 20);
    // A term referencing a concrete rigid level parameter gets the exact minimal bound.
    let mut a2 = Arena::default();
    a2.reset();
    a2.levels.raise(GAS as usize);
    let poly_ast = s::parse_file("fn header<A, B>(x: A, y: B) -> A { x }");
    let s::Item::Fn(ref header, ..) = poly_ast[poly_ast.roots[0]].kind.item else { unreachable!() };
    a2.levels.bind(&poly_ast, &[header])?;
    let p = a2.levels.put(k::LevelExpr::param(1))?;
    let ls = a2.levels.list(vec![p])?;
    let n2 = a2.put(Lit(200))?;
    let p_head = a2.put(Global(poly, ls))?;
    let p_ty = a2.put(App(p_head, E::NAT))?;
    let p_call = a2.put(App(p_ty, n2))?;
    let (qp0, _) = a2.finished(&[p_call])?.ok_or("expected poly question")?;
    assert_eq!(qp0.params, 2);
    let _ = a2.levels.fresh_args(5)?;
    let (qp1, _) = a2.finished(&[p_call])?.ok_or("expected poly question")?;
    assert_eq!(qp1.params, 2);
    Ok(())
}

#[test]
fn rejected_question_is_not_retried_at_higher_fuel() {
    let module = Module::default();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(1000);
    // Out-of-scope variable produces a definite kernel rejection, not `Error::Fuel`.
    let v3 = a.questions.pool.push(QNode::Var(3)).unwrap();
    let bad = Question {
        params: 0,
        sealed: false,
        ctx: vec![],
        terms: vec![v3],
        holes: vec![],
    };
    assert!(matches!(a.answer(&module, bad.clone(), &[]), Answer::Rejected));
    a.levels.raise(100_000);
    let before = a.levels.fuel;
    assert!(matches!(a.answer(&module, bad, &[]), Answer::Rejected));
    assert_eq!(a.levels.fuel, before);
}
