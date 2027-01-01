//! Paths through equations as given, before opening calls or rewriting
//! either side of every other equation. The graph belongs to this one
//! set of facts. Nothing learned under an assumption can escape it.
use super::*;

#[derive(Clone, Copy)]
struct Edge { from: Local, to: Local, proof: Local, back: bool }

impl Edge {
    fn reversed(self) -> Self {
        Self { from: self.to, to: self.from, back: !self.back, ..self }
    }
}

type Edges = HashMap<(Local, Local), Vec<Edge>>;

impl Ground<'_, '_, '_> {
    pub(super) fn linked(&mut self, facts: &[Fact], goal: Local) -> Result<Option<Local>> {
        let N::Id(result, left, right) = self.el.a.get(goal) else { return Ok(None) };
        if left == right || facts.len() < 2 { return Ok(None) }
        self.el.a.levels.charge(facts.len())?;
        let mut edges = Edges::default();
        for &Fact { prop, proof } in facts {
            let N::Id(ty, x, y) = self.el.a.get(prop) else { continue };
            if x == y { continue }
            let edge = Edge { from: x, to: y, proof, back: false };
            edges.entry((ty, x)).or_default().push(edge);
            edges.entry((ty, y)).or_default().push(edge.reversed());
        }
        if edges.is_empty() { return Ok(None) }

        let (mut ty, mut x, mut y) = (result, left, right);
        let mut same = vec![];
        loop {
            if let Some(proof) = self.path_between(&edges, ty, x, y)? {
                if same.is_empty() { return Ok(Some(proof)) }
                // Lift the path through the common applications in one J.
                let motive = self.motive_of(ty, x, |g, mut z, _| {
                    for &f in same.iter().rev() { z = g.el.a.put(N::App(f, z))?; }
                    g.equal(result, left, z)
                })?;
                let base = self.el.a.put(N::Refl(result, left))?;
                return self.el.a.put(N::J(motive, base, proof)).map(Some)
            }
            // A dependent function may change the type of the equation.
            // Keep those applications for the usual dependent rewriting.
            let (N::App(f, a), N::App(g, b)) = (self.el.a.get(x), self.el.a.get(y)) else { break };
            if f != g { break }
            let N::Meta(m) = self.el.a.get(f) else { break };
            let N::Pi(dom, cod) = self.el.a.get(self.el.a.meta_type(m)) else { break };
            if cod != ty || !self.el.a.is_closed(cod) { break }
            self.el.a.tick(0)?;
            same.push(f);
            (ty, x, y) = (dom, a, b);
        }
        Ok(None)
    }

    /// Keep the first shortest path, in the order of the facts. Only
    /// build terms for edges on that path.
    fn path_between(&mut self, edges: &Edges, ty: Local, start: Local, end: Local) -> Result<Option<Local>> {
        if !edges.contains_key(&(ty, end)) { return Ok(None) }
        let mut from = HashMap::default();
        let mut todo = VecDeque::from([start]);
        while let Some(x) = todo.pop_front() {
            let Some(next) = edges.get(&(ty, x)) else { continue };
            self.el.a.levels.charge(next.len())?;
            for &edge in next {
                let y = edge.to;
                if y == start || from.contains_key(&y) { continue }
                from.insert(y, edge);
                if y != end { todo.push_back(y); continue }
                let mut path = vec![];
                let mut at = end;
                while at != start {
                    let link = from[&at];
                    path.push(link);
                    at = link.from;
                }
                // The path is in reverse order. When most links point
                // back, prove it this way and turn the result once.
                if path.iter().filter(|e| e.back).count() > path.len() / 2 {
                    for link in &mut path { *link = link.reversed() }
                    let proof = self.join_path(ty, &path)?;
                    return self.turned(ty, end, proof).map(Some)
                }
                path.reverse();
                return self.join_path(ty, &path).map(Some)
            }
        }
        Ok(None)
    }

    /// Join at the middle so the depth of the proof is logarithmic.
    fn join_path(&mut self, ty: Local, path: &[Edge]) -> Result<Local> {
        if let &[edge] = path {
            return if edge.back { self.turned(ty, edge.to, edge.proof) } else { Ok(edge.proof) }
        }
        let (first, last) = path.split_at(path.len() / 2);
        let a = self.join_path(ty, first)?;
        let b = self.join_path(ty, last)?;
        let motive = self.motive_of(ty, last[0].from, |g, z, _| g.equal(ty, first[0].from, z))?;
        self.el.a.put(N::J(motive, a, b))
    }
}
