//! What a level gives the player to work with: its **inventory**
//! (docs/infrastructure/web-build-design.md §4, "Unlocks").
//!
//! A lemma is **unlocked** for a level when it is in scope there and the
//! level does not hold it back:
//!
//! - an earlier level's lemma, from the level after it on (the level is
//!   checked after the earlier ones' reference solutions);
//! - a given declaration, from the first level whose statement comes after
//!   it in the file;
//! - every lemma and declaration of a world the world imports.
//!
//! What a level holds back are the words its restrictions forbid
//! ([`Level::forbidden`]): a word a later level `@introduces`, or one this
//! level `@forbid`s. So `// @introduces add_comm` on a level unlocks an
//! imported or given `add_comm` there, and it is locked before. The
//! inventory says which: every entry is new here, available, or locked
//! (with the level that unlocks it). Locks are the restrictions' own, so
//! the inventory and the checker cannot disagree.
//!
//! **Moves** are the words the levels introduce that are not declarations
//! of the world or of a world it imports: `refl`, `rewrite`, `match`, `λ`,
//! the prelude's `sym`. A player has the moves of every world the world
//! builds on, however far back, and of this world's levels so far.

use crate::json::Json;
use crate::world::{Level, World};

/// An entry's standing at a level.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum State {
    /// Unlocked at this level: introduced here, the lemma of the level just
    /// before, or given code that comes into scope here.
    New,
    Available,
    /// In scope but held back, with the title of the level that unlocks
    /// it, or `None` where this level forbids it itself.
    Locked(Option<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// The word a body writes to use it.
    pub word: String,
    /// A lemma's statement, a definition's one-line signature, a move's word.
    pub text: String,
    /// A definition's full text.
    pub source: Option<String>,
    /// The imported world it comes from, by id; `None` for this world's
    /// and for moves.
    pub world: Option<String>,
    /// The title of the level that proved a lemma; `None` for given code.
    pub proved_in: Option<String>,
    pub state: State,
    /// A definition's other words held back here (an inductive's
    /// constructors), each with the level that unlocks it.
    pub locked_words: Vec<(String, Option<String>)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Inventory {
    pub moves: Vec<Entry>,
    pub lemmas: Vec<Entry>,
    pub definitions: Vec<Entry>,
}

/// The inventory of level `k` of `world`. `imported` are the worlds it
/// imports, by id (their declarations are in scope); `upstream` every world
/// it builds on, however far back (their moves are known).
pub fn inventory(world: &World, k: usize, imported: &[(String, World)], upstream: &[World]) -> Inventory {
    let level = &world.levels[k];
    let lock = |word: &str| level.forbidden.iter().find(|(w, _)| w == word).map(|(_, by)| by.clone());
    let state = |word: &str, new: bool| match lock(word) {
        Some(by) => State::Locked(by),
        None if new || level.introduces.iter().any(|w| w == word) => State::New,
        None => State::Available,
    };
    let mut inv = Inventory::default();
    let mut declared: Vec<String> = Vec::new();

    let mut given = |inv: &mut Inventory, g: &crate::world::Given, from: Option<&str>, new: bool| {
        declared.extend(g.words.iter().cloned());
        let entry = Entry {
            word: g.name.clone(),
            text: g.signature.clone(),
            source: Some(g.source.clone()),
            world: from.map(String::from),
            proved_in: None,
            state: state(&g.name, new),
            locked_words: g.words[1..].iter().filter_map(|w| Some((w.clone(), lock(w)?))).collect(),
        };
        if matches!(g.kind, "theorem" | "axiom") {
            inv.lemmas.push(Entry { text: statement_of(&g.signature), source: None, ..entry });
        } else {
            inv.definitions.push(entry);
        }
    };
    let lemma = |l: &Level, from: Option<&str>, new: bool| Entry {
        word: l.name.clone(),
        text: statement_of(&l.header),
        source: None,
        world: from.map(String::from),
        proved_in: Some(l.title.clone()),
        state: state(&l.name, new),
        locked_words: Vec::new(),
    };

    // This world: given code and lemmas in file order, as far as level k.
    let mut at = 0;
    for j in 0..=k {
        while let Some(g) = world.given.get(at).filter(|g| g.level == j) {
            given(&mut inv, g, None, j == k && k > 0);
            at += 1;
        }
        if j < k {
            inv.lemmas.push(lemma(&world.levels[j], None, j + 1 == k));
        }
    }
    // The worlds it imports: all of each.
    for (id, w) in imported {
        for g in &w.given {
            given(&mut inv, g, Some(id), false);
        }
        inv.lemmas.extend(w.levels.iter().map(|l| lemma(l, Some(id), false)));
    }
    declared.extend(world.levels.iter().map(|l| l.name.clone()));
    for (_, w) in imported {
        declared.extend(w.levels.iter().map(|l| l.name.clone()));
    }

    // Moves: what the worlds it builds on introduced, then its own levels'.
    let known = upstream.iter().flat_map(|w| &w.levels).flat_map(|l| l.introduces.iter().map(move |w| (w, false)));
    let own = world.levels[..=k].iter().enumerate().flat_map(|(j, l)| l.introduces.iter().map(move |w| (w, j == k)));
    for (word, new) in known.chain(own) {
        if declared.contains(word) || inv.moves.iter().any(|m| m.word == *word) {
            continue;
        }
        inv.moves.push(Entry {
            word: word.clone(),
            text: word.clone(),
            source: None,
            world: None,
            proved_in: None,
            state: state(word, new),
            locked_words: Vec::new(),
        });
    }
    inv
}

/// The worlds `world` imports, by id, and every world it builds on, however
/// far back: the modules `source` has that parse as worlds (the page's
/// session holds each world as a module named by its id).
pub fn worlds_under<'a>(world: &World, source: impl Fn(&str) -> Option<&'a str>) -> (Vec<(String, World)>, Vec<World>) {
    let parsed = |id: &str| source(id).and_then(|src| crate::parse_world(src).ok());
    let imported: Vec<(String, World)> = world.imports.iter().filter_map(|id| Some((id.clone(), parsed(id)?))).collect();
    let mut seen: Vec<String> = Vec::new();
    let mut upstream = Vec::new();
    let mut stack: Vec<String> = world.imports.clone();
    while let Some(id) = stack.pop() {
        if seen.contains(&id) {
            continue;
        }
        seen.push(id.clone());
        if let Some(w) = parsed(&id) {
            stack.extend(w.imports.iter().cloned());
            upstream.push(w);
        }
    }
    (imported, upstream)
}

/// A lemma's statement from its header: `name(params): claim`.
fn statement_of(header: &str) -> String {
    let one_line = header.split_whitespace().collect::<Vec<_>>().join(" ");
    let one_line = one_line.strip_suffix('{').unwrap_or(&one_line).trim_end();
    ["theorem ", "axiom "].iter().find_map(|kw| one_line.strip_prefix(kw)).unwrap_or(one_line).to_string()
}

impl Entry {
    pub fn to_json(&self) -> Json {
        let (state, by) = match &self.state {
            State::New => ("new", None),
            State::Available => ("available", None),
            State::Locked(by) => ("locked", by.as_deref()),
        };
        Json::Obj(vec![
            ("word", Json::str(&self.word)),
            ("text", Json::str(&self.text)),
            ("source", Json::opt_str(self.source.as_deref())),
            ("world", Json::opt_str(self.world.as_deref())),
            ("proved_in", Json::opt_str(self.proved_in.as_deref())),
            ("state", Json::str(state)),
            ("unlocked_by", Json::opt_str(by)),
            (
                "locked_words",
                Json::Arr(
                    self.locked_words
                        .iter()
                        .map(|(w, by)| Json::Obj(vec![("word", Json::str(w)), ("unlocked_by", Json::opt_str(by.as_deref()))]))
                        .collect(),
                ),
            ),
        ])
    }
}

impl Inventory {
    pub fn to_json(&self) -> Json {
        let list = |entries: &[Entry]| Json::Arr(entries.iter().map(Entry::to_json).collect());
        Json::Obj(vec![("moves", list(&self.moves)), ("lemmas", list(&self.lemmas)), ("definitions", list(&self.definitions))])
    }
}

/// `world` as JSON with each level's inventory added (`inventory`).
pub fn world_json(world: &World, imported: &[(String, World)], upstream: &[World]) -> Json {
    let mut json = world.to_json();
    if let Json::Obj(fields) = &mut json {
        for (key, value) in fields.iter_mut() {
            if *key != "levels" {
                continue;
            }
            if let Json::Arr(levels) = value {
                for (k, level) in levels.iter_mut().enumerate() {
                    if let Json::Obj(level) = level {
                        level.push(("inventory", inventory(world, k, imported, upstream).to_json()));
                    }
                }
            }
        }
    }
    json
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_world;

    const WORLD: &str = "//! # W\n\ninductive B { T, F }\n\ntheorem given_eq(): T = T { refl }\n\n// @level One\n// @introduces refl\ntheorem one(): T = T {\n    refl\n}\n\nfn later() -> B { F }\n\n// @level Two\n// @introduces given_eq, F\ntheorem two(): T = T {\n    given_eq()\n}\n";

    fn find<'a>(entries: &'a [Entry], word: &str) -> &'a Entry {
        entries.iter().find(|e| e.word == word).unwrap_or_else(|| panic!("no `{word}` in {entries:#?}"))
    }

    #[test]
    fn a_given_lemma_is_locked_until_the_level_that_introduces_it() {
        let w = parse_world(WORLD).unwrap();
        let one = inventory(&w, 0, &[], &[]);
        assert_eq!(find(&one.lemmas, "given_eq").state, State::Locked(Some("Two".into())));
        assert_eq!(find(&one.lemmas, "given_eq").text, "given_eq(): T = T");
        // The inductive is in scope, its `F` is not yet.
        let b = find(&one.definitions, "B");
        assert_eq!((b.state.clone(), b.locked_words.clone()), (State::Available, vec![("F".into(), Some("Two".into()))]));
        assert_eq!(one.moves.iter().map(|m| (m.word.as_str(), m.state.clone())).collect::<Vec<_>>(), [("refl", State::New)]);
        // `later` comes after level one's statement: not in scope there.
        assert!(one.definitions.iter().all(|d| d.word != "later"));

        let two = inventory(&w, 1, &[], &[]);
        assert_eq!(find(&two.lemmas, "given_eq").state, State::New);
        assert_eq!(find(&two.lemmas, "one").state, State::New, "the level just before");
        assert_eq!(find(&two.lemmas, "one").proved_in.as_deref(), Some("One"));
        assert_eq!(find(&two.definitions, "later").state, State::New, "given code in scope from here");
        assert!(find(&two.definitions, "B").locked_words.is_empty());
        assert_eq!(find(&two.moves, "refl").state, State::Available);
    }

    #[test]
    fn an_imported_world_brings_its_lemmas_and_moves() {
        let w = parse_world(WORLD).unwrap();
        let next = parse_world("//! # Next\nimport w;\n\n// @level Three\n// @introduces one\ntheorem three(): T = T {\n    one()\n}\n").unwrap();
        let first = inventory(&next, 0, &[("w".into(), w.clone())], &[w]);
        let one = find(&first.lemmas, "one");
        assert_eq!((one.world.as_deref(), one.state.clone()), (Some("w"), State::New));
        assert_eq!(find(&first.lemmas, "two").state, State::Available);
        assert_eq!(find(&first.definitions, "B").world.as_deref(), Some("w"));
        // A word upstream introduced is known, not new; `F` and `given_eq`
        // are declarations, not moves.
        assert_eq!(first.moves.iter().map(|m| (m.word.as_str(), m.state.clone())).collect::<Vec<_>>(), [("refl", State::Available)]);
    }
}
