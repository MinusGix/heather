//! What the search for an instance finds, and what it refuses.
mod programs;
use programs::check;

const INSTANCES: &str = include_str!("instances.hthr");

#[test]
fn an_instance_is_made_of_others() {
    let (ok, text) = check("instances", &[INSTANCES.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    // `next` has no instance for any answer.
    ("theorem t(next: ℕ → Machine): cost(then(ask(), next)) = 1 { Refl() }", "there is no instance of `Costs(then(ask(), next), ?0)`"),
    // There is one for each `n`, but the number has to be the same for all.
    ("fn waits(n: ℕ) → Machine { match n { 0 => Done(0), k + 1 => Ask(λ _ => waits(k)) } }
      inst fn costs_waits({ n: ℕ }) → Costs(waits(n), n) { Costs::mk() }
      theorem t: cost(then(ask(), λ n => waits(n))) = 1 { Refl() }", "there is no instance of `Costs(then(ask(), λ n => waits(n)), ?0)`"),
    // The mark fits here and leads back to the same goal. That isn't tried again and again.
    ("theorem t(m: Machine): cost(m) = 1 { Refl() }", "there is no instance of `Costs(m, ?0)`"),
    ("theorem t(m: Machine): cost(then(ask(), λ _ => mark(m))) = 1 { Refl() }", "there is no instance of `Costs(then(ask(), λ _ => mark(m)), ?0)`"),
    // The search ends if each need has a larger one, also if that is behind a name.
    ("class Grows(n: ℕ) { }
      fn more(n: ℕ) → ℕ { n + (n + 1) }
      inst fn grows({ n: ℕ }, inst l: Grows(more(n))) → Grows(n) { Grows::mk() }
      fn ends(n: ℕ, inst l: Grows(n)) → ℕ { n }
      theorem t(n: ℕ): ends(n) = n { Refl() }", "there is no instance of `Grows(n)`"),
    ("class Loops(n: ℕ) { }
      inst fn loops({ n: ℕ }, inst l: ∀ k: ℕ, Loops(n + k)) → Loops(n) { Loops::mk() }
      fn ends(n: ℕ, inst l: Loops(n)) → ℕ { n }
      theorem t: ends(3) = 3 { Refl() }", "there is no instance of `Loops(3)`"),
];

#[test]
fn what_no_instance_gives_is_refused() {
    let sources: Vec<_> = REFUSED.iter().map(|(source, _)| format!("{INSTANCES}\n{source}")).collect();
    for ((source, expected), (ok, text)) in REFUSED.iter().zip(check("no_instances", &sources)) {
        assert!(!ok && text.contains(expected), "{source}\n{text}");
    }
}
