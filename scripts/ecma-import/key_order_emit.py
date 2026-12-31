"""Preserve the order of the three traversals. Only the first kind sorts by value."""
from source import LIST_KEYS, SORT_KEYS
from structured import require


def definition(clause, plan, prefix=""):
    if clause == LIST_KEYS:
        return f"""fn KeyHistory::{prefix}own_keys<S>(history: KeyHistory<S>, obj: ℕ) → Eval<S, List<PropertyKey>> {{
    Eval::mk(λ s => (Ok(history.ordinary(obj, s)), s))
}}"""
    require(clause == SORT_KEYS, "expected OrdinaryOwnPropertyKeys")
    bounds = plan.bounds
    # +0 through 2^53 - 1 inclusive. Array indices stop one below
    # 2^32 - 1. Rank the other names at the next two distinct positions.
    segments = {
        "index": f"merge_sort(PropertyKey::{prefix}rank, keys.filter(PropertyKey::{prefix}indexed))",
        "name": f"keys.filter(PropertyKey::{prefix}other_name)",
        "symbol": "keys.filter(PropertyKey::symbol)",
    }
    ordered = "\n        ++ ".join(segments[group] for group in plan.segments)
    return f"""// Object type, definitions of integer index and array index.
fn PropertyKey::{prefix}integer_index(k: PropertyKey) → Option<ℕ> {{ k.below(2 ^ {bounds.integer_bits}) }}

fn PropertyKey::{prefix}array_index(k: PropertyKey) → Option<ℕ> {{ k.below(JSSize::maximum({bounds.array_bits}).value) }}

fn PropertyKey::{prefix}indexed(k: PropertyKey) → Bool {{ k.{prefix}array_index().is_some() }}

fn PropertyKey::{prefix}other_name(k: PropertyKey) → Bool {{ ! k.symbol() && ! k.{prefix}indexed() }}

fn PropertyKey::{prefix}rank(k: PropertyKey) → ℕ {{
    match k.{prefix}array_index() {{
        Some(i) => i,
        None => Bool::select(k.symbol(), 2 ^ {bounds.array_bits}, JSSize::maximum({bounds.array_bits}).value),
    }}
}}

fn KeyHistory::{prefix}arrange(keys: List<PropertyKey>) → List<PropertyKey> {{
    {ordered}
}}

fn KeyHistory::{prefix}ordinary<S>(history: KeyHistory<S>, obj: ℕ, state: S) → List<PropertyKey> {{
    KeyHistory::{prefix}arrange(history.created(obj, state))
}}"""


def compare(rule, plan):
    name, args = ("own_keys", "obj") if rule.clause == LIST_KEYS else ("ordinary", "obj, state")
    state = "" if rule.clause == LIST_KEYS else ", state: S"
    return f"""// {rule.label}
{definition(rule.clause, plan, "candidate_")}

theorem KeyHistory::compare_{name}<S>(history: KeyHistory<S>, obj: ℕ{state}):
    history.candidate_{name}({args}) = history.{name}({args})
{{
    Refl()
}}"""
