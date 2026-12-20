# Typed K1 derivations

Both builders take `(&heather_k1::Env, ind_id: u32)` and return
`Result<heather_k1::Decl, Error>`. Pass the **family** ID from a checked block.
They build binders and applications in a fresh `k1_arena::Arena`, export the
type and body, and call `Env::check_decl` without modifying the prefix.
Publish the result with `Env::add` and retain it with its source prefix for replay.
No parser, name lookup or extra globals are required.

## Signatures

```text
Dec P   = (R : Sort 0) → (P → R) → ((P → Empty 0) → R) → R
DecEq T = (x y : T) → Dec (Id T x y)

derive_decidable_eq  : (A : Sort u) → DecEq A → DecEq (T A)
derive_ext           : (A : Sort u) → (a b : S A) →
                       Id F₁ (π₁ a) (π₁ b) → … → Id (S A) a b
```

Repeat the parameter prefix in order for multiple type parameters. Omit it
for closed types. The transparent comparison uses a continuation encoding
of a decision with small result type. Supply a result type and handlers
for equality and refutation. There is no dependency on a particular Bool.
The outer recursor supplies recursive comparisons. Equal constructors use
identity elimination (`J`) to combine field paths. A negative result projects
a hypothetical path to the disputed field or transports unit into an empty
constructor fiber. The opaque extensionality proof uses both case splits and
the same path composition. Projections are recursor terms in field order.

| Target or field | Decision | Extensionality |
|---|---|---|
| Single non-indexed family, zero or more constructors | Yes, including empty enums | Exactly one constructor |
| Direct uniform recursion (nominal Nat, List, trees) | Yes | No |
| Bare type parameter (Option, records) | Caller supplies its decision | Yes |
| Primitive Nat or earlier closed monomorphic nominal family | Inlined recursively | Yes |
| Other closed non-function types | Unsupported | Yes |
| Dependent fields, applied open types, functions, higher-order recursion, mutual blocks, indices or coinduction | Rejected | Rejected |

K1 rejects negative occurrences before a family ID exists. Builders limit
inputs to eight type parameters, sixteen fields per constructor, four levels
of nested nominal fields and a cumulative budget of 4096 (one plus squared
constructor count per expanded family). Arena emission and kernel resource
limits can also return errors. All proof terms use ordinary K1 rules.

For K1DB use `target_type_hash(&block)` with a derivation kind and builder
version. The hash covers normalized K1 v1 input including field order and
universe levels. Compare the full block and dependency identities on a hit.
Globals in emitted declarations are absolute, so preserve the target ID and
prefix or relocate them before rechecking. This crate owns no database state.
