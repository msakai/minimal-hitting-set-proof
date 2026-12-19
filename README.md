# minimal-hitting-set-proof

This repository contains machine-checked proofs, in Rocq, Lean 4 and Agda, of the identity

```
f♯ ↘ (f ∪ g)♯ = f♯ \ (f ∪ g)♯
```

from T. Imai, "One-line hack of Knuth's algorithm for minimal hitting set computation
with ZDDs," IPSJ SIG Technical Report, vol. 2015-AL-155, no. 15, Nov. 2015, pp. 1-3.
<https://id.nii.ac.jp/1001/00145799/>

Here, for families of sets `F` and `G`:

- `F♯` is the family of *minimal hitting sets* of `F`, that is, the sets that intersect
  every member of `F` and are minimal with respect to inclusion.
- `F ↘ G` ("nonsupersets") is the family of members of `F` that contain no member of `G`.
- `F \ G` is the ordinary set difference.

## Repository layout

| Path | Contents |
|---|---|
| `rocq/` | Rocq / MathComp formalization |
| `lean/` | Lean 4 / Mathlib formalization |
| `agda/` | Agda / agda-stdlib formalization |
| `rocq-pi8027/` | A variant of the Rocq proof from [a gist by Kazuhiko Sakaguchi (pi8027)](https://gist.github.com/pi8027/bfbeeff4d1e9e1b0e3ec6ff20680cc12) (Coq 8.8 / MathComp 1.7) |

## Rocq version

The Rocq version is in `rocq/`. It requires Rocq 9.0 or later and MathComp 2.5 or later.
To build it, run:

```sh
cd rocq
make
```

## Lean version

The Lean version is in `lean/`. It uses Lean 4 and Mathlib. The exact versions are pinned
in `lean/lean-toolchain` and `lean/lake-manifest.json`.

### Building

With [elan](https://github.com/leanprover/elan) installed, run:

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build
```

### Files

| File | Contents |
|---|---|
| `MinimalHittingSets/Basic.lean` | The theorem for `Set (Set α)`, where `α` is an arbitrary type |
| `MinimalHittingSets/Finset.lean` | The theorem for `Finset (Finset α)`, corresponding to the Rocq version; `F♯` and `F ↘ G` are computable |
| `MinimalHittingSets/Examples.lean` | Small examples checked with `decide` at build time |

### Main definitions and theorem

The following is the `Set` version. The `Finset` version is the same, with `Finset`
in place of `Set`.

```lean
def IsHittingSet (F : Set (Set α)) (A : Set α) : Prop :=
  ∀ B ∈ F, (A ∩ B).Nonempty

def minimalHittingSets (F : Set (Set α)) : Set (Set α) :=
  {A | Minimal (IsHittingSet F) A}        -- notation: F♯

def nosupset (F G : Set (Set α)) : Set (Set α) :=
  {A ∈ F | ∀ B ∈ G, ¬ B ⊆ A}             -- notation: F ↘ G

theorem main_theorem (F G : Set (Set α)) :
    F♯ ↘ (F ∪ G)♯ = F♯ \ (F ∪ G)♯
```

The notations `F♯` and `F ↘ G` are scoped. Use `open MinimalHittingSets` for the `Set` version, or
`open MinimalHittingSets.Finset` for the `Finset` version.

### Proof outline

It is enough to show that, for every `B ∈ F♯`,

```
(∃ A ∈ (F ∪ G)♯, A ⊆ B)  ↔  B ∈ (F ∪ G)♯
```

(the lemma `exists_subset_iff_mem`).

- `←`: take `A = B`.
- `→`: suppose `A ∈ (F ∪ G)♯` and `A ⊆ B`. Since `A` hits `F ∪ G`, it also hits `F`.
  `B` is a minimal hitting set of `F` and `A ⊆ B`, so `A = B`. Hence `B ∈ (F ∪ G)♯`.

### Differences from the Rocq version

- **Single notion of minimality.** `F♯` is defined with Mathlib's `Minimal`. The Rocq
  version defines both `Minimal` and `Irreducible` and converts between them. In Lean,
  irreducibility (no single element can be removed) is a lemma instead:
  `mem_minimalHittingSets_iff_irreducible` and `minimal_isHittingSet_iff_irreducible`.
  In the `Finset` version, this lemma is also what makes `Minimal` decidable.
- **No `shrink`.** The Rocq proof constructs a minimal hitting set of `F` below `A`
  with `shrink`. This step is unnecessary, because `A` already hits `F`. As a consequence,
  the theorem no longer needs finiteness, and the `Set` version holds for an arbitrary
  type `α`.

### Example

The following checks pass in `MinimalHittingSets/Examples.lean`. Here `F = {{0, 1}, {1, 2}}`
and `G = {{0}}` over `Fin 3`:

```lean
example : F♯ = {{1}, {0, 2}} := by decide
example : (F ∪ G)♯ = {{0, 1}, {0, 2}} := by decide
example : F♯ ↘ (F ∪ G)♯ = {{1}} := by decide
example : F♯ \ (F ∪ G)♯ = {{1}} := by decide
```

## Agda version

The Agda version is in `agda/`. It uses Agda 2.8.0 and agda-stdlib 2.4, and is
checked with `--safe --without-K`.

### Building

With Agda 2.8.0 on `PATH`, run:

```sh
cd agda
make
```

`make` downloads agda-stdlib 2.4 into `agda/_deps/`. It registers the library in a
project-local libraries file passed with `--library-file`, so no global Agda configuration is needed.

### Files

| File | Contents |
|---|---|
| `src/MinimalHittingSets/Basic.agda` | The theorem for arbitrary sets, represented as predicates `Pred A 0ℓ`, and families of them |
| `src/MinimalHittingSets/Finite.agda` | The theorem for lists of `Subset n` (subsets of `Fin n`); `F ♯`, `F ↘ G` and `F ∖ G` are computable |
| `src/MinimalHittingSets/Examples.agda` | The same examples as in the Lean version, checked with `refl` |

### Representation of sets

- **General version.** A set over `A` is a predicate `Pred A 0ℓ`, and a family is a predicate on
  such predicates. The type `Family A` is `Pred (Pred A 0ℓ) 1ℓ`. Without function or propositional
  extensionality, two predicates with the same elements need not be equal, so the main theorem is
  stated with mutual inclusion `_≐_`:

  ```agda
  main-theorem : (F ♯ ↘ (F ∪ G) ♯) ≐ (F ♯ ∩ ∁ ((F ∪ G) ♯))
  ```

  For the same reason, the proof needs the lemma `♯-resp-≐`: `F ♯` is closed under `_≐_`.
  The proof is constructive and uses neither excluded middle nor decidability.
- **Finite version.** A set is a `Subset n` (a bit vector), and a family is a `List (Subset n)`.
  `F ♯` is computed by filtering the list of all subsets. Minimality is decided through
  irreducibility (`minimal⇒irreducible` and `irreducible⇒minimal`), as in the Lean `Finset`
  version. Both sides of the main theorem filter the same list `F ♯`, so the main theorem
  holds as an equality of lists:

  ```agda
  main-theorem : ∀ F G → F ♯ ↘ (F ++ G) ♯ ≡ F ♯ ∖ (F ++ G) ♯
  ```

`Minimal P X` is defined as `X ∈ P × (∀ {Y} → Y ∈ P → Y ⊆ X → X ⊆ Y)`, as in Mathlib.
The proof follows the same outline as the Lean version (the lemma `mem-of-subset`).
