# minimal-hitting-set-proof

This repository contains machine-checked proofs, in Rocq, Lean 4, Agda and Isabelle/HOL, of the identity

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

For what we learned by comparing the formalizations, see [INSIGHTS.md](INSIGHTS.md).

## Repository layout

| Path | Contents |
|---|---|
| `rocq/` | Rocq / MathComp formalization |
| `lean/` | Lean 4 / Mathlib formalization |
| `agda/` | Agda / agda-stdlib formalization |
| `isabelle/` | Isabelle/HOL formalization |
| `INSIGHTS.md` | Insights from comparing the formalizations |
| `rocq-original/` | The original Rocq proof, kept for reference (not built by CI; see [below](#the-original-rocq-proof)) |
| `rocq-pi8027/` | A variant of the original Rocq proof from [a gist by Kazuhiko Sakaguchi (pi8027)](https://gist.github.com/pi8027/bfbeeff4d1e9e1b0e3ec6ff20680cc12) (Coq 8.8 / MathComp 1.7) |

## Structure common to all formalizations

Each formalization has two versions of the theorem:

- a **general version**, for families of arbitrary (possibly infinite) sets, and
- a **finite version**, for finite sets, where `F♯` and `F ↘ G` are computable.

| | General version | Finite version |
|---|---|---|
| Rocq | `rocq/theories/Basic.v`: sets are predicates `T -> Prop`, equality is `≐` | `rocq/theories/Finite.v`: `{set {set U}}` for a `finType` `U`, equality is `=` |
| Lean | `lean/MinimalHittingSets/Basic.lean`: `Set (Set α)`, equality is `=` | `lean/MinimalHittingSets/Finset.lean`: `Finset (Finset α)`, equality is `=` |
| Agda | `agda/src/MinimalHittingSets/Basic.agda`: sets are predicates `Pred A 0ℓ`, equality is `≐` | `agda/src/MinimalHittingSets/Finite.agda`: lists of `Subset n`, equality is `≡` |
| Isabelle/HOL | `isabelle/Basic.thy`: `'a set set`, equality is `=` | `isabelle/Finite.thy`: the same `'a set set` for a type `'a :: enum`, made executable by code equations |

Here `≐` is mutual inclusion. Rocq without axioms and Agda have no function or propositional
extensionality, so their general versions state the theorem with `≐`, and need one extra lemma:
`F♯` is closed under `≐`.

Minimality is defined once, as in Mathlib's `Minimal`:
`X` is minimal for `P` if `P X` holds and every `Y` with `P Y` and `Y ⊆ X` satisfies `X ⊆ Y`.
The finite Rocq version uses MathComp's `minset`, which is the boolean counterpart.
*Irreducibility* (no single element can be removed) is not a separate definition. It appears
only as a characterization lemma, which also makes minimality decidable in the Lean, Agda and
Isabelle finite versions.

### Proof outline

It is enough to show that, for every `X ∈ F♯`,

```
(∃ Y ∈ (F ∪ G)♯, Y ⊆ X)  ↔  X ∈ (F ∪ G)♯
```

(`exists_subset_iff_mem` in Lean and Isabelle, `mem_of_subset` in Rocq and `mem-of-subset` in
Agda for the non-trivial direction).

- `←`: take `Y = X`.
- `→`: suppose `Y ∈ (F ∪ G)♯` and `Y ⊆ X`. Since `Y` hits `F ∪ G`, it also hits `F`.
  `X` is a minimal hitting set of `F` and `Y ⊆ X`, so `X = Y`. Hence `X ∈ (F ∪ G)♯`.

The proof uses neither excluded middle nor finiteness. The Agda and Rocq general versions
are checked without any axioms.

## Rocq version

The Rocq version is in `rocq/`. It requires Rocq 9.0 or later and MathComp 2.5 or later.
To build it, run:

```sh
cd rocq
make
```

| File | Contents |
|---|---|
| `theories/Basic.v` | The general version. Sets are `T -> Prop`, and the theorem is `F♯ ↘ (F ∪ G)♯ ≐ F♯ ∖ (F ∪ G)♯`. |
| `theories/Finite.v` | The finite version, with MathComp's `finset`. The theorem is `F♯ ↘ (F :\|: G)♯ = F♯ :\: (F :\|: G)♯`. |

There are no computational examples for Rocq. MathComp locks `{set _}`, `#|_|` and `\subset`
with `HB.lock`, and the enumeration of `'I_n` goes through the opaque lemma `idP`. As a result,
`vm_compute` cannot evaluate expressions such as `F♯`.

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

CI runs `lake build --wfail`, which also fails on warnings, and checks with
[axiom-audit](https://github.com/leanprover-community/axiom-audit) that every declaration
depends only on `propext`, `Classical.choice` and `Quot.sound`.

### Files

| File | Contents |
|---|---|
| `MinimalHittingSets/Basic.lean` | The theorem for `Set (Set α)`, where `α` is an arbitrary type |
| `MinimalHittingSets/Finset.lean` | The theorem for `Finset (Finset α)`; `F♯` and `F ↘ G` are computable |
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
  such predicates. The type `Family A` is `Pred (Pred A 0ℓ) 1ℓ`. The main theorem is stated with
  mutual inclusion `_≐_`:

  ```agda
  main-theorem : (F ♯ ↘ (F ∪ G) ♯) ≐ (F ♯ ∩ ∁ ((F ∪ G) ♯))
  ```

  The proof uses the lemma `♯-resp-≐`: `F ♯` is closed under `_≐_`.
- **Finite version.** A set is a `Subset n` (a bit vector), and a family is a `List (Subset n)`.
  `F ♯` is computed by filtering the list of all subsets. Minimality is decided through
  irreducibility (`minimal⇒irreducible` and `irreducible⇒minimal`). Both sides of the main
  theorem filter the same list `F ♯`, so the main theorem holds as an equality of lists:

  ```agda
  main-theorem : ∀ F G → F ♯ ↘ (F ++ G) ♯ ≡ F ♯ ∖ (F ++ G) ♯
  ```

## Isabelle/HOL version

The Isabelle/HOL version is in `isabelle/`. It uses Isabelle2026 and only the `HOL` session.

### Building

With the `isabelle` command on `PATH`, run:

```sh
isabelle build -D isabelle
```

On macOS, the command is in the application bundle, for example
`/Applications/Isabelle2026.app/bin/isabelle`.

### Files

| File | Contents |
|---|---|
| `Basic.thy` | The theorem for `'a set set`, where `'a` is an arbitrary type |
| `Finite.thy` | Code equations that make `F♯` and `F ↘ G` executable when `'a` is a finite type of class `enum` |
| `Examples.thy` | The same examples as in the Lean version, checked with `code_simp` |

### Main definitions and theorem

```isabelle
definition is_hitting_set :: "'a set set ⇒ 'a set ⇒ bool" where
  "is_hitting_set F A ⟷ (∀B ∈ F. A ∩ B ≠ {})"

definition minimal :: "('a set ⇒ bool) ⇒ 'a set ⇒ bool" where
  "minimal P A ⟷ P A ∧ (∀B. P B ⟶ B ⊆ A ⟶ A ⊆ B)"

definition minimal_hitting_sets :: "'a set set ⇒ 'a set set" (‹_♯›) where
  "F♯ = {A. minimal (is_hitting_set F) A}"

definition nosupset :: "'a set set ⇒ 'a set set ⇒ 'a set set" (infixl ‹↘› 70) where
  "F ↘ G = {A ∈ F. ∀B ∈ G. ¬ B ⊆ A}"

theorem main_theorem: "F♯ ↘ (F ∪ G)♯ = F♯ - (F ∪ G)♯"
```

HOL has no counterpart of Mathlib's `Minimal`, so `minimal` is defined here. The proofs are
written as structured Isar proofs that follow the proof outline above.

### The finite version

HOL sets are extensional and HOL is classical, so the general definitions and the main theorem
already cover finite types. `main_theorem_finite` is just an instance of `main_theorem`.
What `Finite.thy` adds is executability: for `'a :: enum`, `F♯` is computed by filtering
`Pow (set enum)` with the irreducibility test.

### Example

`Examples.thy` uses the three-element type `finite_3` from HOL's `Enum` theory. Its elements
`a₁`, `a₂` and `a₃` stand for 0, 1 and 2, so `F = {{a₁, a₂}, {a₂, a₃}}` and `G = {{a₁}}`:

```isabelle
lemma "F♯ = {{a₂}, {a₁, a₃}}" by code_simp
lemma "(F ∪ G)♯ = {{a₁, a₂}, {a₁, a₃}}" by code_simp
lemma "F♯ ↘ (F ∪ G)♯ = {{a₂}}" by code_simp
lemma "F♯ - (F ∪ G)♯ = {{a₂}}" by code_simp
```

`code_simp` evaluates with the simplifier, using the code equations, so the results are checked by
the kernel. `eval` would instead trust the code generator. The numeral type `3` from
`HOL-Library` would be closer to `Fin 3`, but its `enum` instance goes through `card UNIV`,
which neither `code_simp` nor `eval` could evaluate here.

## The original Rocq proof

`rocq-original/minimal_hitting_sets.v` is the first formalization, for Rocq 9.1 and MathComp 2.5.
It follows a hand-written proof sketch and differs from the formalizations above:

- It defines minimality twice, as `Minimal` (a `Prop`) and as `Irreducible` (a `bool`), and
  converts between them.
- It uses a function `shrink` to construct a minimal hitting set of `F` below `Y`. This step is
  unnecessary, because `Y ∈ (F ∪ G)♯` already hits `F`. Without `shrink`, the proof needs no
  finiteness, which is what makes the general versions possible.

It is kept for reference and is not built by CI.

## License

This repository is licensed under the BSD 3-Clause License (see [LICENSE](LICENSE)),
except for `rocq-pi8027/`. That directory contains code from
[a gist by Kazuhiko Sakaguchi (pi8027)](https://gist.github.com/pi8027/bfbeeff4d1e9e1b0e3ec6ff20680cc12),
kept for reference only. It is not covered by this license; its copyright remains with its author.
