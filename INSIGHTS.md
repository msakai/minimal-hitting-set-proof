# Insights from the formalizations

This file collects what we learned by formalizing the same theorem,
`F♯ ↘ (F ∪ G)♯ = F♯ \ (F ∪ G)♯`, in Rocq, Lean 4, Agda and Isabelle/HOL.
It focuses on the places where the character of each tool showed.
See [README.md](README.md) for what is proved and how to build each version.

New insights are added as they come up, so the file grows over time.

## The mathematics

### Generalizing the statement showed that `shrink` was unnecessary

The original Rocq proof (`rocq-original/`) works with finite sets only. It uses a function
`shrink` to build a minimal hitting set of `F` below a given hitting set `Y`. With finite sets in
mind, this step looks natural and is easy to miss.

Stating the theorem for arbitrary `Set`s in Lean made the problem visible. `shrink` needs
finiteness, but `Y ∈ (F ∪ G)♯` already hits `F`, so `shrink` is not needed at all. After that,
the theorem holds without finiteness, and the proof is constructive. Trying a more general
statement turned out to be a good way to find assumptions that are not needed.

The restructured Rocq version (`Basic.v` and `Finite.v`, 238 lines in total) replaces the
original 419-line proof.

### The theorem is constructive, but libraries bring in classical logic

Both directions of the main theorem conclude with a negation, so they need no excluded
middle. The Agda version, checked with `--safe --without-K`, and the axiom-free Rocq `Basic.v`
confirm this. Only the characterization "irreducible ⇒ minimal" needs to decide membership.

In Lean, `#print axioms main_theorem` still lists `Classical.choice` (together with `propext`
and `Quot.sound`). The proof itself is constructive, but classical logic comes in through
Mathlib lemmas and `Decidable` instances. What the logic needs and what a library uses are not
the same thing.

CI checks this for every declaration, not only the main theorems. It runs `axiom-audit: true`
of `leanprover/lean-action@v1` (v1.8.0, which pins axiom-audit v0.1.2) with the default allowlist
`propext`, `Classical.choice` and `Quot.sound`. Run locally with Lean 4.37.1, it reported:
"audited 41 declaration(s) under 'MinimalHittingSets'; all within the allowlist".

## Equality and extensionality

| | General version | Finite version |
|---|---|---|
| Rocq | `≐` (no function or propositional extensionality without axioms) | `=` (MathComp `{set _}` has a canonical form) |
| Lean | `=` (`propext` and `funext` are built in) | `=` |
| Agda | `≐` (no extensionality in `--without-K` Agda) | `≡` on lists |
| Isabelle/HOL | `=` (HOL sets are extensional) | `=` (the same type as the general version) |

- Where only `≐` is available, an extra lemma is needed: `F♯` is closed under `≐`.
- In the Agda finite version, both sides of the main theorem filter the same list `F ♯`, so the
  theorem holds as an equality of lists, which is a stronger statement. The choice of
  representation changes how strong the statement is.
- In Isabelle/HOL, the finite version needs no separate type and no separate proof.
  `main_theorem_finite` is an instance of `main_theorem`. `Finite.thy` only adds code
  equations, so that `F♯` can be computed. In the other systems, the finite version needs its own
  type (`finset`, `Finset`, lists of `Subset n`).

## Computing examples

Whether small examples can be computed depends on library design:

- **Lean**: `decide` works directly on `Finset (Finset (Fin 3))`.
- **Agda**: `refl` works directly on lists of `Subset 3`.
- **Rocq/MathComp**: `vm_compute` gets stuck. `{set _}`, `#|_|` and `\subset` are locked with
  `HB.lock`, and the enumeration of `'I_n` goes through the opaque lemma `idP`. Locking keeps
  the type checker from unfolding terms too far, which helps proofs, at the price of
  computation. We dropped the Rocq examples.
- **Isabelle/HOL**: `code_simp` works for `Enum.finite_3`. Two things got in the way:
  - The default code equation for `UNIV` is `List.coset []`, and `Pow` has no code equation for
    it. The code equation for `F♯` therefore uses `Pow (set enum)`.
  - The numeral type `3` from `HOL-Library` is closer to `Fin 3`, but its `enum` goes through
    `card UNIV`, and neither `code_simp` nor `eval` could evaluate it.

  `code_simp` rewrites inside the logic, so the kernel checks the result. `eval` trusts the
  code generator instead. We checked that `Thm_Deps.all_oracles` is empty for the examples.

## Decidability

Deciding minimality is handled in a different style in each system:

- **MathComp**: boolean reflection. `minset` is a boolean predicate from the start.
- **Lean**: a `Prop` with a `Decidable` instance, obtained from the irreducibility
  characterization with `decidable_of_iff`.
- **Agda**: an explicit `Dec` value, built from `irreducible?`.
- **Isabelle/HOL**: no decidability at the logical level. The code equation for `F♯` uses
  the irreducibility test, and the code generator makes it executable.

## Libraries

- Mathlib's `Minimal` and MathComp's `minset` fit the problem exactly. With them, the separate
  `Irreducible` definition of the original proof disappeared, and irreducibility became a
  characterization lemma (`Set.minimal_iff_forall_sdiff_singleton`,
  `Finset.minimal_iff_forall_erase`, `minsetP`).
- agda-stdlib lacks even "if `x ∈ q` then `x ∉ p ─ q`" for `Subset n`, so it had to be proved
  by hand. This shows in the lengths of the finite versions: Rocq `Finite.v` has 109 lines,
  Lean `Finset.lean` 107 lines and Agda `Finite.agda` 201 lines.
- Isabelle/HOL has no counterpart of `Minimal`, so `Basic.thy` defines `minimal` itself.

## Documentation comments

- Lean: with the module system, `module` must be the first command, so a `/- … -/` comment
  placed before it is only a comment. Placed after the imports as `/-! # … -/`, it becomes a
  module docstring: with Lean 4.37.1, `Lean.getModuleDoc?` returned it as the first module doc
  of each file, while before the change it returned only the `/-! ### … -/` section headings.

## Universe levels

In Agda, `Set` is predicative, so a predicate on predicates lives one level higher.
Families of sets have type `Family A = Pred (Pred A 0ℓ) 1ℓ`. In Rocq and Lean, `Prop` is
impredicative, so the issue does not arise. In Isabelle/HOL, `'a set set` is an ordinary type,
and there are no universe levels.

## Automation

Sledgehammer in Isabelle2026, run on `Basic.thy` with a 60 s timeout:

- Given only the definitions, it found no proof of the main theorem. Plain `auto` failed as
  well, and `blast` did not finish within 10 minutes. The key step is to instantiate the
  minimality of `A` with the hitting set `B ⊆ A`, and the search did not find it.
- For the key lemma `exists_subset_iff_mem`, given the membership lemma
  `A ∈ F♯ ⟷ minimal (is_hitting_set F) A`, several provers found a one-line `metis` proof.
- Given only the definitions and helper lemmas, it still found no proof of the whole
  theorem in one step.

Once the key lemma is split off by hand, automation fills in the rest. Choosing that lemma is
the real work, in every system.
