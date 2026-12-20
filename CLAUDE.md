# CLAUDE.md

Notes for working in this repository. See `README.md` for what is proved and how to build.

## Layout and what is built

- `rocq/`: the Rocq / MathComp development. This is what CI builds, from `rocq/rocq-minimal-hitting-sets.opam`.
- `lean/`: the Lean 4 / Mathlib development (a Lake project; run `lake` commands inside `lean/`).
- `agda/`: the Agda / agda-stdlib development (run `make` inside `agda/`).
- `rocq-original/`: the original Rocq proof (with `shrink` and `Irreducible`), kept for reference
  only. It is not built by CI, and should not be modified.
- `rocq-pi8027/`: an old variant of the original proof, kept for reference only. It targets
  Coq 8.8 / MathComp 1.7, is not built by CI, and should not be modified or expected to compile.
- `IPSJ-AL15155015.pdf` (the paper), if present, is a local copy that is git-ignored on purpose.
  Never commit it.

## Building and checking

- Rocq: run `make` in `rocq/` (it generates `Makefile.rocq`). Run `make clean` afterwards to remove
  the build artifacts. If `rocq` is not on `PATH` on macOS, look for a Rocq Platform app bundle,
  `/Applications/Rocq-Platform-*.app/Contents/Resources/bin`, and prepend it to `PATH`.
- Lean: in `lean/`, run `lake exe cache get` before `lake build`. Without the cache, Mathlib is
  compiled from source, which takes hours.
- Agda: run `make` in `agda/`. It downloads agda-stdlib into `agda/_deps/` (git-ignored) and passes
  a project-local `--library-file`. Do not rely on `~/.agda/libraries`. The Agda version (2.8.0)
  and the stdlib version (2.4, in `agda/Makefile` and `minimal-hitting-sets.agda-lib`) must
  be changed together. The CI job pins the same Agda version.
- CI (`.github/workflows/ci.yml`) builds the Rocq version on two Rocq versions, builds the
  Lean library and type-checks the Agda library. All of them must pass.

## Structure shared by all formalizations

Each of `rocq/`, `lean/` and `agda/` has a general version (`Basic`) and a finite version
(`Finite` / `Finset`). Keep them parallel: same definitions (`is_hitting_set`, `minimal`,
`F♯`, `F ↘ G`), the same key lemma (`mem_of_subset` / `exists_subset_iff_mem`), and the same
proof outline as described in `README.md`. When changing one formalization, check whether the
others should change too.

## Rocq conventions

- Files are in `rocq/theories/` with the logical prefix `MinimalHittingSets`; list every new file in
  `rocq/_RocqProject`.
- `Basic.v` must stay axiom-free: sets are `T -> Prop` and equality is `≐`. Check with
  `Print Assumptions` that the main theorems are "Closed under the global context".
- `Finite.v` uses MathComp's `minset`; do not reintroduce a separate `Irreducible` definition
  or `shrink`.
- Write idiomatic SSReflect, but keep each step readable. Do not go back to one tactic per line
  as in `rocq-original/`.
- Do not try to check examples with `vm_compute`/`compute` on MathComp `finset` values: they are
  locked (`HB.lock`), and the enumeration of `'I_n` depends on the opaque `idP`, so evaluation gets
  stuck.

## Lean conventions

- Files use the Lean module system: `module`, then `public import ...`, then
  `@[expose] public section`. New files must follow the same pattern.
- Every file must be imported from `lean/MinimalHittingSets.lean`; `lake build` (and therefore
  CI) only checks what that root module imports.
- `Basic.lean` (`Set`) and `Finset.lean` (`Finset`) are kept parallel: same definition and lemma
  names, same proof structure. When changing one, change the other to match.
- Proof style: write idiomatic Lean, but keep the reasoning easy to follow. Prefer short,
  explicit steps (`have`, `exact`, `rintro`, named Mathlib lemmas) over heavy automation such as
  `aesop` or large `simp` calls that hide the argument.
- `Examples.lean` checks small concrete cases with `decide`; keep examples small enough for
  `decide` to stay fast.
- To update Mathlib, set `rev` in `lakefile.toml` to a Mathlib release tag. Copy that tag's
  `lean-toolchain` into `lean/lean-toolchain`, then run `lake update` and
  `lake exe cache get`. Mathlib renames lemmas often, so check for deprecation warnings
  and fix them.

## Agda conventions

- All modules are checked with `--safe --without-K` (set in `minimal-hitting-sets.agda-lib`).
  Do not add postulates or use options that `--safe` rejects.
- Every module must be imported from `agda/src/MinimalHittingSets.agda`; `make` only checks
  what that module imports.
- `Basic.agda` (sets as predicates) and `Finite.agda` (`Subset n`, lists) are kept parallel to
  each other and to the Lean files: use the same definition names and proof outline.
- `Basic.agda` must stay constructive: equality of sets and families is `_≐_`, not `_≡_`.
- Prefer explicit pattern matching, `let` and `where` over clever combinators, so that the
  reasoning stays easy to follow.
