# CLAUDE.md

Notes for working in this repository. See `README.md` for what is proved and how to build.

## Layout and what is built

- `rocq/`: the Rocq / MathComp development. This is what CI builds, from `rocq/rocq-minimal-hitting-sets.opam`.
- `lean/`: the Lean 4 / Mathlib development (a Lake project; run `lake` commands inside `lean/`).
- `rocq-pi8027/`: an old variant kept for reference only. It targets Coq 8.8 / MathComp 1.7,
  is not built by CI, and should not be modified or expected to compile.
- `IPSJ-AL15155015.pdf` (the paper), if present, is a local copy that is git-ignored on purpose.
  Never commit it.

## Building and checking

- Rocq: run `make` in `rocq/` (it generates `Makefile.rocq`). Run `make clean` afterwards to remove
  the build artifacts. If `rocq` is not on `PATH` on macOS, look for a Rocq Platform app bundle,
  `/Applications/Rocq-Platform-*.app/Contents/Resources/bin`, and prepend it to `PATH`.
- Lean: in `lean/`, run `lake exe cache get` before `lake build`. Without the cache, Mathlib is
  compiled from source, which takes hours.
- CI (`.github/workflows/ci.yml`) builds the Rocq version on two Rocq versions and builds the
  Lean library. Both must pass.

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
