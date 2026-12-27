module

public import MinimalHittingSets.Finset

/-!
# Examples for the `Finset` version

Small concrete cases, checked with `decide` when the library is built.
-/

namespace MinimalHittingSets.Finset.Examples

/-- `F = {{0, 1}, {1, 2}}` over `Fin 3`. -/
abbrev F : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}

/-- `G = {{0}}` over `Fin 3`. -/
abbrev G : Finset (Finset (Fin 3)) := {{0}}

/-- The minimal hitting sets of `F` are `{1}` and `{0, 2}`. -/
example : F♯ = {{1}, {0, 2}} := by decide

/-- The minimal hitting sets of `F ∪ G` are `{0, 1}` and `{0, 2}`. -/
example : (F ∪ G)♯ = {{0, 1}, {0, 2}} := by decide

/-- Both sides of the main theorem evaluate to `{{1}}`. -/
example : F♯ ↘ (F ∪ G)♯ = {{1}} := by decide

example : F♯ \ (F ∪ G)♯ = {{1}} := by decide

end MinimalHittingSets.Finset.Examples
