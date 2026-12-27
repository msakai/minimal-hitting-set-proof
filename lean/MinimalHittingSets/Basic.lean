module

public import Mathlib.Order.Minimal

/-!
# Minimal hitting sets of families of arbitrary sets

Lean 4 / Mathlib formalization of the proof of `f♯ ↘ (f ∪ g)♯ = f♯ \ (f ∪ g)♯`,
stated for families of arbitrary (possibly infinite) sets.

References:

* T. Imai, "One-line hack of knuth's algorithm for minimal hitting set
  computation with ZDDs," vol. 2015-AL-155, no. 15, Nov. 2015, pp. 1-3.
  [Online]. Available: <https://id.nii.ac.jp/1001/00145799/>.

See `MinimalHittingSets/Finset.lean` for the version over finite sets,
which corresponds to `rocq/theories/Finite.v`.
-/

@[expose] public section

namespace MinimalHittingSets

open Set

variable {α : Type*}

/-! ### Hitting sets -/

/-- `A` is a hitting set of `F` if `A` intersects every member of `F`. -/
def IsHittingSet (F : Set (Set α)) (A : Set α) : Prop :=
  ∀ B ∈ F, (A ∩ B).Nonempty

/-- A superset of a hitting set is again a hitting set. -/
theorem IsHittingSet.mono {F : Set (Set α)} {A B : Set α}
    (hA : IsHittingSet F A) (hAB : A ⊆ B) : IsHittingSet F B :=
  fun X hX ↦ (hA X hX).mono (inter_subset_inter_left X hAB)

/-- A hitting set of `G` is a hitting set of any subfamily `F ⊆ G`. -/
theorem IsHittingSet.anti {F G : Set (Set α)} {A : Set α}
    (hA : IsHittingSet G A) (hFG : F ⊆ G) : IsHittingSet F A :=
  fun X hX ↦ hA X (hFG hX)

/-! ### Minimal hitting sets -/

/-- The family `F♯` of all (inclusion-)minimal hitting sets of `F`. -/
def minimalHittingSets (F : Set (Set α)) : Set (Set α) :=
  {A | Minimal (IsHittingSet F) A}

@[inherit_doc] scoped postfix:max "♯" => minimalHittingSets

theorem mem_minimalHittingSets {F : Set (Set α)} {A : Set α} :
    A ∈ F♯ ↔ Minimal (IsHittingSet F) A :=
  Iff.rfl

/-- Since being a hitting set is monotone, minimality is equivalent to
irreducibility: no single element can be removed.
(This corresponds to `Irreducible` in the original Rocq proof in `rocq-original/`.) -/
theorem mem_minimalHittingSets_iff_irreducible {F : Set (Set α)} {A : Set α} :
    A ∈ F♯ ↔ IsHittingSet F A ∧ ∀ x ∈ A, ¬ IsHittingSet F (A \ {x}) :=
  Set.minimal_iff_forall_sdiff_singleton fun _ _ ht hts ↦ ht.mono hts

/-! ### The main theorem -/

/-- `F ↘ G` is the family of members of `F` that contain no member of `G`. -/
def nosupset (F G : Set (Set α)) : Set (Set α) :=
  {A ∈ F | ∀ B ∈ G, ¬ B ⊆ A}

@[inherit_doc] scoped infixl:70 " ↘ " => nosupset

/-- For `B ∈ F♯`, some member of `(F ∪ G)♯` is contained in `B`
if and only if `B` itself belongs to `(F ∪ G)♯`. -/
theorem exists_subset_iff_mem {F G : Set (Set α)} {B : Set α} (hB : B ∈ F♯) :
    (∃ A ∈ (F ∪ G)♯, A ⊆ B) ↔ B ∈ (F ∪ G)♯ := by
  constructor
  · rintro ⟨A, hA, hAB⟩
    -- `A` hits `F ∪ G`, hence in particular hits `F`.
    have hAF : IsHittingSet F A := hA.prop.anti subset_union_left
    -- `B` is a minimal hitting set of `F` and `A ⊆ B`, hence `A = B`.
    have hAB' : A = B := (mem_minimalHittingSets.mp hB).eq_of_subset hAF hAB
    exact hAB' ▸ hA
  · intro hB'
    exact ⟨B, hB', subset_rfl⟩

/-- `f♯ ↘ (f ∪ g)♯ = f♯ \ (f ∪ g)♯` -/
theorem main_theorem (F G : Set (Set α)) :
    F♯ ↘ (F ∪ G)♯ = F♯ \ (F ∪ G)♯ := by
  ext B
  change (B ∈ F♯ ∧ ∀ A ∈ (F ∪ G)♯, ¬ A ⊆ B) ↔ (B ∈ F♯ ∧ B ∉ (F ∪ G)♯)
  constructor
  · rintro ⟨hB, h⟩
    exact ⟨hB, fun hB' ↦ h B hB' subset_rfl⟩
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun A hA hAB ↦ h ?_⟩
    exact (exists_subset_iff_mem hB).mp ⟨A, hA, hAB⟩

end MinimalHittingSets
