module

public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Order.Minimal
public import Mathlib.Data.Fintype.Powerset

/-!
# Minimal hitting sets of families of finite sets

Version of `MinimalHittingSets.Basic` over finite sets, corresponding to the
Rocq formalization `rocq/theories/Finite.v` (which works with `{set U}` for a
`finType` `U`).

Here every notion is decidable, so `F♯` and `F ↘ G` are computable `Finset`s.
-/

@[expose] public section

namespace MinimalHittingSets.Finset

open _root_.Finset

variable {α : Type*} [DecidableEq α]

/-! ### Hitting sets -/

/-- `A` is a hitting set of `F` if `A` intersects every member of `F`. -/
def IsHittingSet (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∀ B ∈ F, (A ∩ B).Nonempty

instance (F : Finset (Finset α)) : DecidablePred (IsHittingSet F) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ ∈ F, _))

/-- A superset of a hitting set is again a hitting set. -/
theorem IsHittingSet.mono {F : Finset (Finset α)} {A B : Finset α}
    (hA : IsHittingSet F A) (hAB : A ⊆ B) : IsHittingSet F B :=
  fun X hX ↦ (hA X hX).mono (inter_subset_inter_right hAB)

/-- A hitting set of `G` is a hitting set of any subfamily `F ⊆ G`. -/
theorem IsHittingSet.anti {F G : Finset (Finset α)} {A : Finset α}
    (hA : IsHittingSet G A) (hFG : F ⊆ G) : IsHittingSet F A :=
  fun X hX ↦ hA X (hFG hX)

/-- Since being a hitting set is monotone, minimality is equivalent to
irreducibility: no single element can be removed.
(This corresponds to `Irreducible` in the original Rocq proof in `rocq-original/`.) -/
theorem minimal_isHittingSet_iff_irreducible {F : Finset (Finset α)} {A : Finset α} :
    Minimal (IsHittingSet F) A ↔ IsHittingSet F A ∧ ∀ x ∈ A, ¬ IsHittingSet F (A.erase x) :=
  minimal_iff_forall_erase fun _ _ ht hts ↦ ht.mono hts

/-- Minimality is decided through the irreducibility characterization. -/
instance (F : Finset (Finset α)) : DecidablePred (Minimal (IsHittingSet F)) :=
  fun _ ↦ decidable_of_iff _ minimal_isHittingSet_iff_irreducible.symm

/-! ### Minimal hitting sets -/

variable [Fintype α]

/-- The family `F♯` of all (inclusion-)minimal hitting sets of `F`. -/
def minimalHittingSets (F : Finset (Finset α)) : Finset (Finset α) :=
  {A | Minimal (IsHittingSet F) A}

@[inherit_doc] scoped postfix:max "♯" => minimalHittingSets

theorem mem_minimalHittingSets {F : Finset (Finset α)} {A : Finset α} :
    A ∈ F♯ ↔ Minimal (IsHittingSet F) A := by
  simp [minimalHittingSets]

/-! ### The main theorem -/

/-- `F ↘ G` is the family of members of `F` that contain no member of `G`. -/
def nosupset (F G : Finset (Finset α)) : Finset (Finset α) :=
  {A ∈ F | ∀ B ∈ G, ¬ B ⊆ A}

@[inherit_doc] scoped infixl:70 " ↘ " => nosupset

theorem mem_nosupset {F G : Finset (Finset α)} {A : Finset α} :
    A ∈ F ↘ G ↔ A ∈ F ∧ ∀ B ∈ G, ¬ B ⊆ A :=
  mem_filter

/-- For `B ∈ F♯`, some member of `(F ∪ G)♯` is contained in `B`
if and only if `B` itself belongs to `(F ∪ G)♯`. -/
theorem exists_subset_iff_mem {F G : Finset (Finset α)} {B : Finset α} (hB : B ∈ F♯) :
    (∃ A ∈ (F ∪ G)♯, A ⊆ B) ↔ B ∈ (F ∪ G)♯ := by
  constructor
  · rintro ⟨A, hA, hAB⟩
    -- `A` hits `F ∪ G`, hence in particular hits `F`.
    have hAF : IsHittingSet F A := (mem_minimalHittingSets.mp hA).prop.anti subset_union_left
    -- `B` is a minimal hitting set of `F` and `A ⊆ B`, hence `A = B`.
    have hAB' : A = B := (mem_minimalHittingSets.mp hB).eq_of_le hAF hAB
    exact hAB' ▸ hA
  · intro hB'
    exact ⟨B, hB', Subset.rfl⟩

/-- `f♯ ↘ (f ∪ g)♯ = f♯ \ (f ∪ g)♯` -/
theorem main_theorem (F G : Finset (Finset α)) :
    F♯ ↘ (F ∪ G)♯ = F♯ \ (F ∪ G)♯ := by
  ext B
  rw [mem_nosupset, mem_sdiff]
  constructor
  · rintro ⟨hB, h⟩
    exact ⟨hB, fun hB' ↦ h B hB' Subset.rfl⟩
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun A hA hAB ↦ h ?_⟩
    exact (exists_subset_iff_mem hB).mp ⟨A, hA, hAB⟩

end MinimalHittingSets.Finset
