------------------------------------------------------------------------
-- Small computational examples for `MinimalHittingSets.Finite`.
-- They are checked by `refl` when the library is type-checked.
------------------------------------------------------------------------

module MinimalHittingSets.Examples where

open import Data.Fin using (Fin; #_)
open import Data.Fin.Subset using (Subset; ⊥; ⁅_⁆; _∪_)
open import Data.List using (List; []; _∷_; foldr; _++_)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import MinimalHittingSets.Finite

-- The subset of `Fin n` consisting of the listed elements.
set : ∀ {n} → List (Fin n) → Subset n
set = foldr (λ x s → ⁅ x ⁆ ∪ s) ⊥

-- `F = {{0, 1}, {1, 2}}` over `Fin 3`.
F : Family 3
F = set (# 0 ∷ # 1 ∷ []) ∷ set (# 1 ∷ # 2 ∷ []) ∷ []

-- `G = {{0}}` over `Fin 3`.
G : Family 3
G = set (# 0 ∷ []) ∷ []

-- The minimal hitting sets of `F` are `{0, 2}` and `{1}`.
_ : F ♯ ≡ set (# 0 ∷ # 2 ∷ []) ∷ set (# 1 ∷ []) ∷ []
_ = refl

-- The minimal hitting sets of `F ∪ G` are `{0, 1}` and `{0, 2}`.
_ : (F ++ G) ♯ ≡ set (# 0 ∷ # 1 ∷ []) ∷ set (# 0 ∷ # 2 ∷ []) ∷ []
_ = refl

-- Both sides of the main theorem evaluate to `{{1}}`.
_ : F ♯ ↘ (F ++ G) ♯ ≡ set (# 1 ∷ []) ∷ []
_ = refl

_ : F ♯ ∖ (F ++ G) ♯ ≡ set (# 1 ∷ []) ∷ []
_ = refl
