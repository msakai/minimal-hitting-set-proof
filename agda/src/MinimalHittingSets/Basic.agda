------------------------------------------------------------------------
-- Agda formalization of the proof of `f♯ ↘ (f ∪ g)♯ = f♯ \ (f ∪ g)♯`,
-- for families of arbitrary sets, represented as predicates.
--
-- References:
--
-- * T. Imai, "One-line hack of knuth's algorithm for minimal hitting set
--   computation with ZDDs," vol. 2015-AL-155, no. 15, Nov. 2015, pp. 1-3.
--   [Online]. Available: <https://id.nii.ac.jp/1001/00145799/>.
--
-- A set over `A` is a predicate `Pred A 0ℓ`, and a family of sets is a
-- predicate on such predicates.  Agda has no function or propositional
-- extensionality here, so equality of sets and of families is stated as
-- mutual inclusion `_≐_`.  The proof is constructive: it uses neither
-- excluded middle nor decidability.
--
-- See `MinimalHittingSets.Finite` for a computable version over finite
-- sets, corresponding to `rocq/minimal_hitting_sets.v` and to
-- `lean/MinimalHittingSets/Finset.lean`.
------------------------------------------------------------------------

module MinimalHittingSets.Basic where

open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁)
open import Level using (0ℓ) renaming (suc to lsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (¬_)
open import Relation.Unary using (Pred; _∈_; _⊆_; _∪_; _∩_; ∁; Satisfiable; _≐_)

-- Families of sets over `A`.  Since a family quantifies over sets
-- (which live in `Set₁`), its membership predicate lives in `Set₁`.
Family : Set → Set₂
Family A = Pred (Pred A 0ℓ) (lsuc 0ℓ)

module _ {A : Set} where

  private
    variable
      F G : Family A
      X Y Z : Pred A 0ℓ

  ----------------------------------------------------------------------
  -- Hitting sets

  -- `X` is a hitting set of `F` if `X` intersects every member of `F`.
  IsHittingSet : Family A → Family A
  IsHittingSet F X = ∀ {B} → B ∈ F → Satisfiable (X ∩ B)

  -- A superset of a hitting set is again a hitting set.
  IsHittingSet-mono : X ⊆ Y → X ∈ IsHittingSet F → Y ∈ IsHittingSet F
  IsHittingSet-mono X⊆Y hX B∈F with hX B∈F
  ... | x , x∈X , x∈B = x , X⊆Y x∈X , x∈B

  -- A hitting set of `G` is a hitting set of any subfamily `F ⊆ G`.
  IsHittingSet-anti : F ⊆ G → X ∈ IsHittingSet G → X ∈ IsHittingSet F
  IsHittingSet-anti F⊆G hX B∈F = hX (F⊆G B∈F)

  ----------------------------------------------------------------------
  -- Minimal hitting sets

  -- `X` is a minimal element of `P` with respect to inclusion.
  -- This is the same formulation as Mathlib's `Minimal`
  -- (`Y ⊆ X → X ⊆ Y` rather than `Y ⊆ X → Y ≡ X`), which avoids
  -- equality of predicates.
  Minimal : Family A → Family A
  Minimal P X = X ∈ P × (∀ {Y} → Y ∈ P → Y ⊆ X → X ⊆ Y)

  -- The family `F ♯` of all minimal hitting sets of `F`.
  infix 10 _♯
  _♯ : Family A → Family A
  F ♯ = Minimal (IsHittingSet F)

  -- `F ♯` is closed under equality of sets.  (In Rocq and Lean this is
  -- immediate by rewriting; here it has to be proved.)
  ♯-resp-≐ : X ≐ Y → X ∈ F ♯ → Y ∈ F ♯
  ♯-resp-≐ (X⊆Y , Y⊆X) (hX , minX) =
    IsHittingSet-mono X⊆Y hX ,
    λ hZ Z⊆Y → let X⊆Z = minX hZ (λ z∈Z → Y⊆X (Z⊆Y z∈Z))
               in λ y∈Y → X⊆Z (Y⊆X y∈Y)

  -- One direction of the irreducibility characterization: no element of
  -- a minimal hitting set can be removed.  The converse needs decidable
  -- membership; see `MinimalHittingSets.Finite`.
  minimal⇒irreducible :
    X ∈ F ♯ → ∀ {x} → x ∈ X → ¬ ((λ y → y ∈ X × y ≢ x) ∈ IsHittingSet F)
  minimal⇒irreducible (hX , minX) x∈X hX-x
    with minX hX-x (λ { (y∈X , _) → y∈X }) x∈X
  ... | _ , x≢x = x≢x refl

  ----------------------------------------------------------------------
  -- The main theorem

  -- `F ↘ G` is the family of members of `F` that contain no member of `G`.
  infixl 6 _↘_
  _↘_ : Family A → Family A → Family A
  (F ↘ G) X = X ∈ F × (∀ {B} → B ∈ G → ¬ (B ⊆ X))

  -- If `X ∈ F ♯` contains some `A ∈ (F ∪ G) ♯`, then `X ∈ (F ∪ G) ♯`.
  -- (The converse holds trivially by taking `A = X`.)
  mem-of-subset : X ∈ F ♯ → Y ∈ (F ∪ G) ♯ → Y ⊆ X → X ∈ (F ∪ G) ♯
  mem-of-subset (_ , minX) Y∈FG♯@(hY , _) Y⊆X =
    let -- `Y` hits `F ∪ G`, hence in particular hits `F`.
        hYF = IsHittingSet-anti inj₁ hY
        -- `X` is a minimal hitting set of `F` and `Y ⊆ X`, hence `X ⊆ Y`.
        X⊆Y = minX hYF Y⊆X
    in ♯-resp-≐ (Y⊆X , X⊆Y) Y∈FG♯

  -- f♯ ↘ (f ∪ g)♯ = f♯ \ (f ∪ g)♯
  main-theorem : (F ♯ ↘ (F ∪ G) ♯) ≐ (F ♯ ∩ ∁ ((F ∪ G) ♯))
  main-theorem {F} {G} = ⊆-dir , ⊇-dir
    where
    ⊆-dir : (F ♯ ↘ (F ∪ G) ♯) ⊆ (F ♯ ∩ ∁ ((F ∪ G) ♯))
    ⊆-dir (X∈F♯ , noSub) = X∈F♯ , λ X∈FG♯ → noSub X∈FG♯ (λ x∈X → x∈X)

    ⊇-dir : (F ♯ ∩ ∁ ((F ∪ G) ♯)) ⊆ (F ♯ ↘ (F ∪ G) ♯)
    ⊇-dir (X∈F♯ , X∉FG♯) =
      X∈F♯ , λ Y∈FG♯ Y⊆X → X∉FG♯ (mem-of-subset X∈F♯ Y∈FG♯ Y⊆X)
