------------------------------------------------------------------------
-- Version of `MinimalHittingSets.Basic` over finite sets, corresponding to
-- `rocq/theories/Finite.v` and `lean/MinimalHittingSets/Finset.lean`.
--
-- A set is a `Subset n` (a bit vector over `Fin n`), and a family of sets
-- is a list of them.  Every notion is decidable, so `F ♯`, `F ↘ G` and
-- `F ∖ G` are computed by filtering lists, and the main theorem holds as
-- an equality `_≡_` of lists.
------------------------------------------------------------------------

module MinimalHittingSets.Finite where

open import Data.Bool using () renaming (_≟_ to _≟ᵇ_)
open import Data.Fin using (Fin)
open import Data.Fin.Properties using (all?)
open import Data.Fin.Subset
  using (Subset; inside; outside; _∈_; _∉_; _⊆_; _∩_; _─_; _-_; ⁅_⁆; Nonempty)
open import Data.Fin.Subset.Properties
  using ( _∈?_; nonempty?; _⊆?_; ⊆-antisym; x∈p∩q⁺; x∈p∩q⁻
        ; x∈p∧x∉q⇒x∈p─q; p─q⊆p; x∈⁅x⁆; x∈⁅y⁆⇒x≡y )
open import Data.List using (List; []; _∷_; [_]; _++_; map; filter)
import Data.List.Membership.DecPropositional as DecMembership
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Membership.Propositional.Properties
  using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-filter⁺; ∈-filter⁻)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Vec using ([]; _∷_)
open import Data.Vec.Base using (here; there)
open import Data.Vec.Properties using (≡-dec)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (¬?; _×?_; _→?_; map′)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Unary using (Decidable)

-- Families of subsets of `Fin n`.
Family : ℕ → Set
Family n = List (Subset n)

------------------------------------------------------------------------
-- Auxiliary lemmas

-- The list of all subsets of `Fin n`.
allSubsets : ∀ n → List (Subset n)
allSubsets zero    = [ [] ]
allSubsets (suc n) = map (inside ∷_) (allSubsets n) ++ map (outside ∷_) (allSubsets n)

∈-allSubsets : ∀ {n} (X : Subset n) → X ∈ˡ allSubsets n
∈-allSubsets []            = here refl
∈-allSubsets (inside ∷ X)  = ∈-++⁺ˡ (∈-map⁺ (inside ∷_) (∈-allSubsets X))
∈-allSubsets (outside ∷ X) = ∈-++⁺ʳ _ (∈-map⁺ (outside ∷_) (∈-allSubsets X))

-- Element removal.
x∈q⇒x∉p─q : ∀ {n} {x : Fin n} (p q : Subset n) → x ∈ q → x ∉ p ─ q
x∈q⇒x∉p─q (s ∷ p) (inside ∷ q) here ()
x∈q⇒x∉p─q (s ∷ p) (t ∷ q) (there x∈q) (there x∈p─q) = x∈q⇒x∉p─q p q x∈q x∈p─q

x∉p-x : ∀ {n} (p : Subset n) (x : Fin n) → x ∉ p - x
x∉p-x p x = x∈q⇒x∉p─q p ⁅ x ⁆ (x∈⁅x⁆ x)

p-x⊆p : ∀ {n} (p : Subset n) (x : Fin n) → p - x ⊆ p
p-x⊆p p x = p─q⊆p p ⁅ x ⁆

-- If `Y ⊆ X` and `x ∉ Y`, then `Y ⊆ X - x`.
⊆-∉⇒⊆- : ∀ {n} {X Y : Subset n} {x : Fin n} → Y ⊆ X → x ∉ Y → Y ⊆ X - x
⊆-∉⇒⊆- {Y = Y} {x = x} Y⊆X x∉Y {y} y∈Y =
  x∈p∧x∉q⇒x∈p─q (Y⊆X y∈Y) (λ y∈⁅x⁆ → x∉Y (subst (_∈ Y) (x∈⁅y⁆⇒x≡y x y∈⁅x⁆) y∈Y))

-- Filtering a list with two predicates that agree on its elements.
filter-cong : ∀ {A : Set} {P Q : A → Set} (P? : Decidable P) (Q? : Decidable Q) {xs : List A} →
              (∀ {x} → x ∈ˡ xs → P x → Q x) → (∀ {x} → x ∈ˡ xs → Q x → P x) →
              filter P? xs ≡ filter Q? xs
filter-cong P? Q? {[]}     P⇒Q Q⇒P = refl
filter-cong P? Q? {x ∷ xs} P⇒Q Q⇒P with P? x | Q? x
... | yes _  | yes _  = cong (x ∷_) (filter-cong P? Q? (λ x∈ → P⇒Q (there x∈)) (λ x∈ → Q⇒P (there x∈)))
... | no _   | no _   = filter-cong P? Q? (λ x∈ → P⇒Q (there x∈)) (λ x∈ → Q⇒P (there x∈))
... | yes px | no ¬qx = contradiction (P⇒Q (here refl) px) ¬qx
... | no ¬px | yes qx = contradiction (Q⇒P (here refl) qx) ¬px

module _ {n : ℕ} where

  _≟ˢ_ : DecidableEquality (Subset n)
  _≟ˢ_ = ≡-dec _≟ᵇ_

  open DecMembership _≟ˢ_ using () renaming (_∈?_ to _∈ˡ?_)

  ----------------------------------------------------------------------
  -- Hitting sets

  -- `X` is a hitting set of `F` if `X` intersects every member of `F`.
  IsHittingSet : Family n → Subset n → Set
  IsHittingSet F X = ∀ {B} → B ∈ˡ F → Nonempty (X ∩ B)

  isHittingSet? : ∀ F → Decidable (IsHittingSet F)
  isHittingSet? F X =
    map′ (λ h B∈F → All.lookup h B∈F) All.tabulate (All.all? (λ B → nonempty? (X ∩ B)) F)

  -- A superset of a hitting set is again a hitting set.
  IsHittingSet-mono : ∀ {F X Y} → X ⊆ Y → IsHittingSet F X → IsHittingSet F Y
  IsHittingSet-mono {X = X} X⊆Y hX {B} B∈F with hX B∈F
  ... | x , x∈X∩B with x∈p∩q⁻ X B x∈X∩B
  ...   | x∈X , x∈B = x , x∈p∩q⁺ (X⊆Y x∈X , x∈B)

  -- A hitting set of `F ++ G` is a hitting set of `F`.
  IsHittingSet-++ˡ : ∀ {F G X} → IsHittingSet (F ++ G) X → IsHittingSet F X
  IsHittingSet-++ˡ hX B∈F = hX (∈-++⁺ˡ B∈F)

  ----------------------------------------------------------------------
  -- Minimality and irreducibility

  -- `X` is a minimal element of `P` with respect to inclusion.
  Minimal : (Subset n → Set) → Subset n → Set
  Minimal P X = P X × (∀ {Y} → P Y → Y ⊆ X → X ⊆ Y)

  -- No single element of `X` can be removed.
  -- (This corresponds to `Irreducible` in the original Rocq proof in
  -- `rocq-original/`.)
  Irreducible : (Subset n → Set) → Subset n → Set
  Irreducible P X = P X × (∀ x → x ∈ X → ¬ P (X - x))

  irreducible? : ∀ {P} → Decidable P → Decidable (Irreducible P)
  irreducible? P? X = P? X ×? all? (λ x → (x ∈? X) →? ¬? (P? (X - x)))

  -- For a monotone `P`, minimality and irreducibility are equivalent.
  module _ {P : Subset n → Set} (P-mono : ∀ {X Y} → X ⊆ Y → P X → P Y) where

    minimal⇒irreducible : ∀ {X} → Minimal P X → Irreducible P X
    minimal⇒irreducible {X} (pX , minX) =
      pX , λ x x∈X pX-x → x∉p-x X x (minX pX-x (p-x⊆p X x) x∈X)

    irreducible⇒minimal : ∀ {X} → Irreducible P X → Minimal P X
    irreducible⇒minimal {X} (pX , irrX) = pX , X⊆Y
      where
      X⊆Y : ∀ {Y} → P Y → Y ⊆ X → X ⊆ Y
      X⊆Y {Y} pY Y⊆X {x} x∈X with x ∈? Y
      ... | yes x∈Y = x∈Y
      ... | no  x∉Y = contradiction (P-mono (⊆-∉⇒⊆- Y⊆X x∉Y) pY) (irrX x x∈X)

  -- Minimality is decided through irreducibility.
  minimal? : ∀ F → Decidable (Minimal (IsHittingSet F))
  minimal? F X =
    map′ (irreducible⇒minimal IsHittingSet-mono) (minimal⇒irreducible IsHittingSet-mono)
         (irreducible? (isHittingSet? F) X)

  ----------------------------------------------------------------------
  -- Minimal hitting sets

  -- The family `F ♯` of all minimal hitting sets of `F`.
  infix 10 _♯
  _♯ : Family n → Family n
  F ♯ = filter (minimal? F) (allSubsets n)

  ∈-♯⁺ : ∀ F {X} → Minimal (IsHittingSet F) X → X ∈ˡ F ♯
  ∈-♯⁺ F {X} m = ∈-filter⁺ (minimal? F) (∈-allSubsets X) m

  ∈-♯⁻ : ∀ F {X} → X ∈ˡ F ♯ → Minimal (IsHittingSet F) X
  ∈-♯⁻ F X∈F♯ = proj₂ (∈-filter⁻ (minimal? F) {xs = allSubsets n} X∈F♯)

  ----------------------------------------------------------------------
  -- The main theorem

  -- `X` contains no member of `G`.
  NoSubsetOf : Family n → Subset n → Set
  NoSubsetOf G X = ∀ {B} → B ∈ˡ G → ¬ (B ⊆ X)

  noSubsetOf? : ∀ G → Decidable (NoSubsetOf G)
  noSubsetOf? G X =
    map′ (λ h B∈G → All.lookup h B∈G) All.tabulate (All.all? (λ B → ¬? (B ⊆? X)) G)

  -- `F ↘ G` is the family of members of `F` that contain no member of `G`.
  infixl 6 _↘_
  _↘_ : Family n → Family n → Family n
  F ↘ G = filter (noSubsetOf? G) F

  -- `F ∖ G` is the family of members of `F` that are not members of `G`.
  infixl 6 _∖_
  _∖_ : Family n → Family n → Family n
  F ∖ G = filter (λ X → ¬? (X ∈ˡ? G)) F

  -- If `X ∈ F ♯` contains some `Y ∈ (F ++ G) ♯`, then `X ∈ (F ++ G) ♯`.
  mem-of-subset : ∀ F G {X Y} →
                  X ∈ˡ F ♯ → Y ∈ˡ (F ++ G) ♯ → Y ⊆ X → X ∈ˡ (F ++ G) ♯
  mem-of-subset F G X∈F♯ Y∈FG♯ Y⊆X =
    let (_ , minX) = ∈-♯⁻ F X∈F♯
        (hY , _)   = ∈-♯⁻ (F ++ G) Y∈FG♯
        -- `Y` hits `F ++ G`, hence in particular hits `F`.
        hYF        = IsHittingSet-++ˡ hY
        -- `X` is a minimal hitting set of `F` and `Y ⊆ X`, hence `X ⊆ Y`.
        X⊆Y        = minX hYF Y⊆X
    in subst (_∈ˡ (F ++ G) ♯) (⊆-antisym Y⊆X X⊆Y) Y∈FG♯

  -- f♯ ↘ (f ∪ g)♯ = f♯ \ (f ∪ g)♯
  main-theorem : ∀ F G → F ♯ ↘ (F ++ G) ♯ ≡ F ♯ ∖ (F ++ G) ♯
  main-theorem F G =
    filter-cong (noSubsetOf? ((F ++ G) ♯)) (λ X → ¬? (X ∈ˡ? (F ++ G) ♯))
      (λ _ noSub X∈FG♯ → noSub X∈FG♯ (λ x∈X → x∈X))
      (λ X∈F♯ X∉FG♯ Y∈FG♯ Y⊆X → X∉FG♯ (mem-of-subset F G X∈F♯ Y∈FG♯ Y⊆X))
