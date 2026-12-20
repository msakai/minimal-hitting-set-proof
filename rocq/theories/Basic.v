(******************************************************************************

Rocq formalization of the proof of `f♯ ↘ (f ∪ g)♯ = f♯ ∖ (f ∪ g)♯`,
for families of arbitrary sets, represented as predicates.

References:

* T. Imai, "One-line hack of knuth's algorithm for minimal hitting set
  computation with ZDDs," vol. 2015-AL-155, no. 15, Nov. 2015, pp. 1-3.
  [Online]. Available: <https://id.nii.ac.jp/1001/00145799/>.

A set over `T` is a predicate `T -> Prop`, and a family of sets is a
predicate on such predicates.  No extensionality axiom is assumed, so
equality of sets and of families is stated as mutual inclusion `≐`.  The
proof is constructive: it uses neither excluded middle nor decidability.

See `Finite.v` for the version over finite sets with MathComp's `finset`.

*******************************************************************************)

From mathcomp Require Import ssreflect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Inclusion and equality of predicates, for sets and families alike. *)
Definition subset {A : Type} (X Y : A -> Prop) : Prop := forall a, X a -> Y a.
Definition equiv {A : Type} (X Y : A -> Prop) : Prop := subset X Y /\ subset Y X.

Definition union {A : Type} (X Y : A -> Prop) : A -> Prop := fun a => X a \/ Y a.
Definition diff {A : Type} (X Y : A -> Prop) : A -> Prop := fun a => X a /\ ~ Y a.

Notation "X ⊆ Y" := (subset X Y) (at level 70, no associativity).
Notation "X ≐ Y" := (equiv X Y) (at level 70, no associativity).
Notation "X ∪ Y" := (union X Y) (at level 50, left associativity).
Notation "X ∖ Y" := (diff X Y) (at level 50, left associativity).

Section HittingSets.

Variable T : Type.
Implicit Types (X Y B : T -> Prop) (F G P : (T -> Prop) -> Prop).

(******************************************************************************)
(* Hitting sets                                                               *)

(* `X` is a hitting set of `F` if `X` intersects every member of `F`. *)
Definition is_hitting_set F X : Prop :=
  forall B, F B -> exists x, X x /\ B x.

(* A superset of a hitting set is again a hitting set. *)
Lemma is_hitting_set_mono F X Y :
  X ⊆ Y -> is_hitting_set F X -> is_hitting_set F Y.
Proof. by move=> XY hX B /hX [x [Xx Bx]]; exists x; split=> //; apply: XY. Qed.

(* A hitting set of `G` is a hitting set of any subfamily `F ⊆ G`. *)
Lemma is_hitting_set_anti F G X :
  F ⊆ G -> is_hitting_set G X -> is_hitting_set F X.
Proof. by move=> FG hX B /FG /hX. Qed.

(******************************************************************************)
(* Minimal hitting sets                                                       *)

(* `X` is a minimal element of `P` with respect to inclusion.  As in Mathlib's
   `Minimal`, the conclusion is `X ⊆ Y` rather than `Y = X`, which avoids
   equality of predicates. *)
Definition minimal P X : Prop :=
  P X /\ forall Y, P Y -> Y ⊆ X -> X ⊆ Y.

(* The family `F♯` of all minimal hitting sets of `F`. *)
Definition minimal_hitting_sets F : (T -> Prop) -> Prop :=
  minimal (is_hitting_set F).

Notation "F ♯" := (minimal_hitting_sets F) (at level 2, left associativity, format "F ♯").

(* `F♯` is closed under equality of sets.  (With `finset` this is immediate by
   rewriting; here it has to be proved.) *)
Lemma minimal_hitting_sets_equiv F X Y : X ≐ Y -> F♯ X -> F♯ Y.
Proof.
move=> [XY YX] [hX minX]; split; first exact: is_hitting_set_mono hX.
move=> Z hZ ZY.
have XZ : X ⊆ Z by apply: minX hZ _ => z /ZY /YX.
by move=> y /YX /XZ.
Qed.

(* One direction of the irreducibility characterization: no element of a
   minimal hitting set can be removed.  The converse needs decidable
   membership; see `Finite.v`. *)
Lemma minimal_hitting_set_irreducible F X x :
  F♯ X -> X x -> ~ is_hitting_set F (fun y => X y /\ y <> x).
Proof.
move=> [_ minX] Xx hXx.
by case: (minX _ hXx (fun y => @proj1 _ _) x Xx) => _; apply.
Qed.

(******************************************************************************)
(* The main theorem                                                           *)

(* `F ↘ G` is the family of members of `F` that contain no member of `G`. *)
Definition nosupset F G : (T -> Prop) -> Prop :=
  fun X => F X /\ forall B, G B -> ~ B ⊆ X.

Notation "F ↘ G" := (nosupset F G) (at level 50, left associativity).

(* If `X ∈ F♯` contains some `Y ∈ (F ∪ G)♯`, then `X ∈ (F ∪ G)♯`.
   (The converse holds trivially by taking `Y = X`.) *)
Lemma mem_of_subset F G X Y : F♯ X -> (F ∪ G)♯ Y -> Y ⊆ X -> (F ∪ G)♯ X.
Proof.
move=> [_ minX] YFG YX.
(* `Y` hits `F ∪ G`, hence in particular hits `F`. *)
have hYF : is_hitting_set F Y.
  by apply: is_hitting_set_anti (proj1 YFG) => B FB; left.
(* `X` is a minimal hitting set of `F` and `Y ⊆ X`, hence `X ⊆ Y`. *)
have XY : X ⊆ Y := minX Y hYF YX.
exact: minimal_hitting_sets_equiv (conj YX XY) YFG.
Qed.

(* f♯ ↘ (f ∪ g)♯ = f♯ ∖ (f ∪ g)♯ *)
Theorem main_theorem F G : F♯ ↘ (F ∪ G)♯ ≐ F♯ ∖ (F ∪ G)♯.
Proof.
split=> X [XF H]; split=> //.
- by move=> XFG; apply: (H X XFG).
- by move=> Y YFG YX; apply: H; apply: mem_of_subset XF YFG YX.
Qed.

End HittingSets.

Notation "F ♯" := (minimal_hitting_sets F) (at level 2, left associativity, format "F ♯").
Notation "F ↘ G" := (nosupset F G) (at level 50, left associativity).
