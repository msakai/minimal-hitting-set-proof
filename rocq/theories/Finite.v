(******************************************************************************

Version of `Basic.v` over finite sets, using MathComp's `finset`.

Sets are `{set U}` for a `finType` `U`, and families are `{set {set U}}`.
Minimality is MathComp's boolean `minset`, so `F♯` and `F ↘ G` are
computable sets and the main theorem holds as an equality `=` of sets.

This corresponds to `lean/MinimalHittingSets/Finset.lean` and
`agda/src/MinimalHittingSets/Finite.agda`.

*******************************************************************************)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype fintype finset.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section HittingSets.

Variable U : finType.
Implicit Types (X Y B : {set U}) (F G : {set {set U}}).

(******************************************************************************)
(* Hitting sets                                                               *)

(* `X` is a hitting set of `F` if `X` intersects every member of `F`. *)
Definition is_hitting_set F X : bool :=
  [forall B in F, X :&: B != set0].

(* A superset of a hitting set is again a hitting set. *)
Lemma is_hitting_set_mono F X Y :
  X \subset Y -> is_hitting_set F X -> is_hitting_set F Y.
Proof.
move=> XY /forall_inP hX; apply/forall_inP => B /hX.
by apply: subset_neq0; rewrite setSI.
Qed.

(* A hitting set of `G` is a hitting set of any subfamily `F ⊆ G`. *)
Lemma is_hitting_set_anti F G X :
  F \subset G -> is_hitting_set G X -> is_hitting_set F X.
Proof.
by move=> FG /forall_inP hX; apply/forall_inP => B /(subsetP FG) /hX.
Qed.

(******************************************************************************)
(* Minimal hitting sets                                                       *)

(* The family `F♯` of all minimal hitting sets of `F`. *)
Definition minimal_hitting_sets F : {set {set U}} :=
  [set X | minset (is_hitting_set F) X].

Notation "F ♯" := (minimal_hitting_sets F) (at level 2, left associativity, format "F ♯").

Lemma mem_minimal_hitting_sets F X : (X \in F♯) = minset (is_hitting_set F) X.
Proof. by rewrite inE. Qed.

(* Since being a hitting set is monotone, minimality is equivalent to
   irreducibility: no single element can be removed.
   (This is the `Irreducible` of the original Rocq proof.) *)
Lemma minimal_hitting_sets_irreducible F X :
  (X \in F♯) = is_hitting_set F X && [forall x in X, ~~ is_hitting_set F (X :\ x)].
Proof.
rewrite inE; apply/minsetP/andP => [[hX minX] | [hX /forall_inP irrX]]; split=> //.
- apply/forall_inP => x xX; apply/negP => hXx.
  have /setP /(_ x) := minX _ hXx (subD1set X x).
  by rewrite !inE eqxx xX.
- move=> Y hY YX; apply/eqP; rewrite eqEsubset YX /=.
  apply/subsetP => x xX; apply/negPn/negP => xnY.
  have YXx : Y \subset X :\ x by rewrite subsetD1 YX xnY.
  by move: (irrX x xX); rewrite (is_hitting_set_mono YXx hY).
Qed.

(******************************************************************************)
(* The main theorem                                                           *)

(* `F ↘ G` is the family of members of `F` that contain no member of `G`. *)
Definition nosupset F G : {set {set U}} :=
  [set X in F | [forall B in G, ~~ (B \subset X)]].

Notation "F ↘ G" := (nosupset F G) (at level 50, left associativity).

(* If `X ∈ F♯` contains some `Y ∈ (F ∪ G)♯`, then `X ∈ (F ∪ G)♯`.
   (The converse holds trivially by taking `Y = X`.) *)
Lemma mem_of_subset F G X Y :
  X \in F♯ -> Y \in (F :|: G)♯ -> Y \subset X -> X \in (F :|: G)♯.
Proof.
rewrite !inE => /minsetP [_ minX] YFG YX.
(* `Y` hits `F ∪ G`, hence in particular hits `F`. *)
have hYF : is_hitting_set F Y := is_hitting_set_anti (subsetUl F G) (minsetp YFG).
(* `X` is a minimal hitting set of `F` and `Y ⊆ X`, hence `Y = X`. *)
by rewrite -(minX Y hYF YX).
Qed.

(* f♯ ↘ (f ∪ g)♯ = f♯ ∖ (f ∪ g)♯ *)
Theorem main_theorem F G : F♯ ↘ (F :|: G)♯ = F♯ :\: (F :|: G)♯.
Proof.
apply/setP => X; rewrite /nosupset in_set in_setD.
case XF: (X \in F♯); rewrite ?andbT ?andbF //=.
apply/forall_inP/idP => [noSub | XnFG Y YFG].
- by apply/negP => /noSub; rewrite subxx.
- by apply: contraNN XnFG => YX; apply: mem_of_subset XF YFG YX.
Qed.

End HittingSets.

Notation "F ♯" := (minimal_hitting_sets F) (at level 2, left associativity, format "F ♯").
Notation "F ↘ G" := (nosupset F G) (at level 50, left associativity).
