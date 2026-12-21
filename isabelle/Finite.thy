(*
  The finite version: families of subsets of a finite type 'a :: enum,
  corresponding to rocq/theories/Finite.v (finType) and lean/MinimalHittingSets/Finset.lean.

  HOL sets are already extensional and classical, so the definitions and the main
  theorem of Basic.thy apply unchanged.  What the finite version adds is
  executability: code equations that let the code generator compute F♯ and F ↘ G.
*)
theory Finite
  imports Basic
begin

text \<open>
  \<open>F\<sharp>\<close> is computed by filtering all subsets of the universe \<open>set enum\<close> with the
  irreducibility test, which only removes one element at a time.  (The universe is
  written as \<open>set enum\<close> rather than \<open>UNIV\<close>, because the default code equation for
  \<open>UNIV\<close> is the complement of the empty list, which \<open>Pow\<close> cannot handle.)
\<close>
lemma minimal_hitting_sets_code [code]:
  "F\<sharp> = Set.filter (\<lambda>A. is_hitting_set F A \<and> (\<forall>x \<in> A. \<not> is_hitting_set F (A - {x})))
           (Pow (set (Enum.enum :: 'a :: enum list)))"
  using mem_minimal_hitting_sets_iff_irreducible by (auto simp: UNIV_enum [symmetric])

lemma nosupset_code [code]:
  "F \<searrow> G = Set.filter (\<lambda>A. \<forall>B \<in> G. \<not> B \<subseteq> A) F"
  by (auto simp: mem_nosupset)

text \<open>The main theorem for a finite type is an instance of the general one.\<close>
theorem main_theorem_finite:
  fixes F G :: "'a :: enum set set"
  shows "F\<sharp> \<searrow> (F \<union> G)\<sharp> = F\<sharp> - (F \<union> G)\<sharp>"
  by (rule main_theorem)

end
