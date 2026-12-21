(*
  Small computational examples for the finite version, the same as in
  lean/MinimalHittingSets/Examples.lean.  The universe is the three-element type
  finite_3 from HOL's Enum theory; its elements a\<^sub>1, a\<^sub>2, a\<^sub>3 play the role of
  0, 1, 2 in Fin 3.

  The examples are proved with code_simp, which evaluates by rewriting with the
  code equations inside the logic, so the results are checked by the kernel
  (unlike eval, which trusts the code generator).
*)
theory Examples
  imports Finite
begin

text \<open>\<open>Enum\<close> hides the names of \<open>finite_3\<close> and its elements, so give them short names.\<close>
type_synonym three = Enum.finite_3
abbreviation (input) a\<^sub>1 :: three where "a\<^sub>1 \<equiv> Enum.finite_3.a\<^sub>1"
abbreviation (input) a\<^sub>2 :: three where "a\<^sub>2 \<equiv> Enum.finite_3.a\<^sub>2"
abbreviation (input) a\<^sub>3 :: three where "a\<^sub>3 \<equiv> Enum.finite_3.a\<^sub>3"

definition F :: "three set set" where
  "F = {{a\<^sub>1, a\<^sub>2}, {a\<^sub>2, a\<^sub>3}}"

definition G :: "three set set" where
  "G = {{a\<^sub>1}}"

text \<open>The minimal hitting sets of \<open>F\<close> are \<open>{a\<^sub>2}\<close> and \<open>{a\<^sub>1, a\<^sub>3}\<close>.\<close>
lemma "F\<sharp> = {{a\<^sub>2}, {a\<^sub>1, a\<^sub>3}}"
  by code_simp

text \<open>The minimal hitting sets of \<open>F \<union> G\<close> are \<open>{a\<^sub>1, a\<^sub>2}\<close> and \<open>{a\<^sub>1, a\<^sub>3}\<close>.\<close>
lemma "(F \<union> G)\<sharp> = {{a\<^sub>1, a\<^sub>2}, {a\<^sub>1, a\<^sub>3}}"
  by code_simp

text \<open>Both sides of the main theorem evaluate to \<open>{{a\<^sub>2}}\<close>.\<close>
lemma "F\<sharp> \<searrow> (F \<union> G)\<sharp> = {{a\<^sub>2}}"
  by code_simp

lemma "F\<sharp> - (F \<union> G)\<sharp> = {{a\<^sub>2}}"
  by code_simp

end
