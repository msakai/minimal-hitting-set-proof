(*
  Isabelle/HOL formalization of the proof of f♯ ↘ (f ∪ g)♯ = f♯ \ (f ∪ g)♯,
  stated for families of arbitrary (possibly infinite) sets.

  References:

  * T. Imai, "One-line hack of knuth's algorithm for minimal hitting set
    computation with ZDDs," vol. 2015-AL-155, no. 15, Nov. 2015, pp. 1-3.
    [Online]. Available: <https://id.nii.ac.jp/1001/00145799/>.

  HOL sets are extensional, so the theorem is an equation between sets,
  as in the Lean version.  See Finite.thy for the finite version.
*)
theory Basic
  imports Main
begin

section \<open>Hitting sets\<close>

text \<open>\<open>A\<close> is a hitting set of \<open>F\<close> if \<open>A\<close> intersects every member of \<open>F\<close>.\<close>
definition is_hitting_set :: "'a set set \<Rightarrow> 'a set \<Rightarrow> bool" where
  "is_hitting_set F A \<longleftrightarrow> (\<forall>B \<in> F. A \<inter> B \<noteq> {})"

text \<open>A superset of a hitting set is again a hitting set.\<close>
lemma is_hitting_set_mono:
  assumes "is_hitting_set F A" and "A \<subseteq> B"
  shows "is_hitting_set F B"
  using assms unfolding is_hitting_set_def by blast

text \<open>A hitting set of \<open>G\<close> is a hitting set of any subfamily \<open>F \<subseteq> G\<close>.\<close>
lemma is_hitting_set_anti:
  assumes "is_hitting_set G A" and "F \<subseteq> G"
  shows "is_hitting_set F A"
  using assms unfolding is_hitting_set_def by blast

section \<open>Minimal hitting sets\<close>

text \<open>
  Minimality with respect to inclusion, as Mathlib's \<open>Minimal\<close>:
  \<open>P A\<close> holds, and every \<open>B\<close> with \<open>P B\<close> and \<open>B \<subseteq> A\<close> satisfies \<open>A \<subseteq> B\<close>.
\<close>
definition minimal :: "('a set \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> bool" where
  "minimal P A \<longleftrightarrow> P A \<and> (\<forall>B. P B \<longrightarrow> B \<subseteq> A \<longrightarrow> A \<subseteq> B)"

lemma minimal_eq_of_subset:
  assumes "minimal P A" and "P B" and "B \<subseteq> A"
  shows "B = A"
  using assms unfolding minimal_def by blast

text \<open>The family \<open>F\<sharp>\<close> of all (inclusion-)minimal hitting sets of \<open>F\<close>.\<close>
definition minimal_hitting_sets :: "'a set set \<Rightarrow> 'a set set" (\<open>_\<sharp>\<close> [1000] 1000) where
  "F\<sharp> = {A. minimal (is_hitting_set F) A}"

lemma mem_minimal_hitting_sets: "A \<in> F\<sharp> \<longleftrightarrow> minimal (is_hitting_set F) A"
  unfolding minimal_hitting_sets_def by simp

text \<open>
  Since being a hitting set is monotone, minimality is equivalent to
  irreducibility: no single element can be removed.
  (This corresponds to \<open>Irreducible\<close> in the original Rocq proof in \<open>rocq-original/\<close>.)
  The direction from irreducibility to minimality uses excluded middle.
\<close>
lemma mem_minimal_hitting_sets_iff_irreducible:
  "A \<in> F\<sharp> \<longleftrightarrow> is_hitting_set F A \<and> (\<forall>x \<in> A. \<not> is_hitting_set F (A - {x}))"
proof
  assume "A \<in> F\<sharp>"
  then have min: "minimal (is_hitting_set F) A"
    by (simp add: mem_minimal_hitting_sets)
  show "is_hitting_set F A \<and> (\<forall>x \<in> A. \<not> is_hitting_set F (A - {x}))"
  proof (intro conjI ballI notI)
    show "is_hitting_set F A"
      using min unfolding minimal_def by simp
  next
    fix x
    assume "x \<in> A" and "is_hitting_set F (A - {x})"
    then have "A - {x} = A"
      using minimal_eq_of_subset [OF min] by blast
    with \<open>x \<in> A\<close> show False by blast
  qed
next
  assume irr: "is_hitting_set F A \<and> (\<forall>x \<in> A. \<not> is_hitting_set F (A - {x}))"
  have "A \<subseteq> B" if "is_hitting_set F B" and "B \<subseteq> A" for B
  proof (rule ccontr)
    assume "\<not> A \<subseteq> B"
    then obtain x where "x \<in> A" and "x \<notin> B" by blast
    \<comment> \<open>\<open>A - {x}\<close> contains the hitting set \<open>B\<close>, so it is a hitting set.\<close>
    with \<open>B \<subseteq> A\<close> have "B \<subseteq> A - {x}" by blast
    with \<open>is_hitting_set F B\<close> have "is_hitting_set F (A - {x})"
      by (rule is_hitting_set_mono)
    with irr \<open>x \<in> A\<close> show False by blast
  qed
  with irr show "A \<in> F\<sharp>"
    by (simp add: mem_minimal_hitting_sets minimal_def)
qed

section \<open>The main theorem\<close>

text \<open>\<open>F \<searrow> G\<close> is the family of members of \<open>F\<close> that contain no member of \<open>G\<close>.\<close>
definition nosupset :: "'a set set \<Rightarrow> 'a set set \<Rightarrow> 'a set set" (infixl \<open>\<searrow>\<close> 70) where
  "F \<searrow> G = {A \<in> F. \<forall>B \<in> G. \<not> B \<subseteq> A}"

lemma mem_nosupset: "A \<in> F \<searrow> G \<longleftrightarrow> A \<in> F \<and> (\<forall>B \<in> G. \<not> B \<subseteq> A)"
  unfolding nosupset_def by simp

text \<open>
  For \<open>A \<in> F\<sharp>\<close>, some member of \<open>(F \<union> G)\<sharp>\<close> is contained in \<open>A\<close>
  if and only if \<open>A\<close> itself belongs to \<open>(F \<union> G)\<sharp>\<close>.
\<close>
lemma exists_subset_iff_mem:
  assumes A: "A \<in> F\<sharp>"
  shows "(\<exists>B \<in> (F \<union> G)\<sharp>. B \<subseteq> A) \<longleftrightarrow> A \<in> (F \<union> G)\<sharp>"
proof
  assume "\<exists>B \<in> (F \<union> G)\<sharp>. B \<subseteq> A"
  then obtain B where B: "B \<in> (F \<union> G)\<sharp>" and "B \<subseteq> A" by blast
  \<comment> \<open>\<open>B\<close> hits \<open>F \<union> G\<close>, hence in particular hits \<open>F\<close>.\<close>
  from B have "is_hitting_set (F \<union> G) B"
    by (simp add: mem_minimal_hitting_sets minimal_def)
  then have "is_hitting_set F B"
    by (rule is_hitting_set_anti) simp
  \<comment> \<open>\<open>A\<close> is a minimal hitting set of \<open>F\<close> and \<open>B \<subseteq> A\<close>, hence \<open>B = A\<close>.\<close>
  moreover from A have "minimal (is_hitting_set F) A"
    by (simp add: mem_minimal_hitting_sets)
  ultimately have "B = A"
    using \<open>B \<subseteq> A\<close> by (simp add: minimal_eq_of_subset)
  with B show "A \<in> (F \<union> G)\<sharp>" by simp
next
  assume "A \<in> (F \<union> G)\<sharp>"
  then show "\<exists>B \<in> (F \<union> G)\<sharp>. B \<subseteq> A" by blast
qed

text \<open>\<open>f\<sharp> \<searrow> (f \<union> g)\<sharp> = f\<sharp> - (f \<union> g)\<sharp>\<close>\<close>
theorem main_theorem: "F\<sharp> \<searrow> (F \<union> G)\<sharp> = F\<sharp> - (F \<union> G)\<sharp>"
proof (rule set_eqI)
  fix A
  show "A \<in> F\<sharp> \<searrow> (F \<union> G)\<sharp> \<longleftrightarrow> A \<in> F\<sharp> - (F \<union> G)\<sharp>"
  proof
    assume "A \<in> F\<sharp> \<searrow> (F \<union> G)\<sharp>"
    then have "A \<in> F\<sharp>" and no_sub: "\<forall>B \<in> (F \<union> G)\<sharp>. \<not> B \<subseteq> A"
      by (simp_all add: mem_nosupset)
    \<comment> \<open>If \<open>A\<close> were in \<open>(F \<union> G)\<sharp>\<close>, then \<open>B = A\<close> would contradict \<open>no_sub\<close>.\<close>
    then have "A \<notin> (F \<union> G)\<sharp>" by blast
    with \<open>A \<in> F\<sharp>\<close> show "A \<in> F\<sharp> - (F \<union> G)\<sharp>" by simp
  next
    assume "A \<in> F\<sharp> - (F \<union> G)\<sharp>"
    then have A: "A \<in> F\<sharp>" and "A \<notin> (F \<union> G)\<sharp>" by simp_all
    \<comment> \<open>By \<open>exists_subset_iff_mem\<close>, no member of \<open>(F \<union> G)\<sharp>\<close> is contained in \<open>A\<close>.\<close>
    with exists_subset_iff_mem [OF A] have "\<forall>B \<in> (F \<union> G)\<sharp>. \<not> B \<subseteq> A" by blast
    with A show "A \<in> F\<sharp> \<searrow> (F \<union> G)\<sharp>" by (simp add: mem_nosupset)
  qed
qed

end
