theory CheckCantor
  imports Main
  keywords "art_file" :: thy_decl
begin

lemma type_definition_Collect_iff:
  assumes "type_definition Rep Abs (Collect P)"
  shows "P r \<longleftrightarrow> (Rep (Abs r) = r)"
proof
  assume "P r"
  hence "r \<in> Collect P" by simp
  thus "Rep (Abs r) = r"
    by (rule type_definition.Abs_inverse [OF assms])
next
  have "Rep (Abs r) \<in> Collect P"
    by (rule type_definition.Rep [OF assms])
  also assume "Rep (Abs r) = r"
  finally show "P r" by simp
qed

ML_file "opentheory.ML"

setup OpenTheory.setup

setup \<open>
  fold OpenTheory.add_tyop
  [("core.arrow", @{type_name "fun"}),
   ("core.Prop", @{type_name "bool"})]
\<close>

setup \<open>
  fold OpenTheory.add_const
  [("core.eq", @{const_name "HOL.eq"}),
   ("core.forall", @{const_name "All"}),
   ("core.imp", @{const_name "HOL.implies"}),
   ("core.or", @{const_name "HOL.disj"}),
   ("core.and", @{const_name "HOL.conj"}),
   ("core.exists", @{const_name "Ex"}),
   ("core.True", @{const_name "True"}),
   ("core.False", @{const_name "False"})]
\<close>

lemma [opentheory]: "True = ((\<lambda>p::bool. p) = (\<lambda>p. p))"
  by auto

lemma [opentheory]: "All = (\<lambda>P. P = (\<lambda>x::'a. True))"
  unfolding fun_eq_iff by auto

lemma [opentheory]: "(\<longrightarrow>) = (\<lambda>p q. (p \<and> q) = p)"
  unfolding fun_eq_iff by auto

lemma [opentheory]: "(\<and>) = (\<lambda>p q. (\<lambda>f. f p q :: bool) = (\<lambda>f. f True True))"
  apply (simp add: fun_eq_iff, safe, simp_all)
  apply (drule_tac x="\<lambda>x y. x" in spec, simp)
  apply (drule_tac x="\<lambda>x y. y" in spec, simp)
  done

lemma [opentheory]: "(\<or>) = (\<lambda>p q. \<forall>r. (p \<longrightarrow> r) \<longrightarrow> (q \<longrightarrow> r) \<longrightarrow> r)"
  unfolding fun_eq_iff by auto

lemma [opentheory]: "Ex = (\<lambda>P. \<forall>q. (\<forall>x::'a. P x \<longrightarrow> q) \<longrightarrow> q)"
  unfolding fun_eq_iff by auto

lemma [opentheory]: "False = (\<forall>p. p)"
  by auto

art_file "cantor.art" "?0" \<rightharpoonup> "a" "_authoring_type_0_0" \<rightharpoonup> "a"

theorem cantor_verified:
  "\<forall>f::'a \<Rightarrow> 'a \<Rightarrow> bool. (\<forall>g::'a \<Rightarrow> bool. \<exists>x::'a. f x = g) \<longrightarrow> False"
  by (rule opentheory)

thm cantor_verified
thm_oracles cantor_verified

end
