# 5.8 Verify an exported proof in Isabelle/HOL

[Tutorial sequence](index.md) · Previous: [5.7 Exchange proofs with OpenTheory](opentheory.md)

**Goal:** prove Cantor's theorem in pure polymorphic HOL inside `judgment` with
zero axioms, export the derivation as an OpenTheory version 6 article
(`cantor.art`), and independently verify every inference step inside
Isabelle/HOL's kernel using
[`isabelle-opentheory`](https://github.com/xrchz/isabelle-opentheory).

Complete the [Store setup from Lesson 5.4](saving-libraries.md#enable-store)
first (`libjudgment_store.so` on Linux, `libjudgment_store.dylib` on macOS).

## 1. Theorem and diagonalization proof

Cantor's theorem states that for any type $A$, no function
$f : A \to (A \to \mathrm{Prop})$ is surjective onto the predicate space
$A \to \mathrm{Prop}$:

$$
[A] \vdash \forall f : (A \to A \to \mathrm{Prop}).\;
(\forall g : (A \to \mathrm{Prop}).\; \exists x : A.\; f(x) = g) \to \bot.
$$

The derivation uses pure higher-order logic with zero axioms:

1. Define the diagonal predicate $D := \lambda y:A.\; (f(y)(y) \to \bot)$.
2. Instantiate surjectivity at $D$ and eliminate the existential with `obtain`
   to fix a witness $w : A$ satisfying $f(w) = D$.
3. Rewrite $f(w)$ to $D$ in $f(w)(w)$ and apply $\beta$-reduction (`rfl`) to
   obtain the propositional equality $f(w)(w) = (f(w)(w) \to \bot)$.
4. Derive $f(w)(w) \to \bot$, rewrite back along the equality to derive
   $f(w)(w)$, and apply modus ponens to obtain $\bot$.

The Mojo and Python programs below prove Cantor's theorem over the `classical`
profile (which supplies the HOL definitions of `True`, `False`, `∧`, `∨`, `→`,
`∀`, and `∃` needed to write natural-deduction proofs to OpenTheory) and export
bit-identical 5,354-line OpenTheory v6 articles:

<!-- example: docs/examples/store/opentheory_isabelle.mojo -->

## 2. Export `cantor.art`

Pass an output file path to either the Mojo or Python program to write
`cantor.art` into a working directory:

```sh
mkdir -p /tmp/isabelle-cantor
PYTHONPATH=bindings/python pixi run python \
  docs/examples/python/store/opentheory_isabelle.py /tmp/isabelle-cantor/cantor.art
```

Or in Mojo (direct package; thin-client programs import `Article`, `Library`,
and `Budget` from `judgment` as in
[Lesson 5.4](saving-libraries.md#enable-store)):

```sh
pixi run build-store
pixi run mojo run -I build \
  docs/examples/store/opentheory_isabelle.mojo /tmp/isabelle-cantor/cantor.art
```

Both produce the exact same OpenTheory v6 article (5,354 lines). Its only
constants and type constructors are the core HOL symbols (`core.arrow`,
`core.Prop`, `core.eq`, `core.forall`, `core.imp`, `core.and`, `core.exists`,
`core.True`, `core.False`), and its only article `axiom` commands are the
standard HOL logical connective definitions.

## 3. Independently check `cantor.art` in Isabelle/HOL

The [OpenTheory website](https://www.gilith.com/opentheory/) points to
[`xrchz/isabelle-opentheory`](https://github.com/xrchz/isabelle-opentheory) for
replaying OpenTheory articles inside Isabelle/HOL. It reads every command in an
`.art` file and executes the corresponding primitive inferences directly through
Isabelle's Standard ML kernel (`Thm.reflexive`, `Thm.symmetric`,
`Thm.transitive`, `Thm.combination`, `Thm.abstract_rule`, `Thm.beta_conversion`,
`Thm.assume`, `Thm.implies_intr`, `Thm.implies_elim`, `Thm.instantiate`).

Because upstream `xrchz/isabelle-opentheory` targeted Isabelle2019, this
repository includes a small compatibility script
(`docs/examples/store/isabelle_verify/update_isabelle_opentheory.py`) that
updates its ML calls (`TVars.make`, `Vars.make`, `Names.make_set`,
`Global_Theory.add_def`, `File.read_lines`, `Parse.path_input`) for
Isabelle2025/2026 without altering any logical inference step.

Prepare the Isabelle session directory:

```sh
git clone --depth 1 https://github.com/xrchz/isabelle-opentheory.git /tmp/isabelle-opentheory
python3 docs/examples/store/isabelle_verify/update_isabelle_opentheory.py \
  /tmp/isabelle-opentheory/opentheory.ML /tmp/isabelle-cantor/opentheory.ML
cp docs/examples/store/isabelle_verify/ROOT \
   docs/examples/store/isabelle_verify/CheckCantor.thy \
   /tmp/isabelle-cantor/
```

`CheckCantor.thy` maps `judgment`'s core type and constant names to Isabelle's
`HOL` equivalents, proves the standard HOL connective definitions inside
Isabelle (`by auto`, no unchecked axioms), replays `cantor.art` via `art_file`,
and proves `cantor_verified` directly from the replayed theorem:

```isabelle
theory CheckCantor
  imports Main
  keywords "art_file" :: thy_decl
begin

(* ... type_definition_Collect_iff and ML_file "opentheory.ML" ... *)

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

lemma [opentheory]: "True = ((\<lambda>p::bool. p) = (\<lambda>p. p))" by auto
lemma [opentheory]: "All = (\<lambda>P. P = (\<lambda>x::'a. True))" unfolding fun_eq_iff by auto
lemma [opentheory]: "(\<longrightarrow>) = (\<lambda>p q. (p \<and> q) = p)" unfolding fun_eq_iff by auto
lemma [opentheory]: "(\<and>) = (\<lambda>p q. (\<lambda>f. f p q :: bool) = (\<lambda>f. f True True))"
  apply (simp add: fun_eq_iff, safe, simp_all)
  apply (drule_tac x="\<lambda>x y. x" in spec, simp)
  apply (drule_tac x="\<lambda>x y. y" in spec, simp)
  done
lemma [opentheory]: "(\<or>) = (\<lambda>p q. \<forall>r. (p \<longrightarrow> r) \<longrightarrow> (q \<longrightarrow> r) \<longrightarrow> r)" unfolding fun_eq_iff by auto
lemma [opentheory]: "Ex = (\<lambda>P. \<forall>q. (\<forall>x::'a. P x \<longrightarrow> q) \<longrightarrow> q)" unfolding fun_eq_iff by auto
lemma [opentheory]: "False = (\<forall>p. p)" by auto

art_file "cantor.art" "?0" \<rightharpoonup> "a" "_authoring_type_0_0" \<rightharpoonup> "a"

theorem cantor_verified:
  "\<forall>f::'a \<Rightarrow> 'a \<Rightarrow> bool. (\<forall>g::'a \<Rightarrow> bool. \<exists>x::'a. f x = g) \<longrightarrow> False"
  by (rule opentheory)

thm cantor_verified
thm_oracles cantor_verified

end
```

Run Isabelle/HOL in batch mode and inspect the build log:

```sh
isabelle build -v -D /tmp/isabelle-cantor
isabelle build_log CheckCantor | tail -n 16
```

Output (verified on Isabelle2026 in ~0.7 s):

```text
Running CheckCantor ...
CheckCantor: theory CheckCantor.CheckCantor
Timing CheckCantor (8 threads, 0.711s elapsed time, 0.810s cpu time, 0.035s GC time, factor 1.14)
Finished CheckCantor (0:00:02 elapsed time)

Output (line 67 of "/tmp/isabelle-cantor/CheckCantor.thy"):
\<forall>bound44. (\<forall>bound45. \<exists>bound46. bound44 bound46 = bound45) \<longrightarrow> False

Output (line 69 of "/tmp/isabelle-cantor/CheckCantor.thy"):
theorem cantor_verified: \<forall>f. (\<forall>g. \<exists>x. f x = g) \<longrightarrow> False

Output (line 74 of "/tmp/isabelle-cantor/CheckCantor.thy"):
oracles:
```

## 4. What this audit establishes

- **Independent kernel verification:** Isabelle/HOL did not run `judgment`, did
  not trust `judgment_core`, and did not use `sorry` or any oracle
  (`oracles:` is empty). It replayed every primitive inference step from
  `cantor.art` through its own ML kernel.
- **No extra axioms:** the five `axiom` commands inside `cantor.art` are the
  standard HOL definitions of the logical connectives (`True`, `All`, `-->`,
  `/\`, `Ex`, `False`), each proved as a theorem in Isabelle/HOL's `Main`
  before `art_file` runs.
- **No vendor lock-in:** the resulting `cantor_verified` is an ordinary
  Isabelle/HOL theorem usable in downstream Isabelle theories.

## Exercise

Edit `/tmp/isabelle-cantor/cantor.art` to delete one `eqMp` or `trans` line (or
replace the final `thm` target with `False`), then re-run
`isabelle build -v -D /tmp/isabelle-cantor`. What happens?

<details markdown="1">
<summary>Answer</summary>

`isabelle build` fails with an ML kernel error on the corrupted line:
`opentheory.ML` cannot construct an Isabelle `thm` from an invalid stack
transition or mismatched conclusion, because Isabelle's kernel rejects any
inference that does not match its primitive rules.

</details>

**Next:** [5.9 Transport theorems between theories with interpretations](theory-interpretations.md).
