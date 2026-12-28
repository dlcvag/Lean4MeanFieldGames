Verdict: PASS

# Audit Comparison: Coercive-Operator-On-Bounded-Set

- **Note:** `vault/AnalysisBase/Monotone/Coercive-Operator-On-Bounded-Set.md`
- **Lean declaration:** `AnalysisBase.Monotone.isCoerciveOperator_of_isBounded`
- **Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus` (`Challenges/AnalysisBase/Monotone/OperatorCalculus.lean:77-81`), using `AnalysisBase.Monotone.IsCoerciveOperator` (`lean/AnalysisBase/Spec/Monotone/Basic.lean:39-41`)
- **Fingerprint:** `b711b3c609a53494c572f8647f3f0212d384a83446d6d9223c95fe155f1a3fa2`
- **Source:** Project lemma (`project-lemma` tag in front matter, `sources: []`). No printed source states this result (`plan.md` section 7, 22 November 2026 ruling).

## Source Reconstruction

The note carries the `project-lemma` tag in its front matter and `sources: []`, and its Fidelity section states plainly that no source prints this result: it records an immediate consequence of the project's filter-based definition of coercivity (`IsCoerciveOperator`, `plan.md` section 7, 22 November 2026 ruling).

## Proof Sketch (`project-lemma` verification)

Pick $v_0 \in D$ from `hne : D.Nonempty`. By `lean/AnalysisBase/Spec/Monotone/Basic.lean:39-41`, `IsCoerciveOperator D A` requires $v_0 \in D$ together with
$$\mathrm{Tendsto}\Bigl(v \mapsto \frac{\langle A v - A v_0, v - v_0 \rangle}{\lVert v \rVert},\ \mathrm{Bornology.cobounded}\ X \sqcap \mathcal{P}(D),\ \mathrm{atTop}\Bigr).$$
Since `hD : Bornology.IsBounded D`, the complement $D^c$ belongs to `Bornology.cobounded X`, while $D \in \mathcal{P}(D)$. Therefore $\emptyset = D^c \cap D \in \mathrm{Bornology.cobounded}\ X \sqcap \mathcal{P}(D)$, so $\mathrm{Bornology.cobounded}\ X \sqcap \mathcal{P}(D) = \bot$. Every function tends along the bottom filter $\bot$ to `atTop`, so $v_0$ witnesses `IsCoerciveOperator D A` for any map $A : X \to X'$.

## Comparison

1. **Project-lemma compliance (`plan.md` section 7, 22 November 2026 ruling):**
   - Front matter carries `project-lemma`; Fidelity states plainly that no source prints this result and explains why `Bornology.IsBounded D` makes the `Tendsto` filter equal to `⊥` without any continuity or monotonicity assumption; and the proof sketch above verifies the statement as written.
2. **Note against Lean:**
   - Every binder and hypothesis in `Challenges/AnalysisBase/Monotone/OperatorCalculus.lean:77-81` matches the English Statement verbatim, and the Fidelity section matches `lean/AnalysisBase/Spec/Monotone/Basic.lean:39-41`.
3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** No norm constants appear; the existential base point $v_0 \in D$ required by `IsCoerciveOperator D A` is supplied directly by `hne : D.Nonempty`.
   - **Vacuity:** Non-vacuous, witnessed by $X = \mathbb{R}$, $D = \{0\}$, and $A = 0$.
   - **Junk values:** Division by $\lVert v \rVert$ inside `IsCoerciveOperator` occurs only under the limit filter `Bornology.cobounded X ⊓ 𝓟 D`, which equals `⊥` here, so no division-by-zero junk enters.
4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Coercive-Operator-On-Bounded-Set`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}` | typing | Ambient type in the statement of `isCoerciveOperator_of_isBounded`. |
| `[NormedAddCommGroup X]`, `[NormedSpace ℝ X]` | ruled (plan.md section 7) | Real normed vector space structure for the dual space and coercivity filter in this project lemma. |
| `{D : Set X}` | ruled (plan.md section 7) | Domain subset $D \subseteq X$ on which coercivity is asserted. |
| `{A : X → StrongDual ℝ X}` | ruled (plan.md section 7) | Arbitrary operator $A : X \to X'$ from $X$ to its continuous dual. |
| `(hD : Bornology.IsBounded D)` | ruled (plan.md section 7) | Boundedness of $D$, ensuring `Bornology.cobounded X ⊓ 𝓟 D = ⊥`. |
| `(hne : D.Nonempty)` | ruled (plan.md section 7) | Nonemptiness of $D$, supplying the base point $v_0 \in D$ required by `IsCoerciveOperator`. |
