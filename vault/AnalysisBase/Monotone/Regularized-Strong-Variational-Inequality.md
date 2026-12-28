---
type: "theorem"
title: "Strong variational inequality for a regularized operator"
summary: "A monotone hemicontinuous operator perturbed by a positive multiple of a monotone, coercive, hemicontinuous operator admits a strong variational inequality solution."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.exists_strong_vi_regularized"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $X$ be a real normed space whose canonical inclusion into its continuous double dual $X''$ is surjective, let $X'$ be its continuous dual, and let $K \subseteq X$ be convex and closed. Let $\varepsilon \in \mathbb{R}$ satisfy $\varepsilon > 0$, let $A : X \to X'$ be [[Monotone-Operator|monotone]] and [[Hemicontinuous-Operator|hemicontinuous]] on $K$, and let $B : X \to X'$ be monotone, [[Coercive-Operator|coercive]] and hemicontinuous on $K$. Then there exists $u \in K$ such that
$$
\langle (A + \varepsilon B) u,\, v - u \rangle \ge 0 \qquad \text{for all } v \in K.
$$

## Why it matters

When a monotone hemicontinuous operator $A$ lacks coercivity, perturbing it by $\varepsilon B$ produces solvable approximate variational inequalities for every $\varepsilon > 0$, which is the standard elliptic or power-type regularization step in monotone operator and mean-field game existence proofs.

## Proof idea

Combine [[Monotone-Operator-Sum]] and [[Monotone-Operator-Nonnegative-Multiple]] to obtain monotonicity of $A + \varepsilon B$, [[Monotone-Operator-Coercive-Regularization]] to obtain coercivity, and [[Hemicontinuous-Operator-Sum]] with [[Hemicontinuous-Operator-Scalar-Multiple]] to obtain hemicontinuity; then apply [[Strong-VI-Reflexive]].

## Fidelity

This result is standard and new to this project with no single source, obtained directly from [[Strong-VI-Reflexive]]. Reflexivity of $X$ is stated as `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)` with no separate `[CompleteSpace X]` binder (completeness is automatic for a space isomorphic to a dual space). Likewise, no explicit `K.Nonempty` hypothesis appears because `IsCoerciveOperator K B` existentially provides a base point in $K$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.exists_strong_vi_regularized`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.exists_strong_vi_regularized.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X)) {K : Set X}
  (hK : Convex ℝ K) (hK_closed : IsClosed K) {A B : X → StrongDual ℝ X} {ε : ℝ} (hε : 0 < ε)
  (hA_mono : AnalysisBase.Monotone.IsMonotoneOperator K A)
  (hA_hemi : AnalysisBase.Monotone.IsHemicontinuousOperator K A)
  (hB_mono : AnalysisBase.Monotone.IsMonotoneOperator K B)
  (hB_coer : AnalysisBase.Monotone.IsCoerciveOperator K B)
  (hB_hemi : AnalysisBase.Monotone.IsHemicontinuousOperator K B) :
  ∃ u ∈ K, ∀ v ∈ K, 0 ≤ ((A + ε • B) u) (v - u)
```

**Proof record:** [[Regularized-Strong-Variational-Inequality.proof]]

## Lean dependencies

- [[Coercive-Operator]]
- [[Hemicontinuous-Operator]]
- [[Monotone-Operator]]
<!-- generated:end -->
