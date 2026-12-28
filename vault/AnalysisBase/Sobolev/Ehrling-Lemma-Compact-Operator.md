---
type: "theorem"
title: "Ehrling's lemma for a compact operator"
summary: "If T : X → Y is a compact linear operator and J : Y → Z an injective bounded linear operator between real normed spaces, then for every ε > 0 there is C ≥ 0 with ‖Tx‖ ≤ ε‖x‖ + C‖J(Tx)‖ for all x."
tags: ["analysis", "functional-analysis", "compact-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_norm_le_eps_mul_add_of_isCompactOperator"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzMorreyCompact"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$, $Y$, $Z$ be real normed spaces, $T:X\to Y$ a compact bounded linear operator and
$J:Y\to Z$ an injective bounded linear operator. For every $\varepsilon>0$ there is $C\ge0$ with
$$\|Tx\|_Y\le\varepsilon\|x\|_X+C\,\|J(Tx)\|_Z\qquad(x\in X).$$

## Why it matters

With $X=W^{1,p}(\Omega)$, $Y=L^q(\Omega)$ and $Z=L^1(\Omega)$ it gives Ehrling's interpolation
inequality from a compact embedding, including the endpoint $q=\infty$, where no interpolation
between finite exponents is available ([[Lipschitz-Domain-Ehrling]],
[[Lipschitz-Domain-Compact-Embedding-Linfty]]).

## Proof idea

If not, there are $x_k$ with $\|Tx_k\|>\varepsilon\|x_k\|+k\|J(Tx_k)\|$. Then $x_k\ne0$, and after
normalizing $\|x_k\|=1$ we get $\|J(Tx_k)\|\le\|T\|/k\to0$. By compactness a subsequence
$Tx_{k_j}$ converges to some $y$, so $Jy=0$ and $y=0$ by injectivity, while
$\|Tx_{k_j}\|>\varepsilon$ for all $j$, a contradiction.

## Fidelity

This note is a project lemma: no source in `literature/` prints it in this form. It is the usual
contradiction argument behind Ehrling's (or Lions's) lemma for a compact embedding
$X\subset\subset Y\subseteq Z$, written for a compact operator $T$ and an injective $J$ so that
no inclusion of spaces is needed. Completeness of the spaces is not used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzMorreyCompact`

**Lean:** `AnalysisBase.Sobolev.exists_norm_le_eps_mul_add_of_isCompactOperator`, in `AnalysisBase.Sobolev.LipschitzMorreyCompact`

```lean
AnalysisBase.Sobolev.exists_norm_le_eps_mul_add_of_isCompactOperator.{u_1, u_2, u_3} {X : Type u_1}
  {Y : Type u_2} {Z : Type u_3} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : X →L[ℝ] Y}
  (hT : IsCompactOperator ⇑T) {J : Y →L[ℝ] Z} (hJ : Function.Injective ⇑J) {ε : ℝ} (hε : 0 < ε) :
  ∃ C, 0 ≤ C ∧ ∀ (x : X), ‖T x‖ ≤ ε * ‖x‖ + C * ‖J (T x)‖
```

**Proof record:** [[Ehrling-Lemma-Compact-Operator.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
