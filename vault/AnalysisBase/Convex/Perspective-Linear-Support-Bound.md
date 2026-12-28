---
type: "theorem"
title: "Linear supporting inequality for the perspective (Lemma 2.2) and its equality case"
summary: "For a convex L differentiable at j/m and m, m0 > 0, the tangent plane of the perspective G(j, m) = m L(j/m) at (j, m) lies below G at (j0, m0); for strictly convex L equality holds exactly when j/m = j0/m0."
tags: ["analysis", "convex-analysis", "perspective"]
aliases: []
lean: ["AnalysisBase.Convex.perspective_tangent_le", "AnalysisBase.Convex.perspective_tangent_eq_iff"]
challenge: "Challenges.AnalysisBase.Convex.Perspective"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $L, L' : \mathbb{R} \to \mathbb{R}$, $j, j_0 \in \mathbb{R}$ and $m, m_0 > 0$, and suppose $L$ has derivative $L'(j/m)$ at $j/m$. Write $G_j = L'(j/m)$ and $G_m = -L'(j/m)\,\tfrac{j}{m} + L(j/m)$ (the partial derivatives of the perspective at $(j, m)$, [[Perspective-Function-Derivatives]]).

1. If $L$ is convex on $\mathbb{R}$, then
$$G_j\,j_0 + G_m\,m_0 \le m_0\,L\!\left(\frac{j_0}{m_0}\right).$$
2. If $L$ is strictly convex on $\mathbb{R}$, equality holds in 1 if and only if $j/m = j_0/m_0$.

## Why it matters

Item 1 is Lemma 2.2 of the paper, the inequality that makes the perspective's gradient a subgradient; item 2 is the strict form used to identify the two velocities in the uniqueness proof of Theorem 1.2. Both feed [[Perspective-Gradient-Monotone]].

## Proof idea

As in the paper: $G_j\,j_0 + G_m\,m_0 = m_0\bigl(L(j/m) + L'(j/m)(j_0/m_0 - j/m)\bigr)$, and the bracket is at most $L(j_0/m_0)$ by the tangent-line inequality for the convex function $L$ at $j/m$. Multiply by $m_0 > 0$. Under strict convexity the tangent-line inequality is strict at $j_0/m_0 \ne j/m$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Lemma 2.2 (`lem:pers-mu`), `main.tex` lines 449–461. Item 2 is an addition: the paper uses the strict tangent inequality directly in the proof of Theorem 1.2 (lines 645–650).
2. Differences from the paper:
   - The paper states the lemma under Assumption 1 for each $x \in [0, 1]$; its proof uses only `eq:pers-derivatives`, $m_0 > 0$ and convexity of $L(x, \cdot)$. The Lean suppresses $x$ and assumes only convexity (strict convexity for item 2) of $L$ on $\mathbb{R}$ and differentiability at the single point $j/m$, with derivative written $L'(j/m)$.
   - The left side is written with the explicit formulas of `eq:pers-derivatives` and the right side as $m_0 L(j_0/m_0)$, which is $F(x, j_0, m_0)$ by `non-sing pers func`.
3. Vacuity check: $L(v) = v^2$, $L'(v) = 2v$, $j = 0$, $m = m_0 = 1$, $j_0 = 1$ gives $0 < 1$, strict, and $j/m \ne j_0/m_0$, as item 2 predicts. Both $m, m_0 > 0$ exclude division by zero; the derivative is a `HasDerivAt` hypothesis, not `deriv`.
4. Misprints: none found in Lemma 2.2.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Perspective`

**Lean:** `AnalysisBase.Convex.perspective_tangent_le`, in `AnalysisBase.Convex.Perspective`

```lean
AnalysisBase.Convex.perspective_tangent_le {L L' : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L) {j m : ℝ}
  (j₀ : ℝ) {m₀ : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀) (hL' : HasDerivAt L (L' (j / m)) (j / m)) :
  L' (j / m) * j₀ + (-L' (j / m) * (j / m) + L (j / m)) * m₀ ≤ m₀ * L (j₀ / m₀)
```

**Proof record:** [[Perspective-Linear-Support-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
