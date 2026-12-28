---
type: "theorem"
title: "Monotonicity of the gradient of the perspective, and its equality case"
summary: "For convex L differentiable at j1/m1 and j2/m2 with m1, m2 > 0, the gradient (G_j, G_m) of the perspective is monotone; for strictly convex L the pairing vanishes exactly when j1/m1 = j2/m2."
tags: ["analysis", "convex-analysis", "perspective", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Convex.perspective_monotone_nonneg", "AnalysisBase.Convex.perspective_monotone_eq_zero_iff"]
challenge: "Challenges.AnalysisBase.Convex.Perspective"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $L, L' : \mathbb{R} \to \mathbb{R}$, $j_1, j_2 \in \mathbb{R}$, $m_1, m_2 > 0$, and suppose $L$ has derivative $L'(j_i/m_i)$ at $j_i/m_i$ for $i = 1, 2$. Write $G_j^i = L'(j_i/m_i)$ and $G_m^i = -L'(j_i/m_i)\,\tfrac{j_i}{m_i} + L(j_i/m_i)$, and
$$P = (G_j^1 - G_j^2)(j_1 - j_2) + (G_m^1 - G_m^2)(m_1 - m_2).$$

1. If $L$ is convex on $\mathbb{R}$, then $P \ge 0$.
2. If $L$ is strictly convex on $\mathbb{R}$, then $P = 0$ if and only if $j_1/m_1 = j_2/m_2$.

## Why it matters

With $j_i = -\varphi^i_t$ and $m_i = \varphi^i_x > 0$, $P$ is the integrand in the uniqueness proof of Theorem 1.2 of the paper, and item 2 is the step that concludes $v^1 = v^2$. Integrated, item 1 gives the monotonicity of the perspective part of the operator in Proposition 3.14.

## Proof idea

By Euler's identity ([[Perspective-Function-Derivatives]]), $G_j^i j_i + G_m^i m_i = m_i L(j_i/m_i)$, so
$$P = \bigl[m_1 L(j_1/m_1) - G_j^2 j_1 - G_m^2 m_1\bigr] + \bigl[m_2 L(j_2/m_2) - G_j^1 j_2 - G_m^1 m_2\bigr],$$
and each bracket is nonnegative by [[Perspective-Linear-Support-Bound]]. Under strict convexity, $P = 0$ forces both brackets to vanish, hence $j_1/m_1 = j_2/m_2$ by the equality case; conversely, equal ratios give equal gradients, so $P = 0$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), proof of Theorem 1.2 (`uniq. assoc. prob.`), `main.tex` lines 640–652, and Proposition 3.14 (`Monotonicity theorem`), lines 1119–1134.
2. Differences from the paper:
   - The paper does not state this pointwise inequality as a result: in Theorem 1.2 it appears inside an integral, and Proposition 3.14 argues through the Gâteaux derivative of an integral functional. The Lean isolates the pointwise statement, for a function $L$ of $v$ alone ($x$ suppressed), with only (strict) convexity and differentiability at the two points.
   - Item 2 characterizes $P = 0$ by equality of the ratios $j_1/m_1 = j_2/m_2$, not of the points: the perspective is $1$-homogeneous, so its gradient is constant along rays. This matches the paper's conclusion $v^1 = v^2$ (line 650).
3. Vacuity check: for $L(v) = v^2$, $(j_1, m_1) = (1, 1)$, $(j_2, m_2) = (0, 1)$ one gets $P = 2 > 0$ and different ratios; for $(j_2, m_2) = (2, 2)$, $P = 0$ and equal ratios. Both positivity hypotheses rule out division by zero; derivatives are `HasDerivAt` hypotheses.
4. Misprints: none found in the passages read.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Perspective`

**Lean:** `AnalysisBase.Convex.perspective_monotone_nonneg`, in `AnalysisBase.Convex.Perspective`

```lean
AnalysisBase.Convex.perspective_monotone_nonneg {L L' : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L)
  {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hL'₁ : HasDerivAt L (L' (j₁ / m₁)) (j₁ / m₁))
  (hL'₂ : HasDerivAt L (L' (j₂ / m₂)) (j₂ / m₂)) :
  0 ≤
    (L' (j₁ / m₁) - L' (j₂ / m₂)) * (j₁ - j₂) +
      (-L' (j₁ / m₁) * (j₁ / m₁) + L (j₁ / m₁) - (-L' (j₂ / m₂) * (j₂ / m₂) + L (j₂ / m₂))) *
        (m₁ - m₂)
```

**Proof record:** [[Perspective-Gradient-Monotone.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
