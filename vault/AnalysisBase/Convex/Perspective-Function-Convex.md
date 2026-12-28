---
type: "theorem"
title: "Joint convexity of the perspective on the half-plane"
summary: "If L is convex on the real line, its perspective (j, m) ↦ m L(j/m) is jointly convex on ℝ × (0, ∞)."
tags: ["analysis", "convex-analysis", "perspective"]
aliases: []
lean: ["AnalysisBase.Convex.convexOn_perspective"]
challenge: "Challenges.AnalysisBase.Convex.Perspective"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $L : \mathbb{R} \to \mathbb{R}$ be convex. Then $(j, m) \mapsto m\,L(j/m)$ is convex on $\mathbb{R} \times (0, \infty)$.

## Why it matters

Joint convexity of $F(x, \cdot, \cdot)$ is what makes the associated variational problem of the paper convex, and underlies the monotonicity of its operator in Section 3. See also [[Perspective-Gradient-Monotone]].

## Proof idea

For $a, b \ge 0$ with $a + b = 1$ and points $(j_1, m_1)$, $(j_2, m_2)$ with $m_i > 0$, put $M = a m_1 + b m_2 > 0$. Then
$$\frac{a j_1 + b j_2}{M} = \frac{a m_1}{M}\frac{j_1}{m_1} + \frac{b m_2}{M}\frac{j_2}{m_2},$$
a convex combination, and convexity of $L$ multiplied by $M$ gives the inequality.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Remark 2.1 (`rem:Lagrangian`), last sentence, `main.tex` line 446.
2. Differences from the paper:
   - The paper deduces joint convexity of $F(x, \cdot, \cdot)$ from `gen_pers_func` (line 323), as a supremum of linear functions, on all of $\mathbb{R} \times \mathbb{R}$ with values in $(-\infty, +\infty]$. The Lean proves convexity of the real-valued function $m\,L(j/m)$ on the open half-plane $m > 0$ only, where it equals $F$ by `non-sing pers func` (line 327), and for any convex $L$, with no Legendre structure or differentiability. The line $m = 0$ is not covered.
   - $x$ is suppressed.
3. Vacuity check: the domain is nonempty and convex; for $L(v) = v^2$ the statement is the convexity of $j^2/m$ on $m > 0$, which is not trivial. The division $j/m$ is honest on the domain.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Perspective`

**Lean:** `AnalysisBase.Convex.convexOn_perspective`, in `AnalysisBase.Convex.Perspective`

```lean
AnalysisBase.Convex.convexOn_perspective {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L) :
  ConvexOn ℝ (Set.univ ×ˢ Set.Ioi 0) fun p => p.2 * L (p.1 / p.2)
```

**Proof record:** [[Perspective-Function-Convex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
