---
type: "theorem"
title: "A C¹ function with vanishing partial derivatives on a rectangle is constant"
summary: "If f is C¹ on a non-degenerate closed rectangle and both partial derivatives vanish on the open rectangle, then f takes the same value at any two points of the closed rectangle."
tags: ["analysis", "calculus", "rectangle"]
aliases: []
lean: ["AnalysisBase.Domains.rect_is_const_of_partials_eq_zero"]
challenge: "Challenges.AnalysisBase.Domains.RectangleCalculus"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $R = [a, b] \times [c, d]$ and $f \in C^1(R)$. If $\partial_t f = 0$ and $\partial_x f = 0$ on $(a, b) \times (c, d)$ (derivatives within $R$), then $f(z_1) = f(z_2)$ for all $z_1, z_2 \in R$.

## Why it matters

The uniqueness proof of Theorem 1.2 of the paper ends with $\nabla\varphi^1 = \nabla\varphi^2$, hence $\varphi^1 - \varphi^2$ is constant, and the boundary condition makes it zero; this is that step.

## Proof idea

The partial derivatives are continuous on $R$ ([[Rectangle-C1-Partial-Derivatives]]) and vanish on the dense open rectangle, so they vanish on $R$. Then [[Rectangle-Slice-FTC]] along a horizontal and a vertical segment gives $f(t_1, x_1) = f(t_2, x_1) = f(t_2, x_2)$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), proof of Theorem 1.2 (`uniq. assoc. prob.`), `main.tex` lines 650–659.
2. Differences from the paper: stated for any rectangle with $a < b$, $c < d$, with the derivatives assumed to vanish only in the interior and the conclusion on the closed rectangle.
3. Vacuity check: $f = 0$ satisfies the hypotheses; $f(t, x) = t$ does not ($\partial_t f = 1$). The derivative within $R$ is honest since $R$ has unique derivatives.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectangleCalculus`

**Lean:** `AnalysisBase.Domains.rect_is_const_of_partials_eq_zero`, in `AnalysisBase.Domains.RectangleCalculus`

```lean
AnalysisBase.Domains.rect_is_const_of_partials_eq_zero {a b c d : ℝ} (hab : a < b) (hcd : c < d)
  {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc a b ×ˢ Set.Icc c d))
  (hft :
    ∀ z ∈ Set.Ioo a b ×ˢ Set.Ioo c d, (fderivWithin ℝ f (Set.Icc a b ×ˢ Set.Icc c d) z) (1, 0) = 0)
  (hfx :
    ∀ z ∈ Set.Ioo a b ×ˢ Set.Ioo c d, (fderivWithin ℝ f (Set.Icc a b ×ˢ Set.Icc c d) z) (0, 1) = 0)
  {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ Set.Icc a b ×ˢ Set.Icc c d) (hz₂ : z₂ ∈ Set.Icc a b ×ˢ Set.Icc c d) :
  f z₁ = f z₂
```

**Proof record:** [[Rectangle-Const-Of-Zero-Partials.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
