---
type: "theorem"
title: "Fundamental theorem of calculus on the slices of a rectangle"
summary: "For f in C¹ of a non-degenerate closed rectangle, the difference of f between two points of a horizontal or vertical segment of the rectangle is the integral of the corresponding partial derivative along it, which is integrable."
tags: ["analysis", "calculus", "rectangle"]
aliases: []
lean: ["AnalysisBase.Domains.rect_ftc_slice_snd", "AnalysisBase.Domains.rect_ftc_slice_fst"]
challenge: "Challenges.AnalysisBase.Domains.RectangleCalculus"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $R = [a, b] \times [c, d]$ and $f \in C^1(R)$, with partial derivatives $\partial_t f$, $\partial_x f$ within $R$ ([[Rectangle-C1-Partial-Derivatives]]).

1. For $t \in [a, b]$ and $x_1, x_2 \in [c, d]$, $y \mapsto \partial_x f(t, y)$ is integrable between $x_1$ and $x_2$ and
$$f(t, x_2) - f(t, x_1) = \int_{x_1}^{x_2} \partial_x f(t, y)\,dy.$$
2. For $t_1, t_2 \in [a, b]$ and $x \in [c, d]$, $s \mapsto \partial_t f(s, x)$ is integrable between $t_1$ and $t_2$ and
$$f(t_2, x) - f(t_1, x) = \int_{t_1}^{t_2} \partial_t f(s, x)\,ds.$$

## Why it matters

The Linking Lemma of the paper recovers the potential from its derivatives and checks the boundary values by integrating along edges, for example $\varphi(t, 1) - \varphi(t, 0) = \int_0^1 \varphi_x(t, y)\,dy$. Integrals are oriented interval integrals, so $x_1 > x_2$ is allowed.

## Proof idea

The slice $y \mapsto f(t, y)$ is continuous on $[c, d]$ and has derivative $\partial_x f(t, y)$ within $[c, d]$ at every point ([[Rectangle-C1-Partial-Derivatives]]), and this derivative is continuous, hence integrable. Apply the fundamental theorem of calculus on the segment between $x_1$ and $x_2$, contained in $[c, d]$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Lemma 2.4 (`Linking Lemma`), `main.tex` lines 544–548 and 598–612.
2. Differences from the paper: used without statement on $[0, T] \times [0, 1]$; the Lean takes any rectangle with $a < b$, $c < d$ and any two points of a segment, and records integrability so that the integral is not a junk value.
3. Vacuity check: $f(t, x) = x$ on $[0, 1]^2$ gives $x_2 - x_1 = \int_{x_1}^{x_2} 1$. The partial derivative is taken within $R$, which is well defined because $a < b$, $c < d$.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectangleCalculus`

**Lean:** `AnalysisBase.Domains.rect_ftc_slice_snd`, in `AnalysisBase.Domains.RectangleCalculus`

```lean
AnalysisBase.Domains.rect_ftc_slice_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d) {f : ℝ × ℝ → ℝ}
  (hf : ContDiffOn ℝ 1 f (Set.Icc a b ×ˢ Set.Icc c d)) {t x₁ x₂ : ℝ} (ht : t ∈ Set.Icc a b)
  (hx₁ : x₁ ∈ Set.Icc c d) (hx₂ : x₂ ∈ Set.Icc c d) :
  IntervalIntegrable (fun y => (fderivWithin ℝ f (Set.Icc a b ×ˢ Set.Icc c d) (t, y)) (0, 1))
      MeasureTheory.volume x₁ x₂ ∧
    f (t, x₂) - f (t, x₁) =
      ∫ (y : ℝ) in x₁..x₂, (fderivWithin ℝ f (Set.Icc a b ×ˢ Set.Icc c d) (t, y)) (0, 1)
```

**Proof record:** [[Rectangle-Slice-FTC.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
