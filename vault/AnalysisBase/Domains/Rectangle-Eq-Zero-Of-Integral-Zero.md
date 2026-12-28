---
type: "theorem"
title: "A nonnegative continuous function with zero integral on a rectangle vanishes"
summary: "If f is continuous and nonnegative on a non-degenerate closed rectangle and its integral over the open rectangle is zero, then f is zero on the whole closed rectangle."
tags: ["analysis", "integration", "rectangle"]
aliases: []
lean: ["AnalysisBase.Domains.rect_eq_zero_of_integral_eq_zero"]
challenge: "Challenges.AnalysisBase.Domains.RectangleParts"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, and let $f : \mathbb{R}^2 \to \mathbb{R}$ be continuous and nonnegative on $R = [a, b] \times [c, d]$. If $\int_{(a, b) \times (c, d)} f = 0$, then $f(z) = 0$ for every $z \in R$.

## Why it matters

In the uniqueness proof of Theorem 1.2 of the paper, the integrand is a sum of two nonnegative terms whose integral is $0$; this result concludes that both vanish everywhere, which leads to $v^1 = v^2$ ([[Perspective-Gradient-Monotone]]).

## Proof idea

$f$ is continuous on the compact $R$, so integrable on the open rectangle, and its integral being zero with $f \ge 0$ gives $f = 0$ almost everywhere there. A point of the open rectangle where $f > 0$ has a neighbourhood of positive measure where $f > 0$, a contradiction, so $f = 0$ on the open rectangle; by continuity, also on its closure $R$ (nonempty interior since $a < b$, $c < d$).

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), proof of Theorem 1.2 (`uniq. assoc. prob.`), `main.tex` lines 645–650 ("both terms in the integrand must be identically zero").
2. Differences from the paper: the paper uses the fact without stating it, on $\Omega = (0, T) \times (0, 1)$. The Lean is for any rectangle with $a < b$, $c < d$; the strict inequalities are needed (for $a = b$ the open rectangle is empty and $f = 1$ is a counterexample). Integrability is not assumed: it follows from continuity on $R$, so the hypothesis $\int f = 0$ is not a junk value.
3. Vacuity check: $f = 0$ satisfies the hypotheses; $f = 1$ does not (its integral is $(b - a)(d - c) > 0$), so the hypothesis carries content.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectangleParts`

**Lean:** `AnalysisBase.Domains.rect_eq_zero_of_integral_eq_zero`, in `AnalysisBase.Domains.RectangleParts`

```lean
AnalysisBase.Domains.rect_eq_zero_of_integral_eq_zero {a b c d : ℝ} (hab : a < b) (hcd : c < d)
  {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c d))
  (hf_nonneg : ∀ z ∈ Set.Icc a b ×ˢ Set.Icc c d, 0 ≤ f z)
  (hf_int : ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z = 0) (z : ℝ × ℝ) :
  z ∈ Set.Icc a b ×ˢ Set.Icc c d → f z = 0
```

**Proof record:** [[Rectangle-Eq-Zero-Of-Integral-Zero.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
