---
type: "theorem"
title: "Second partial derivatives on a closed rectangle"
summary: "On a non-degenerate closed rectangle, a C² function has C¹ partial derivatives within the rectangle and equal mixed partials at every point of the closed rectangle; conversely a C¹ function whose two partial derivatives are C¹ is C²."
tags: ["analysis", "calculus", "rectangle"]
aliases: []
lean: ["AnalysisBase.Domains.rect_contDiffOn_partials", "AnalysisBase.Domains.rect_mixed_partials_symm", "AnalysisBase.Domains.rect_contDiffOn_two_of_partials"]
challenge: "Challenges.AnalysisBase.Domains.RectangleCalculus"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $R = [a, b] \times [c, d]$, and write $\partial_t f$, $\partial_x f$ for the partial derivatives within $R$ as in [[Rectangle-C1-Partial-Derivatives]].

1. If $f \in C^2(R)$, then $\partial_t f$ and $\partial_x f$ are in $C^1(R)$.
2. If $f \in C^2(R)$, then $\partial_x(\partial_t f)(z) = \partial_t(\partial_x f)(z)$ for every $z \in R$, the outer derivatives also taken within $R$.
3. If $f \in C^1(R)$ and $\partial_t f, \partial_x f \in C^1(R)$, then $f \in C^2(R)$.

## Why it matters

The Linking Lemma of the paper passes between a potential $\varphi \in C^2(\bar\Omega)$ and the pair $(m, \ldots) = (\varphi_x, -\varphi_t)$, which requires equality of mixed partials up to the boundary (item 2) and, in the converse direction, recovering $C^2$ regularity of a potential from its $C^1$ partial derivatives (item 3); see [[Rectangle-Potential]].

## Proof idea

Item 1: the derivative within $R$ of a $C^2$ function is $C^1$ as a map into continuous linear maps, and evaluation at a fixed vector is linear. Item 2: at interior points this is the symmetry of the second derivative; at boundary points, both sides are continuous on $R$ (item 1) and agree on the dense interior. Item 3: the derivative within $R$ is $\partial_t f \cdot \mathrm{fst} + \partial_x f \cdot \mathrm{snd}$, which is $C^1$, so $f$ is $C^2$ by the characterization of $C^{n+1}$ on sets with unique derivatives.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Lemma 2.4 (`Linking Lemma`), `main.tex` lines 497–507, 528–551 and 598–601, where $\varphi \in C^2(\bar\Omega)$ and $\varphi_{xt} = \varphi_{tx}$ are used.
2. Differences from the paper: the paper uses these facts without statement, on $[0, T] \times [0, 1]$. The Lean takes any rectangle with $a < b$, $c < d$, with $C^k(R)$ meaning `ContDiffOn ℝ k` on the closed rectangle and derivatives within $R$. Item 2 holds at every point of the closed rectangle, boundary included.
3. Vacuity check: $f(t, x) = t^2 x$ on $[0, 1]^2$ is $C^2$, with $\partial_x\partial_t f = 2t = \partial_t\partial_x f$, nonzero. The strict inequalities make derivatives within $R$ unique, so `fderivWithin` is not a junk value.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectangleCalculus`

**Lean:** `AnalysisBase.Domains.rect_contDiffOn_partials`, in `AnalysisBase.Domains.RectangleCalculus`

```lean
AnalysisBase.Domains.rect_contDiffOn_partials {a b c d : ℝ} (hab : a < b) (hcd : c < d)
  {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b ×ˢ Set.Icc c d)) :
  ContDiffOn ℝ 1 (fun z => (fderivWithin ℝ f (Set.Icc a b ×ˢ Set.Icc c d) z) (1, 0))
      (Set.Icc a b ×ˢ Set.Icc c d) ∧
    ContDiffOn ℝ 1 (fun z => (fderivWithin ℝ f (Set.Icc a b ×ˢ Set.Icc c d) z) (0, 1))
      (Set.Icc a b ×ˢ Set.Icc c d)
```

**Proof record:** [[Rectangle-C2-Partial-Derivatives.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
