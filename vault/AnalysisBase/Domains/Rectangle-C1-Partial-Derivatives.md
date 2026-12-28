---
type: "theorem"
title: "Partial derivatives of a C¹ function on a closed rectangle"
summary: "A non-degenerate closed rectangle has unique derivatives; for f in C¹ of the rectangle, its partial derivatives within the rectangle are continuous, are the derivatives of its slices within the side intervals, and at interior points are the ordinary partial derivatives."
tags: ["analysis", "calculus", "rectangle"]
aliases: []
lean: ["AnalysisBase.Domains.rect_uniqueDiffOn", "AnalysisBase.Domains.rect_continuousOn_partials", "AnalysisBase.Domains.rect_hasDerivWithinAt_slices", "AnalysisBase.Domains.rect_hasDerivAt_interior"]
challenge: "Challenges.AnalysisBase.Domains.RectangleCalculus"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$ and $R = [a, b] \times [c, d] \subset \mathbb{R}^2$. For $f : \mathbb{R}^2 \to \mathbb{R}$ write $\partial_t f(z)$ and $\partial_x f(z)$ for the derivative of $f$ within $R$ at $z$ applied to $(1, 0)$ and $(0, 1)$.

1. $R$ has unique derivatives: at every point of $R$, the tangent directions to $R$ span $\mathbb{R}^2$, so derivatives within $R$ are unique.
2. If $f \in C^1(R)$, then $\partial_t f$ and $\partial_x f$ are continuous on $R$.
3. If $f \in C^1(R)$ and $(t, x) \in R$, then $s \mapsto f(s, x)$ has derivative $\partial_t f(t, x)$ at $t$ within $[a, b]$, and its derivative within $[a, b]$ equals $\partial_t f(t, x)$; likewise $y \mapsto f(t, y)$ has derivative $\partial_x f(t, x)$ at $x$ within $[c, d]$.
4. If $f \in C^1(R)$ and $(t, x) \in (a, b) \times (c, d)$, then $s \mapsto f(s, x)$ has derivative $\partial_t f(t, x)$ at $t$, and $\partial_t f(t, x) = Df(t, x)(1, 0) = \frac{d}{ds} f(s, x)|_{s = t}$; likewise in the second variable.

## Why it matters

The paper works with $C^1(\bar\Omega)$ and $C^2(\bar\Omega)$ functions on $\bar\Omega = [0, T] \times [0, 1]$ and differentiates them up to the boundary, along boundary edges, and inside. These facts justify identifying the various derivatives, and are used throughout the library's rectangle calculus: [[Rectangle-Slice-FTC]], [[Rectangle-Integration-By-Parts]], [[Rectangle-Parametric-Integrals]].

## Proof idea

$R$ is a product of two closed intervals with nonempty interior, and products of sets with unique derivatives have unique derivatives. Continuity of the partials follows from continuity of `fderivWithin` for a $C^1$ function on a set with unique derivatives. The slice derivative is the composition of $f$ with $s \mapsto (s, x)$, which maps $[a, b]$ into $R$; uniqueness of derivatives within $[a, b]$ identifies `derivWithin`. At an interior point $R$ is a neighbourhood, so the derivative within $R$ is the derivative.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), used throughout Section 2 on $\bar\Omega = [0, T] \times [0, 1]$, in particular in the Linking Lemma (Lemma 2.4, `main.tex` lines 497–551, 554–572 and 605–612), where boundary traces are differentiated along edges.
2. Differences from the paper: the paper uses these facts without stating them. The Lean takes any rectangle with $a < b$, $c < d$ and the convention that $C^1(R)$ is `ContDiffOn ℝ 1` on the closed rectangle, with derivatives within $R$. The strict inequalities are needed: for $a = b$ the derivatives within $R$ are not unique and `fderivWithin` is $0$ by convention, which would make the statements about it vacuous.
3. Vacuity check: $f(t, x) = tx$ on $[0, 1]^2$ satisfies the hypotheses and has $\partial_t f = x$, $\partial_x f = t$; the conclusions identify these with the slice derivatives, including at the corners. No `fderiv` is evaluated at a point where $f$ is not differentiable: item 4 is at interior points only.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectangleCalculus`

**Lean:** `AnalysisBase.Domains.rect_uniqueDiffOn`, in `AnalysisBase.Domains.RectangleCalculus`

```lean
AnalysisBase.Domains.rect_uniqueDiffOn {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
  UniqueDiffOn ℝ (Set.Icc a b ×ˢ Set.Icc c d)
```

**Proof record:** [[Rectangle-C1-Partial-Derivatives.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
