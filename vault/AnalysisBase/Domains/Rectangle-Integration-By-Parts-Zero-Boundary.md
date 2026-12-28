---
type: "theorem"
title: "Integration by parts on a rectangle for functions vanishing on the boundary"
summary: "On a non-degenerate rectangle, if g is C¹ and vanishes on the frontier, the integrations by parts against g have no boundary term, and the integral of g times either partial derivative of g is zero; the frontier of the closed rectangle is the closed rectangle minus the open one."
tags: ["analysis", "integration-by-parts", "rectangle"]
aliases: []
lean: ["AnalysisBase.Domains.rect_frontier_eq", "AnalysisBase.Domains.rect_ibp_weak_zero_boundary_fst", "AnalysisBase.Domains.rect_ibp_weak_zero_boundary_snd", "AnalysisBase.Domains.rect_ibp_zero_boundary_fst", "AnalysisBase.Domains.rect_ibp_zero_boundary_snd", "AnalysisBase.Domains.rect_ibp_self_fst", "AnalysisBase.Domains.rect_ibp_self_snd"]
challenge: "Challenges.AnalysisBase.Domains.RectangleParts"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $R = [a, b] \times [c, d]$ and $\Omega = (a, b) \times (c, d)$.

1. (Frontier.) For all real $a, b, c, d$, the topological frontier of $R$ in $\mathbb{R}^2$ is $R \setminus \Omega$.
2. (Zero boundary.) Let $g \in C^1(R)$ with $g = 0$ on the frontier of $R$. With $G$, $G'$ as in the weak-flux forms of [[Rectangle-Integration-By-Parts]] (continuous $G$ on $R$, integrable interior partial derivative $G'$ in the first, respectively second, variable), $G'g$ and $G\,\partial g$ are integrable on $\Omega$ and
$$\int_\Omega G' g = -\int_\Omega G\,\partial_t g, \qquad\text{respectively}\qquad \int_\Omega G' g = -\int_\Omega G\,\partial_x g.$$
The same holds for $f \in C^1(R)$ in place of $G$ with $G' = \partial_t f$, respectively $\partial_x f$.
3. (Self pairing.) If $g \in C^1(R)$ vanishes on the frontier of $R$, then $g\,\partial_t g$ and $g\,\partial_x g$ are integrable on $\Omega$ and
$$\int_\Omega \partial_t g\; g = 0, \qquad \int_\Omega \partial_x g\; g = 0.$$

Partial derivatives are taken within $R$.

## Why it matters

In the uniqueness proof of Theorem 1.2 of the paper, the test function $\varphi^2 - \varphi^1$ vanishes on $\partial\Omega$, so the integrations by parts have no boundary term, and the term $\int (\varphi^2_x - \varphi^1_x)(\varphi^2 - \varphi^1)$ vanishes ("The third term vanishes upon integration by parts due to the boundary conditions"); that is item 3.

## Proof idea

Item 1: the interior of a product of closed intervals is the product of the open ones, and $R$ is closed. Item 2 follows from [[Rectangle-Integration-By-Parts]], since the boundary points $(a, x)$, $(b, x)$ (or $(t, c)$, $(t, d)$) lie on the frontier when $a < b$ (or $c < d$), so the boundary integrand is zero. Item 3 is item 2 with $f = g$: $\int \partial g\,g = -\int g\,\partial g$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), proof of Theorem 1.2 (`uniq. assoc. prob.`), `main.tex` lines 633–637.
2. Differences from the paper:
   - The paper's boundary condition is $\varphi = \varphi^0$ on $\partial\Omega$ for both solutions, so the difference vanishes on $\partial\Omega$; the Lean states the vanishing on the frontier of the closed rectangle, which is $\partial\Omega$ by item 1.
   - The paper's domain is $(0, T) \times (0, 1)$; here any rectangle with $a < b$, $c < d$. The frontier identity holds for all $a, b, c, d$.
   - Integrability of all integrands is part of the conclusion, so no junk value $0$ enters the identities.
3. Vacuity check: $g(t, x) = \sin(\pi t)\sin(\pi x)$ on $[0, 1]^2$ is $C^1$ and vanishes on the frontier, and item 2 with $f = t$ gives $\int g = -\int t\,\partial_t g$, a nontrivial identity. Item 3 is not trivial either: it fails without the boundary condition (for $g = t$ on $[0, 1]^2$, $\int \partial_t g\,g = 1/2$).
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectangleParts`

**Lean:** `AnalysisBase.Domains.rect_frontier_eq`, in `AnalysisBase.Domains.RectangleParts`

```lean
AnalysisBase.Domains.rect_frontier_eq (a b c d : ℝ) :
  frontier (Set.Icc a b ×ˢ Set.Icc c d) = Set.Icc a b ×ˢ Set.Icc c d \ Set.Ioo a b ×ˢ Set.Ioo c d
```

**Proof record:** [[Rectangle-Integration-By-Parts-Zero-Boundary.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
