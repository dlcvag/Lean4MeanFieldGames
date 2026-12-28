---
kind: finding
author: antigravity
note: Cylinder-Spatial-Poincare-Wirtinger
lean: AnalysisBase.Sobolev.cylinder_spatial_poincare_wirtinger
challenge: Challenges.AnalysisBase.Sobolev.CylinderPoincare
---

# Excess hypothesis `p ≠ ⊤` in `cylinder_spatial_poincare_wirtinger`

`AnalysisBase.Sobolev.cylinder_spatial_poincare_wirtinger` includes the hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

Both cited sources (Evans 2010 §5.8.1 Theorem 1 and Brezis 2011 Comments on Chapter 9, 3(A)) include $p = \infty$, and the stated inequality
$$
\|f(t, x) - m(t)\|_{L^p(\mu_{d,T})} \le d \sum_{i=1}^d \|g_i\|_{L^p(\mu_{d,T})}
$$
holds verbatim at $p = \infty$: for $d = 0$ both sides vanish, and for $d \ge 1$ on almost every time slice $t \in (0,T)$, $x \mapsto f(t,x)$ has weak derivatives $g_i(t,\cdot) \in L^\infty(\mathbb{T}^d)$, so the torus $L^\infty$ Poincaré–Wirtinger inequality gives $\|f(t,\cdot) - m(t)\|_{L^\infty(\mathbb{T}^d)} \le \sum_{i=1}^d \|g_i(t,\cdot)\|_{L^\infty(\mathbb{T}^d)} \le d \sum_{i=1}^d \|g_i\|_{L^\infty(\mu_{d,T})}$, and taking the essential supremum in $t \in (0,T)$ gives the `eLpNorm ... ⊤` bound.

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the result holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp_top : p ≠ ⊤)` (or proving the $p = \infty$ case as well) resolves this finding.
