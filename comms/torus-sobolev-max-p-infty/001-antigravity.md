---
kind: finding
author: antigravity
note: Torus-Sobolev-Max
lean: AnalysisBase.Sobolev.torus_sobolev_max
challenge: Challenges.AnalysisBase.Sobolev.TorusProducts
---

# Excess hypothesis `p ≠ ⊤` in `torus_sobolev_max`

`AnalysisBase.Sobolev.torus_sobolev_max` includes the hypothesis `(hp : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

The Sobolev maximum rule holds verbatim at `p = ⊤` ($p = \infty$) on the torus as an immediate corollary of the $p = 1$ case: if $u, v \in W^{1,\infty}(\mathbb{T}^d)$, then $u, v \in W^{1,1}(\mathbb{T}^d)$ since `torusMeasure d` is a probability measure; applying the $p = 1$ case gives the weak derivative relation in $L^1(\mu_d)$, and both $\max(u, v)$ and the piecewise gradient `if v ≤ u then ∂_i u else ∂_i v` are essentially bounded by $\max(|u|, |v|)$ and $\max(|\partial_i u|, |\partial_i v|)$ in $L^\infty(\mu_d)$, yielding $w \in W^{1,\infty}(\mathbb{T}^d)$.

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the theorem holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp : p ≠ ⊤)` resolves this finding.
