---
kind: finding
author: antigravity
note: Torus-Sobolev-Bounded-Product
lean: AnalysisBase.Sobolev.torus_sobolev_bounded_product
challenge: Challenges.AnalysisBase.Sobolev.TorusProducts
---

# Excess hypothesis `p ≠ ⊤` in `torus_sobolev_bounded_product`

`AnalysisBase.Sobolev.torus_sobolev_bounded_product` includes the hypothesis `(hp : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

Brezis (2011), Proposition 9.4 explicitly includes $p = \infty$, and the formal statement holds verbatim at `p = ⊤` ($p = \infty$) on the torus as an immediate corollary of the $p = 1$ case: if $u, v \in W^{1,\infty}(\mathbb{T}^d)$, then $u, v \in W^{1,1}(\mathbb{T}^d) \cap L^\infty(\mathbb{T}^d)$ since `torusMeasure d` is a probability measure; applying the $p = 1$ case gives the weak derivative relation $\partial_i(uv) = u \partial_i v + v \partial_i u$ in $L^1(\mu_d)$, and since $u, v, \partial_i u, \partial_i v \in L^\infty(\mu_d)$, both $uv$ and $u \partial_i v + v \partial_i u$ belong to $L^\infty(\mu_d)$, yielding $w \in W^{1,\infty}(\mathbb{T}^d)$.

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the theorem holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp : p ≠ ⊤)` resolves this finding.
