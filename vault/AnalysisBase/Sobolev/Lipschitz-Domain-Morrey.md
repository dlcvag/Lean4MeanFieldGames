---
type: "theorem"
title: "Morrey's inequality on a bounded Lipschitz domain"
summary: "For n + 1 < p ≤ ∞ on a bounded open subset of ℝ^{n+1} with Lipschitz boundary, every u ∈ W^{1,p}(Ω) agrees a.e. with a function bounded by C‖u‖ and Hölder continuous of exponent 1 − (n + 1)/p with constant C‖u‖; hence ‖u‖_{L^∞(Ω)} ≤ C‖u‖_{W^{1,p}(Ω)}, which in dimension one holds for every p."
tags: ["analysis", "sobolev-spaces", "sobolev-inequalities", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_holder_ae_eq_value_of_hasLipschitzBoundary", "AnalysisBase.Sobolev.exists_eLpNorm_top_le_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzMorrey"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and $1\le p\le\infty$.

1. If $n+1< p\le\infty$ and $\gamma=1-\frac{n+1}{p}$ (so $\gamma=1$ when $p=\infty$), there is
   $C<\infty$ such that every $u\in W^{1,p}(\Omega)$ agrees almost everywhere in $\Omega$ with a
   function $u^*:\mathbb R^{n+1}\to\mathbb R$ satisfying
   $$|u^*(x)|\le C\|u\|_{W^{1,p}(\Omega)},\qquad
   \lvert u^*(x)-u^*(y)\rvert\le C\|u\|_{W^{1,p}(\Omega)}\,|x-y|^{\gamma}\qquad(x,y\in\mathbb R^{n+1}).$$
2. If $n+1< p\le\infty$, or if $n=0$ and $p$ is arbitrary, there is $C<\infty$ with
   $$\|u\|_{L^\infty(\Omega)}\le C\|u\|_{W^{1,p}(\Omega)}\qquad(u\in W^{1,p}(\Omega)).$$

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

It gives continuous representatives and $L^\infty$ bounds for Sobolev functions above the
dimension, up to the boundary, and is the ingredient for the endpoint $q=\infty$ of the
Poincaré–Sobolev and Ehrling inequalities ([[Lipschitz-Domain-Poincare-Sobolev]],
[[Lipschitz-Domain-Ehrling]]).

## Proof idea

Extend $u$ to $Eu\in W^{1,p}(\mathbb R^{n+1})$ with $\|Eu\|\le\|E\|\,\|u\|$
([[Lipschitz-Domain-Extension]]). For $p<\infty$, Morrey's embedding of $W^{1,p}(\mathbb R^{n+1})$
into the Hölder space $C^{0,\gamma}(\mathbb R^{n+1})$, a bounded linear map, gives the continuous
representative $u^*$ of $Eu$ and both bounds. For $p=\infty$ the local Morrey estimate on the whole
space gives a Lipschitz representative, with constant $C\|\nabla Eu\|_{L^\infty}$, and a
continuous function equal almost everywhere to an $L^\infty$ function is bounded by its $L^\infty$
norm everywhere. Item 2 follows from item 1; for $n=0$ it is the one-dimensional bound
$\|\varphi\|_\infty\le\|\varphi'\|_{L^1}$ for test functions, applied to the extension of $u$ into
$W^{1,1}_0$ of a ball after lowering $p$ to $1$.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.6.2, Theorem 4, p. 280, is Morrey's inequality
for $C^1$ functions on $\mathbb R^n$, $n< p<\infty$, and Theorem 5, p. 283, states item 1 for
bounded $U$ with $C^1$ boundary and $n< p\le\infty$, with the estimate
$\|u^*\|_{C^{0,\gamma}(\bar U)}\le C\|u\|_{W^{1,p}(U)}$; its proof treats $p=\infty$ in one line
("easy to prove directly"). Here the boundary is Lipschitz and the dimension is $n+1$, which only
changes the extension operator used, and the representative is given on all of $\mathbb R^{n+1}$,
which is more than Evans's $\bar U$. Item 2 for $n=0$ and $p\le1$, where $p>n+1$ fails, is not in
Evans's theorem; it is the one-dimensional embedding $W^{1,1}\subseteq L^\infty$. The Hölder
exponent is written in Lean as $(1-(n+1)/p)$ in $[0,\infty]$, truncated to a nonnegative real;
for $p=\infty$ it is $1$ because $1/\infty=0$, not by a default value. The norm on
$W^{1,p}(\Omega)$ is TauCeti's, the $L^p$ norm of $(u,\nabla u)$; the constants depend on
$n$, $p$ and $\Omega$. Morrey's embedding on the whole space and the local Morrey estimate are
TauCeti's `TauCeti.W1p.morreyEmbedding` and `TauCeti.W1p.exists_dist_preciseRepresentative_le`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzMorrey`

**Lean:** `AnalysisBase.Sobolev.exists_holder_ae_eq_value_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzMorrey`

```lean
AnalysisBase.Sobolev.exists_holder_ae_eq_value_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)]
  (hp : ↑(n + 1) < p) :
  ∃ C,
    ∀ (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)),
      ∃ f,
        ↑↑(TauCeti.W1p.value u) =ᵐ[MeasureTheory.volume.restrict ↑Ω] f ∧
          (∀ (x : AnalysisBase.Domains.Ambient (n + 1)), |f x| ≤ ↑C * ‖u‖) ∧
            ∀ (x y : AnalysisBase.Domains.Ambient (n + 1)),
              |f x - f y| ≤ ↑C * ‖u‖ * dist x y ^ ↑(1 - ↑(n + 1) / p).toNNReal
```

**Proof record:** [[Lipschitz-Domain-Morrey.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
