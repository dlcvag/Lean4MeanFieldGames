---
type: "theorem"
title: "The trace theorem on Lipschitz domains"
summary: "On a bounded open set with Lipschitz boundary, for 1 ≤ p < ∞, there is a unique bounded linear trace operator W^{1,p}(Ω) → Lᵖ(∂Ω, H^n) giving the boundary values of functions continuous up to the boundary."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_isBoundaryTrace", "AnalysisBase.Sobolev.IsBoundaryTrace.unique"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["evansPartialDifferentialEquations2010", "evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and $1\le p<\infty$. There is a continuous linear operator
$T:W^{1,p}(\Omega)\to L^p(\partial\Omega,\mathcal H^n)$ such that $Tu=f$ on $\partial\Omega$
whenever $u$ agrees almost everywhere in $\Omega$ with a function $f$ continuous on
$\overline\Omega$, and there is only one such operator. In particular
$\|Tu\|_{L^p(\partial\Omega)}\le C\|u\|_{W^{1,p}(\Omega)}$ with $C$ independent of $u$.

The endpoint $p=\infty$ holds too, with a different proof, and is stated separately in
[[Lipschitz-Domain-Trace-Top]].

Trace operators are defined in [[Boundary-Trace-Definitions]], and the Sobolev spaces are
those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

Boundary values of Sobolev functions are defined through $T$: Dirichlet conditions
([[Lipschitz-Domain-Zero-Trace]]), truncations at the boundary
([[Lipschitz-Domain-Trace-Composition]]), and boundary inequalities
([[Lipschitz-Domain-Trace-Boundary-Inequality]]).

## Proof idea

1. *The trace inequality for $C^1$ functions* (Evans, §5.5, Theorem 1, Steps 1–3). In a chart where
   $\Omega$ lies above the graph of a Lipschitz $\varphi$, along each vertical line
   $|F(\varphi(y),y)|^p\le 2^{p-1}\int_{\varphi(y)}^{\varphi(y)+1}(|F|^p+|\partial_tF|^p)\,dt$;
   integrating in $y$, the right side is at most $2^{p-1}\int_\Omega(|F|^p+|DF|^p)$, while the
   Hausdorff measure on the graph is at most a constant times Lebesgue measure in $y$
   ([[Lipschitz-Domain-Surface-Measure-Finite]]). A partition of the boundary into finitely many
   charts with smooth cut-offs gives $\int_{\partial\Omega}|F|^p\,d\mathcal H^n\le
   C\int_\Omega(|F|^p+|DF|^p)$.
2. *Extension* (Step 4). Restrictions of smooth compactly supported functions are dense
   ([[Lipschitz-Domain-Density]]), so restriction to $\partial\Omega$ extends to $T$.
3. *Continuous functions.* For every $u$ and every chart,
   $\int_{S_h}|u(w)-Tu(\text{base }w)|\,dw\le h\int_{S_h}|\nabla u|$, where $S_h$ is the strip of
   height $h$ above the graph and base $w$ the boundary point below $w$: this is the fundamental
   theorem of calculus on vertical lines for smooth functions, and passes to $u$ by density. Since
   $\int_{S_h}|\nabla u|\to0$, the averages of $u$ over the segments of length $h$ above the
   boundary converge to $Tu$ in $L^1$; for $u=f$ continuous they converge to $f$.
4. *Uniqueness*: two trace operators agree on the dense smooth functions.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1, p. 272, assumes $\partial U$ of
class $C^1$ and proves (i) by approximations converging uniformly on $\overline U$ as well; Evans and
Gariepy, §4.3, Theorem 4.6(i), pp. 156–158, assume $\partial U$ Lipschitz and prove the $C^1$
inequality with the Gauss–Green formula. Step 1 here is Evans's computation along the normal lines
of the flattening $x_n\mapsto x_n-\gamma(x')$, read before flattening; Step 3 replaces the uniform
approximation, which is not available here, by the vertical averages; this deviation from the
source's proof was approved by the owner on 2026-11-26. The ambient dimension is
$n+1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.exists_isBoundaryTrace`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.exists_isBoundaryTrace {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
  ∃ T, AnalysisBase.Sobolev.IsBoundaryTrace Ω p T
```

**Proof record:** [[Lipschitz-Domain-Trace.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
