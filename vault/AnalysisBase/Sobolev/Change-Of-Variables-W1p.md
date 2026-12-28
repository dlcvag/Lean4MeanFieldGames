---
type: "theorem"
title: "Change of variables in $W^{1,p}$"
summary: "If H is a C¹ bijection of Ω' onto Ω with C¹ inverse and bounded derivatives, then u∘H is in W^{1,p}(Ω') for u in W^{1,p}(Ω), 1 ≤ p ≤ ∞, with the chain-rule formula for its gradient."
tags: ["analysis", "sobolev-spaces", "change-of-variables"]
aliases: ["Proposition 9.6 of Brezis"]
lean: ["AnalysisBase.Sobolev.w1p_exists_comp_c1Diffeo"]
challenge: "Challenges.AnalysisBase.Sobolev.BrezisSobolevCalculus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $U$ and $V$ be open subsets of a finite-dimensional real inner product space $E$ with an additive
Haar measure $\mu$, $1\le p\le\infty$. Let $\Psi:U\to V$ be a bijection of class $C^1$ whose inverse
$g:V\to U$ is of class $C^1$, with $\|D\Psi(x)\|\le M$ on $U$ and $\|Dg(y)\|\le K$ on $V$.
For every $u\in W^{1,p}(V)$ ([[Sobolev-Spaces-Open-Sets]]) there is $w\in W^{1,p}(U)$ with
$$w=u\circ\Psi,\qquad \nabla w=(D\Psi)^{T}\,(\nabla u\circ\Psi)\qquad\text{almost everywhere in }U,$$
that is, $u\circ\Psi\in W^{1,p}(U)$ and
$\partial_{y_j}(u\circ\Psi)=\sum_i(\partial_{x_i}u)\circ\Psi\ \partial_{y_j}\Psi_i$.

## Why it matters

It allows flattening a boundary by a local chart, which is how Brezis proves the extension theorem
(Theorem 9.7), the density theorem and the characterization of $W^{1,p}_0$; and it transports
Sobolev inequalities and the Dirichlet form from one domain to another.

## Proof idea

Brezis approximates $u$ by smooth functions in $W^{1,p}_{\rm loc}$ (Theorem 9.2), applies the
classical chain rule and the change of variables in the integral, and passes to the limit; for
$p=\infty$ he argues on a neighbourhood of the support of the test function. The library proves the
weak-derivative statement for `MemW1pOn` (`MemW1pOn.comp_c1Diffeo`, with the norm estimates
$\|f\circ\Psi\|_p\le c^{-1/p}\|f\|_p$ from the change of variables, where $c$ bounds $|\det D\Psi|$
from below). The lower bound is obtained here from the bound $K$ on the inverse: since
$Dg(\Psi x)D\Psi(x)=I$, $|\det D\Psi(x)|\ge\|Dg\|^{-N}$ (Hadamard-type bound
$|\det A|\le\|A\|^N$). The result is carried to `W1p` by the bridge
(`OpenWeak.exists_w1p_of_memW1pOn`). For $p<\infty$ TauCeti has the theorem for `W1p.compL`.

## Fidelity

Source: Brezis (2011), Section 9.1, Proposition 9.6, printed pp. 270–271. Differences:

- **Setting.** $E$ is any finite-dimensional real inner product space with any Haar measure.
- **Hypotheses.** Brezis: $H:\Omega'\to\Omega$ a bijection with $H\in C^1(\Omega')$, $H^{-1}\in C^1(\Omega)$, and $\mathrm{Jac}\,H\in
  L^\infty(\Omega')$, $\mathrm{Jac}\,H^{-1}\in L^\infty(\Omega)$. Lean takes $\Psi=H$ on
  $U=\Omega'$ and the inverse $g=H^{-1}$ on $V=\Omega$ as functions on $E$ (their values outside
  $U$, $V$ are irrelevant), with `ContDiffOn ℝ 1`, the two inverse identities and the mapping
  properties. The bounds are `‖fderiv ℝ Ψ x‖ ≤ M` and `‖fderiv ℝ g y‖ ≤ K`, the operator-norm form of
  $\mathrm{Jac}\in L^\infty$; for a continuous derivative on an open set the essential supremum equals
  the supremum, so nothing is lost.
- **Gradient formula.** Brezis writes the partial derivatives; Lean writes the gradient as
  $(D\Psi)^{T}(\nabla u\circ\Psi)$, the Hilbert adjoint, which has components
  $\sum_i(\partial_iu\circ\Psi)\,\partial_j\Psi_i$.
- **Form.** As in [[Chain-Rule-W1p]], $u\circ\Psi\in W^{1,p}(U)$ is stated as the existence of
  $w\in W^{1,p}(U)$ with the given value and gradient almost everywhere.

**Junk values and vacuity.** All derivatives are of $C^1$ functions on open sets (`fderiv` is the
true derivative there). $\Psi$ and $g$ are only constrained on $U$ and $V$. The hypotheses are
satisfiable (the identity, a translation, a dilation).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BrezisSobolevCalculus`

**Lean:** `AnalysisBase.Sobolev.w1p_exists_comp_c1Diffeo`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

```lean
AnalysisBase.Sobolev.w1p_exists_comp_c1Diffeo.{u_1} {E : Type u_1} [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure] {U V : TopologicalSpace.Opens E}
  {p : ENNReal} [Fact (1 ≤ p)] {Ψ g : E → E} (hΨ : ContDiffOn ℝ 1 Ψ ↑U) (hg : ContDiffOn ℝ 1 g ↑V)
  (hgΨ : ∀ x ∈ ↑U, g (Ψ x) = x) (hΨg : ∀ y ∈ ↑V, Ψ (g y) = y) (hΨmaps : ∀ x ∈ ↑U, Ψ x ∈ ↑V)
  (hgmaps : ∀ y ∈ ↑V, g y ∈ ↑U) {M K : NNReal} (hM : ∀ x ∈ ↑U, ‖fderiv ℝ Ψ x‖ ≤ ↑M)
  (hK : ∀ y ∈ ↑V, ‖fderiv ℝ g y‖ ≤ ↑K) (u : ↥(AnalysisBase.Sobolev.W1p mu V p)) :
  ∃ w,
    (↑↑(TauCeti.W1p.value w) =ᵐ[mu.restrict ↑U] fun x => ↑↑(TauCeti.W1p.value u) (Ψ x)) ∧
      ↑↑(TauCeti.W1p.gradient w) =ᵐ[mu.restrict ↑U] fun x =>
        (ContinuousLinearMap.adjoint (fderiv ℝ Ψ x)) (↑↑(TauCeti.W1p.gradient u) (Ψ x))
```

**Proof record:** [[Change-Of-Variables-W1p.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
