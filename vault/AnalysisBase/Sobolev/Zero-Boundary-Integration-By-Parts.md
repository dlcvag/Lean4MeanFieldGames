---
type: "theorem"
title: "Integration by parts with zero boundary values"
summary: "For v ∈ W^{1,1}_0(Ω) and bounded Lipschitz g, ∫ v ∂_e g = −∫ (∂_e v) g on any open Ω; the same for v continuous on the closure and zero on ∂Ω; and ∫|∇u|² = −∫ u Δu on W^{2,2}(Ω) ∩ W^{1,2}_0(Ω)."
tags: ["analysis", "sobolev-spaces", "integration-by-parts", "boundary-values", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule", "AnalysisBase.Sobolev.integral_value_mul_lineDeriv_eq_neg_of_continuousOn_closure", "AnalysisBase.Sobolev.integral_norm_gradient_sq_eq_neg_integral_value_mul_laplacian"]
challenge: "Challenges.AnalysisBase.Sobolev.ZeroBoundaryParts"
task: "SOBOLEV-ZERO-BOUNDARY-PARTS"
sources: ["evansPartialDifferentialEquations2010", "GilTru"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space with an additive Haar measure $\mu$ and
$\Omega\subseteq E$ open; no boundary regularity is assumed. Let $e\in E$, and let
$g:E\to\mathbb R$ be Lipschitz and bounded, with directional derivative $\partial_eg$ (which exists
almost everywhere and is taken to be $0$ elsewhere).

1. If $v\in W^{1,1}_0(\Omega)$, then
   $\displaystyle\int_\Omega v\,\partial_eg\,d\mu=-\int_\Omega\langle\nabla v,e\rangle\,g\,d\mu$.
2. The same holds if $\Omega$ is bounded and $v\in W^{1,1}(\Omega)$ agrees almost everywhere with
   a function continuous on $\overline\Omega$ and zero on $\partial\Omega$.
3. If $u\in W^{2,2}(\Omega)$ and $u\in W^{1,2}_0(\Omega)$, then
   $\displaystyle\int_\Omega|\nabla u|^2\,d\mu=-\int_\Omega u\,\Delta u\,d\mu$, where $\Delta u$ is
   the trace of the weak Hessian.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

These are the integrations by parts behind the second-derivative estimates of elliptic regularity,
for instance in Ladyzhenskaya and Ural'tseva, *Linear and Quasilinear Elliptic Equations* (1968),
Chapter 2: the boundary term vanishes because of the boundary values, so no Gauss–Green theorem on
$\partial\Omega$ and no surface measure is needed.

## Proof idea

For a smooth $\varphi$ with compact support in $\Omega$, item 1 is integration by parts on the
whole space for a Lipschitz function (Mathlib's `integral_lineDeriv_mul_eq`). Both sides are
continuous in $v$ for the $W^{1,1}$ norm, because $g$ and $\partial_eg$ are bounded, so the identity
passes to the closure $W^{1,1}_0(\Omega)$. Item 2 reduces to item 1, since such a $v$ lies in
$W^{1,1}_0(\Omega)$. For item 3, the weak Hessian gives
$\int\langle\nabla\varphi,\nabla u\rangle=-\int\varphi\,\Delta u$ for test functions $\varphi$; take
$\varphi\to u$ in $W^{1,2}$ and use that $\nabla u$ and $\Delta u$ are in $L^2$.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2, Theorem 2, p. 712, is integration
by parts for $C^1(\overline U)$ functions on a $C^1$ domain, with a boundary term. Here the boundary
term is absent and replaced by the boundary condition, which is why no regularity of $\Omega$ is
needed. Item 3 is the identity used for $W^{2,2}\cap W^{1,2}_0$ functions in Gilbarg and Trudinger,
*Elliptic Partial Differential Equations of Second Order*, 2nd ed., Chapter 8; the precise place in
Ladyzhenskaya and Ural'tseva, Chapter 2, (2.4), has not been checked, since that book is not in
`literature/`. In item 2, "continuous on $\overline\Omega$" is used rather than
$C(\overline\Omega)$ membership of a representative, and $v$ is in $W^{1,1}$, as in Ladyzhenskaya
and Ural'tseva's Lemma 4.5; the Lipschitz function $g$ stands for the bounded vector field there.
Mathlib's `lineDeriv` is $0$ where the limit does not exist, which happens only on a null set for
Lipschitz $g$, so the integrals are not affected by that convention.

The setting, any finite-dimensional real inner product space $E$ with any additive Haar measure
$\mu$ in place of $\mathbb R^n$ with Lebesgue measure, is the generalization the owner allowed on 25
November 2026 for the Sobolev spaces reached through the TauCeti interface, recorded in
`docs/SPEC_CHANGES.md` under "owner ruling on the setting of the TauCeti Sobolev spaces". Such an
$E$ is $\mathbb R^n$ with some inner product, and $\mu$ is a constant multiple of Lebesgue measure,
so nothing mathematical changes.

This note is a project lemma: no source in `literature/` prints items 1 and 2 in this form, and the
places in Ladyzhenskaya and Ural'tseva named above have not been checked. Item 3 is derived from the
definition of the weak Hessian, as in the proof idea, and is not quoted from a numbered result
either.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.ZeroBoundaryParts`

**Lean:** `AnalysisBase.Sobolev.integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule`, in `AnalysisBase.Sobolev.ZeroBoundaryParts`

```lean
AnalysisBase.Sobolev.integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule.{u_1} {E : Type u_1}
  [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure]
  {Omega : TopologicalSpace.Opens E} {v : ↥(AnalysisBase.Sobolev.W1p mu Omega 1)}
  (hv : v ∈ AnalysisBase.Sobolev.w1p0Submodule mu Omega 1) {g : E → ℝ} {K : NNReal}
  (hg : LipschitzWith K g) {M : ℝ} (hgM : ∀ (x : E), |g x| ≤ M) (e : E) :
  ∫ (x : E) in ↑Omega, ↑↑(TauCeti.W1p.value v) x * lineDeriv ℝ g x e ∂mu =
    -∫ (x : E) in ↑Omega, inner ℝ (↑↑(TauCeti.W1p.gradient v) x) e * g x ∂mu
```

**Proof record:** [[Zero-Boundary-Integration-By-Parts.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
