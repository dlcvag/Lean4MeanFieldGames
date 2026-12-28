# Fidelity comparison: Wave-Finite-Propagation-One-Dimensional

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

Evans, literature/books/foundations/Evans2010.pdf, §2.4.3, printed pp. 83–84 (PDF 99–100), Theorem 6. For every dimension n, every classical C² solution u of u_tt−Δu=0 on R^n×(0,∞), and every x0∈R^n,t0>0, if u and u_t vanish on B(x0,t0) at time zero then u vanishes in K={(x,t):0≤t≤t0, |x−x0|≤t0−t}. Continuity extends zero data to the closed base. No boundary condition at spatial infinity or compact support is assumed. Any one-dimensional or additional regularity restriction must be disclosed. All cone points, including its tip, are in the conclusion.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| u : ℝ×ℝ→ℝ | ruled | plan.md §7 decision of 22 November 2026: disclosed one-dimensional restriction of Evans; outside-half-space values unrestricted. |
| x₀ : ℝ | source | Arbitrary cone center, specialized to one dimension. |
| t₀ : ℝ | source | Arbitrary cone height. |
| ht₀ : 0<t₀ | source | Positive cone height. |
| hu : ContDiffOn ℝ 2 u (univ×Ici 0) | source | Classical C² solution up to initial time. |
| hpde | source | Homogeneous speed-one wave equation. |
| x in hpde | source | Every real spatial point. |
| t in hpde | source | Every real time. |
| 0<t in hpde | source | PDE is imposed for positive time. |
| hinitial | source | Zero initial displacement on the open base ball. |
| x in hinitial | source | Every initial point. |
| x∈(x₀−t₀,x₀+t₀) in hinitial | source | One-dimensional open ball. |
| hvelocity | source | Zero initial velocity on the same ball. |
| x in hvelocity | source | Every initial point. |
| x∈(x₀−t₀,x₀+t₀) in hvelocity | source | Same open ball. |
| x in the conclusion | source | Every cone spatial coordinate. |
| t in the conclusion | source | Every cone time coordinate. |
| t∈[0,t₀] in the conclusion | source | Closed time interval, including apex. |
| abs(x−x₀)≤t₀−t in the conclusion | source | Closed backwards light cone. |
| u, S, p in waveDx and waveDt | typing | Function, domain and evaluation point for the explicit partial-derivative definitions; no additional premises. |

## Comparison and independent proof

The note and `wave_finite_propagation` at `lean/PDEBase/Hyperbolic/WaveEnergy.lean:525` agree on every quantifier, open initial interval, positive-time PDE and closed-cone conclusion. Both the title and Fidelity disclose n=1. This meets the plan.md §7 restricted-case decision; it does not establish Evans in arbitrary dimension.

A direct independent check uses one-dimensional d’Alembert uniqueness/characteristics: for a point in the open cone, x−t and x+t lie in the initial open interval. The initial position is identically zero there, hence so is its spatial derivative; the initial velocity is zero too. Transport of u_t±u_x along their two characteristics gives zero throughout the open cone, hence u=0. Continuity extends this to the closed sides and apex; it also extends the initial data to the base endpoints. There is no requirement of compact support, negative-time regularity, or a condition at infinity.

Nonvacuity: x₀=0,t₀=1,u=0. Nonzero examples arise from smooth initial data supported outside the base. There are no constants or existential witnesses; the speed is exactly one and the conclusion covers the whole stated cone.

## Definitions, junk values and known traps

Read `lean/PDEBase/Spec/Hyperbolic/Wave.lean`: waveDx(u,S,p)=fderivWithin ℝ u S p (1,0), and waveDt uses (0,1). There are no bundled hypotheses. On a rectangle with a<b,T>0, and on the nonnegative-time half-space, UniqueDiffOn holds, including at the boundary. ContDiffOn ℝ 2 makes the first within-derivative maps continuously differentiable there. Iterating waveDx/waveDt therefore gives the intended second partials, not arbitrary or zero fallback derivatives. Ambient values outside the domain do not affect these derivatives. The hypotheses are readable classical PDE assumptions. No variable division or integral is in either theorem signature, no scalar/vector duality identification occurs, and no compact-support or weak-compactness inference is used. No challenge was requested or used for these declarations.


## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1: unrelated missing notes `Box-C1-Poincare-Wirtinger-Top` and `Interval-C1-Poincare-Top`; five unrelated paper/task status warnings; aggregate notice of 388 upstream declarations without notes. It printed no warning for this statement, including no argument-free `Prop` warning. The project definitions used here were inspected directly. No other auditor’s comparison or seeded-test fixture was read. This is a source/statement audit, not a fresh build or proof-certification claim. Only the requested comparison files were written in the repository.
