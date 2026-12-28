# Fidelity comparison (codex, 2026-11-24)

## Source premises recorded before opening the note or Lean

Source: Evans, *Partial Differential Equations*, second edition (2010), `literature/books/foundations/Evans2010.pdf`. The PDF text was normalized from full-width characters, and the theorem page was also rendered and visually read.

Section 2.3.1(b), Theorem 1, printed pp. 47-48 (PDF pp. 63-64): for EVERY dimension n and every continuous bounded real-valued g on R^n, define u(x,t)=integral_R^n (4 pi t)^(-n/2) exp(-|x-y|²/(4t)) g(y)dy for t>0. Then u is C-infinity on R^n×(0,infinity), solves ut-Delta u=0 there, and for EVERY x0, u(x,t)->g(x0) JOINTLY as (x,t)->(x0,0) with t>0. The integral is genuinely absolutely convergent by boundedness of g and unit mass of the positive heat kernel. Bounds may depend on g, dimension, positive lower time bounds and derivative orders; no extra hypotheses on derivatives of g are imposed. No values at t<=0 are claimed.

## Binder and hypothesis classification

The same n, g, hg and hgb rows apply separately to each of the five declarations. There is no project-defined structure/bundle in their signatures; the two concrete definitions are expanded below.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | ruled | The source Euclidean dimension, with the disclosed n=0 endpoint; plan.md section 14 permits concrete Euclidean settings. Singleton proof below. |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source | Arbitrary real initial datum. |
| `hg : Continuous g` | source | g in C(R^n). |
| `hgb : MemLp g ⊤ volume` | source | g in L-infinity(R^n); combined with continuity this gives a pointwise bound. |
| `x in heatCauchy_integrable` | source | Every spatial evaluation point. |
| `t in heatCauchy_integrable` | source | Every evaluation time. |
| `ht : 0 < t in heatCauchy_integrable` | source | Positive time is essential. |
| `x in heatCauchy_heat_eq` | source | Every spatial PDE point. |
| `t in heatCauchy_heat_eq` | source | Every PDE time. |
| `ht : 0 < t in heatCauchy_heat_eq` | source | Heat equation only claimed at positive times. |
| `x₀ in heatCauchy_tendsto` | source | Every initial spatial point. |
| `aggregate integrability: x` | source | Every spatial point, same quantifier as the individual theorem. |
| `aggregate integrability: t` | source | Every time. |
| `aggregate integrability: 0 < t` | source | Positive-time restriction. |
| `aggregate PDE: x` | source | Every spatial point. |
| `aggregate PDE: t` | source | Every time. |
| `aggregate PDE: 0 < t` | source | Positive-time restriction. |
| `aggregate initial limit: x₀` | source | Every initial point, with joint space-time convergence. |
| `kernel n,x,t` | source | Dimension, displacement and positive time in Evans formula (9). |
| `convolution g,x,t` | source | Initial datum, evaluation point and time in formula (9). |
| `integration variable y` | source | All of R^n under Lebesgue measure. |
| `smoothness/limit point p = (x,t)` | typing | Coordinates of the joint space-time map. |
| `Laplacian sum index i : Fin n` | typing | The n orthonormal coordinate directions. |
| `time derivative variable s` | typing | Dummy real coordinate of the time slice. |
| `space derivative variable y` | typing | Dummy Euclidean coordinate of the spatial slice. |

## Source against note and note against Lean

The bibliography key `evansPartialDifferentialEquations2010` names the second edition actually present in literature. The source theorem is on printed p. 47, with the proof continuing on p. 48. The note faithfully states continuous essentially bounded initial data, full positive-time smoothness, the classical heat equation and the JOINT approach to (x0,0). The explicit integrability clause adds a genuine property implicit in Evans's convolution, not an extra premise.

All five requested declarations were read in `lean/PDEBase/Parabolic/HeatCauchy.lean`: lines 822, 835, 854, 1040 and 1226. `heatCauchy_contDiffOn` uses order top in N-infinity on the open positive-time set; `heatCauchy_heat_eq` sums the diagonal second Frechet derivatives over the standard orthonormal Euclidean basis; `heatCauchy_tendsto` uses the within-neighborhood filter of the positive-time half-space at (x0,0). It is not merely a fixed-space vertical limit. The final theorem is the conjunction of the four component conclusions, with exactly the same premises.

The note describes the n=0 endpoint. Independent proof for that endpoint: R^0 is a singleton with Lebesgue volume one; the norm is zero, the kernel is 1 for t>0, the convolution is the constant g, the empty Laplacian sum is zero, and the joint initial limit is immediate. This concrete extension is harmless and justified, rather than a default dimension or integral trick. For n>=1 the independent proof is Evans's Gaussian argument: bound g pointwise using continuity and its essential bound; use integrable polynomial-Gaussian dominators on positive-time neighborhoods for every derivative; pass ut-Delta under the integral; split the approximate-identity integral into a small ball and a Gaussian tail for the joint limit. No chosen solution or estimate constant depends on evaluation tests; u is explicitly determined by g and n.

## Definitions and junk-value checks

Actual definitions reside in `lean/PDEBase/Spec/Parabolic/Heat.lean`, imported by the implementation. **Body:** PASS; heatKernel is (4*pi*t)^(-n/2) exp(-norm(x)^2/(4*t)), and heatCauchy is its convolution with g. **Carrier/type:** PASS; EuclideanSpace over Fin n carries the Euclidean norm and standard volume, not a sup-norm Gaussian. **Representative independence:** PASS on the stated domain; continuous representatives are fixed pointwise, and changing g on a null set leaves every genuine convolution unchanged (two continuous a.e.-equal data are equal). **Characterization:** PASS; this is the explicit source formula, and the theorem proves all source properties. **Arbitrary choice:** PASS; neither definition uses Classical.choose or an arbitrary fallback on the positive-time admissible domain.

Since t>0, 4*pi*t>0, so neither the quotient in the exponential nor the real power has a zero-base ambiguity. `heatCauchy_integrable` proves absolute integrability of the actual integrand. Smoothness on the OPEN positive-time set ensures all displayed deriv/fderiv values in the PDE are true classical derivatives, not defaults. The initial approach filter is nontrivial: (x0,1/k) approaches (x0,0) through positive times. No value of heatCauchy at t=0 or t<0 is claimed. Zero or constant continuous g witnesses nonvacuity; the Gaussian itself is another nontrivial admissible datum. No vector-target, weak L1 compactness, scalar L-infinity-dual, or compact-support trap applies.

The note's final explanation of why no challenge is attached is stale: heatKernel and heatCauchy were moved to Spec, as recorded in docs/SPEC_CHANGES.md. That does not change the reviewed signatures or source meaning. This audit is about statements and does not assert a newly run build or challenge check.

## Mechanical warnings

The parent agent's read-only coherence run reported no warning for this note or these declarations, including no argument-free Prop warning. The two definitions contain no unproved-theorem-shaped premise. No other-system comparison or fixture was read.

Verdict: PASS — all four source conclusions, their exact positive-time domain and joint initial limit are present with the source premises; the extra integrability clause and disclosed zero-dimensional case are justified.
