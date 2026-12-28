---
type: "theorem"
title: "Coordinate Riesz representation"
summary: "A continuous functional on Euclidean-valued continuous functions has unique signed coordinate measures."
tags: ["analysis", "functional-analysis", "measure-theory"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.coordinate_riesz_representation"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SignedRiesz"
task: "COORDINATE-RIESZ-REPRESENTATION"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $K$ be a compact metric space equipped with its Borel $\sigma$-algebra, and let
$n\in\mathbb N$. Equip $C(K,\mathbb R^n)$ with the uniform norm induced by the Euclidean norm.
Every continuous real linear functional $\ell$ on this space has a unique tuple
$(\nu_1,\ldots,\nu_n)$ of finite signed Borel measures such that
$$\ell(u)=\sum_{i=1}^n\int_K u_i\,d\nu_i
\qquad\text{for every }u\in C(K,\mathbb R^n).$$
The assertion includes $n=0$ and empty $K$.

## Why it matters

This is the coordinate measure representation used in Gomes–Ricciardi's continuous
dual. [[Coordinate-Signed-Integral-Exists]] gives the converse construction.

## Proof idea

Apply [[Signed-Riesz-Representation]] to the functional obtained by inserting a scalar
continuous function into each Euclidean coordinate. Expand every vector-valued continuous
function as the finite sum of its coordinate insertions. Scalar uniqueness, tested on each
insertion, proves uniqueness of the tuple.

## Fidelity

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Theorem 4.31, printed p. 116, with the Radon-measure discussion on pp. 115–116
(`brezisFunctionalAnalysisSobolev2010`). The compact metric formulation is the extension
specified in group G7, source B6, of `GR_VARIATIONAL_PLAN.md`; the finite-coordinate results
are an assembly of the scalar theorem. Application: Gomes–Ricciardi,
`final_version.tex`, lines 1196–1211, as recorded in that plan. No new bibliography key is used.

The Lean signature preserves every binder and hypothesis in the compiled G7 plan.
Mathlib's signed measures have finite total variation. Every continuous scalar coordinate
on compact $K$ is integrable against that variation, so the vector-measure integral
`∫ᵛ x, u x ∂•ν` agrees with the ordinary signed integral and does not rely on its default
value for nonintegrable functions. Finite Borel measures on a compact metric space are regular.

Following the plan's first point for the owner, cylinder applications use the compact closure
$[0,T]\times\overline\Omega$ and retain boundary-supported measures. This theorem does not
assert a dual identification for an unspecified topology on an open cylinder. The coordinate
statements make no claim that the Euclidean vector total variation norm equals the sum of
the scalar coordinate total variation masses. These are newly stated contracts; no existing
challenge, `Spec`, or `Interface` definition is changed. Independent fidelity review is pending.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SignedRiesz`

**Lean:** `AnalysisBase.FunctionalAnalysis.coordinate_riesz_representation`, in `AnalysisBase.FunctionalAnalysis.SignedRiesz`

```lean
AnalysisBase.FunctionalAnalysis.coordinate_riesz_representation.{u_1} {K : Type u_1} [MetricSpace K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (n : ℕ)
  (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n))) :
  ∃! ν,
    ∀ (u : C(K, EuclideanSpace ℝ (Fin n))),
      ℓ u = ∑ i, ∫ᵛ (x : K), (u x).ofLp i ∂[ContinuousLinearMap.lsmul ℝ ℝ; ν i]
```

**Proof record:** [[Coordinate-Riesz-Representation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
