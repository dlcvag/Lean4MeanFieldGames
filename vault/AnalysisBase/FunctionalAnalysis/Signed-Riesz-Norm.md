---
type: "theorem"
title: "Norm of a signed Riesz functional"
summary: "The operator norm of a scalar continuous integral functional equals its total variation mass."
tags: ["analysis", "functional-analysis", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.signed_riesz_norm"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SignedRiesz"
task: "SIGNED-RIESZ-NORM"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $K$ be a compact metric space with its Borel $\sigma$-algebra. Let
$\ell:C(K,\mathbb R)\to\mathbb R$ be a continuous real linear functional for the uniform
norm, and let $\nu$ be a finite signed Borel measure satisfying
$\ell(u)=\int_K u\,d\nu$ for every $u\in C(K,\mathbb R)$. Then
$$\|\ell\|=|\nu|(K),$$
where $|\nu|$ is the total variation measure. This includes empty $K$ and the zero measure.

## Why it matters

Together with [[Signed-Riesz-Representation]], this gives the isometric scalar
identification. It supplies the correct dual norm for scalar measure estimates.

## Proof idea

A corollary of [[Signed-Riesz-Markov-Kakutani-Norm]]: on a compact metric space every finite
Borel measure is regular, so the total variation of $\nu$ is regular.

## Fidelity

This is a project lemma: no source prints this statement. The source named below is cited only for the context in which the result is used, and it does not state the result.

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
challenge, `Spec`, or `Interface` definition is changed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SignedRiesz`

**Lean:** `AnalysisBase.FunctionalAnalysis.signed_riesz_norm`, in `AnalysisBase.FunctionalAnalysis.SignedRiesz`

```lean
AnalysisBase.FunctionalAnalysis.signed_riesz_norm.{u_1} {K : Type u_1} [MetricSpace K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ))
  (ν : MeasureTheory.SignedMeasure K) (hν : ∀ (u : C(K, ℝ)), ℓ u = ∫ᵛ (x : K), u x ∂•ν) :
  ‖ℓ‖ = ν.totalVariation.real Set.univ
```

**Proof record:** [[Signed-Riesz-Norm.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
