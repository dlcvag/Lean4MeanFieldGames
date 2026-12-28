---
type: "theorem"
title: "Signed Riesz representation on a compact metric space"
summary: "Every real continuous linear functional on C(K) has a unique finite signed representing measure."
tags: ["analysis", "functional-analysis", "measure-theory"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.signed_riesz_representation"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SignedRiesz"
task: "SIGNED-RIESZ-REPRESENTATION"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $K$ be a compact metric space, equipped with its Borel $\sigma$-algebra. For every
continuous real linear functional $\ell:C(K,\mathbb R)\to\mathbb R$, where $C(K,\mathbb R)$
has the uniform norm, there exists a unique finite signed Borel measure $\nu$ on $K$ such that
$$\ell(u)=\int_K u\,d\nu\qquad\text{for every }u\in C(K,\mathbb R).$$
The empty compact space is allowed.

## Why it matters

This identifies the scalar continuous dual needed in the measure formulation of the
Gomes–Ricciardi variational problem. [[Signed-Riesz-Norm]] identifies its norm, and
[[Coordinate-Riesz-Representation]] assembles the finite-dimensional version.

## Proof idea

A corollary of [[Signed-Riesz-Markov-Kakutani]], the compact Hausdorff theorem. On a compact
metric space every finite Borel measure is regular, so its regularity condition holds for
every signed measure, and existence and uniqueness transfer directly. That theorem splits the
bounded functional into a difference of two positive functionals by Hahn–Banach, applies
Mathlib's positive Riesz–Markov–Kakutani theorem to each, and gets uniqueness from
[[Signed-Riesz-Markov-Kakutani-Norm]].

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

**Lean:** `AnalysisBase.FunctionalAnalysis.signed_riesz_representation`, in `AnalysisBase.FunctionalAnalysis.SignedRiesz`

```lean
AnalysisBase.FunctionalAnalysis.signed_riesz_representation.{u_1} {K : Type u_1} [MetricSpace K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ)) :
  ∃! ν, ∀ (u : C(K, ℝ)), ℓ u = ∫ᵛ (x : K), u x ∂•ν
```

**Proof record:** [[Signed-Riesz-Representation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
