---
type: "theorem"
title: "The signed Riesz–Markov–Kakutani theorem"
summary: "On a compact Hausdorff space, every continuous linear functional on C(K) is integration against a unique finite signed measure with regular total variation."
tags: ["analysis", "functional-analysis", "measure-theory"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani"
task: "SIGNED-RIESZ-MARKOV-KAKUTANI"
sources: ["FollandRealAnalysis"]
authored_by: ["claude"]
review: "agent"
---

## Statement

Let $K$ be a compact Hausdorff space with its Borel $\sigma$-algebra, and give
$C(K,\mathbb R)$ the uniform norm. For every continuous linear functional
$\ell : C(K,\mathbb R) \to \mathbb R$ there is exactly one finite signed Borel measure $\nu$ on
$K$ such that

- the total variation $|\nu| = \nu^+ + \nu^-$ is a regular measure, and
- $\ell(u) = \int_K u\,d\nu$ for every $u \in C(K,\mathbb R)$.

Uniqueness holds among signed measures with regular total variation. Here a measure is regular
when it is finite on compact sets, outer regular (the measure of a Borel set is the infimum of
the measures of the open sets containing it) and inner regular on open sets (the measure of an
open set is the supremum of the measures of the compact sets inside it). The empty space is
allowed. [[Signed-Riesz-Markov-Kakutani-Norm]] gives $\|\ell\| = |\nu|(K)$.

## Why it matters

This is the identification $C(K)^* = \mathcal M(K)$ of stage 4a of `docs/DUAL_PAIR_PLAN.md`,
the one genuinely new theorem the dual-pair generalization of convex duality needs: it makes
$C(K)$ and the regular finite signed measures a dual pair, for compact Hausdorff $K$ such as
the torus and closed cylinders, without metrizability. The compact metric statement
[[Signed-Riesz-Representation]] is now proved as a corollary of this one.

## Proof idea

1. Hahn–Banach on $C(K)\times C(K)$, with the sublinear functional
   $(u,v)\mapsto\|\ell\|\,\|u\vee v\vee 0\|$, extends $(u,-u)\mapsto\ell(u)$ to a functional
   $g$ that is nonnegative on the positive cone. Then $p(u) = g(u,0)$ and $q(u) = g(0,u)$ are
   positive and $\ell = p - q$.
2. Mathlib's positive Riesz–Markov–Kakutani theorem (`RealRMK.rieszMeasure`) represents $p$ and
   $q$ by regular finite measures $\mu$ and $\eta$. Set $\nu = \mu - \eta$.
3. $|\nu| \le \mu + \eta$. A finite measure dominated by a sum of finite weakly regular
   measures is weakly regular (approximate an open set from inside by a closed set for each
   summand, and take the union), and on a compact space a finite weakly regular measure is
   regular, since closed sets are compact. So $|\nu|$ is regular.
4. Uniqueness: if $\nu_1$ and $\nu_2$ both qualify, $\nu_1 - \nu_2$ represents $0$ and its
   total variation is regular by step 3, so [[Signed-Riesz-Markov-Kakutani-Norm]] gives
   $|\nu_1 - \nu_2|(K) = 0$.

## Fidelity

Source: Folland, *Real Analysis*, 2nd ed., Theorem 7.17 (`FollandRealAnalysis`), which treats
$C_0(X)^*$ for a locally compact Hausdorff space $X$ and Radon measures; Rudin, *Real and
Complex Analysis*, Theorem 6.19, is the same theorem. This note specializes to a compact
Hausdorff space, where $C_0(K) = C(K)$, as the plan's second owner decision recommends. Only
the real case is stated.

A finite signed measure is called regular when its total variation is, as in Folland and
Rudin; in Lean the hypothesis is `ν.totalVariation.Regular`, with Mathlib's
`Measure.Regular`. Mathlib's notion asks for inner regularity on open sets only. For a finite
measure on a compact space this is equivalent to the classical notion (inner regularity by
compact sets on all Borel sets), because every Borel set is approximated from inside by closed
sets and closed sets are compact. Folland's Radon measures on a compact space are the same
measures.

Regularity is needed for uniqueness. On the compact Hausdorff space of ordinals
$[0,\omega_1]$, the Dieudonné measure and the Dirac mass at $\omega_1$ are distinct finite
Borel probability measures with the same integral on every continuous function, since every
continuous function is constant on a tail of $[0,\omega_1)$. On a compact metric space every
finite Borel measure is regular, which is why [[Signed-Riesz-Representation]] has no such
hypothesis.

Lean uses Mathlib's types: `StrongDual ℝ C(K, ℝ)`, `SignedMeasure K`,
`SignedMeasure.totalVariation` (the Jordan total variation, equal to Mathlib's
`VectorMeasure.variation`), and the vector-measure integral `∫ᵛ x, u x ∂•ν`. Continuous
functions on compact $K$ are integrable against $|\nu|$, so this integral is the ordinary
signed integral $\int u\,d\nu^+ - \int u\,d\nu^-$ and never takes its default value. The
statement uses only `[TopologicalSpace K] [T2Space K] [CompactSpace K] [MeasurableSpace K]
[BorelSpace K]`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`

**Lean:** `AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani`, in `AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`

```lean
AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani.{u_1} {K : Type u_1}
  [TopologicalSpace K] [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ℓ : StrongDual ℝ C(K, ℝ)) :
  ∃! ν, ν.totalVariation.Regular ∧ ∀ (u : C(K, ℝ)), ℓ u = ∫ᵛ (x : K), u x ∂•ν
```

**Proof record:** [[Signed-Riesz-Markov-Kakutani.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
