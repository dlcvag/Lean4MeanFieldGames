---
type: "theorem"
title: "Norm in the signed Riesz–Markov–Kakutani theorem"
summary: "On a compact Hausdorff space, the norm of integration against a finite signed measure with regular total variation is its total variation mass."
tags: ["analysis", "functional-analysis", "measure-theory"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani_norm"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani"
task: "SIGNED-RIESZ-MARKOV-KAKUTANI-NORM"
sources: ["FollandRealAnalysis"]
authored_by: ["claude"]
review: "agent"
---

## Statement

Let $K$ be a compact Hausdorff space with its Borel $\sigma$-algebra, and give
$C(K,\mathbb R)$ the uniform norm. Let $\ell : C(K,\mathbb R)\to\mathbb R$ be a continuous
linear functional and $\nu$ a finite signed Borel measure on $K$ whose total variation
$|\nu|$ is regular, with $\ell(u) = \int_K u\,d\nu$ for every $u\in C(K,\mathbb R)$. Then
$$\|\ell\| = |\nu|(K).$$
Regularity is as in [[Signed-Riesz-Markov-Kakutani]]. The empty space is allowed, where both
sides are $0$.

## Why it matters

With [[Signed-Riesz-Markov-Kakutani]] it makes $\ell \mapsto \nu$ an isometry from $C(K)^*$
onto the regular finite signed measures with the total variation norm. It is also the step that
proves uniqueness there. The compact metric statement [[Signed-Riesz-Norm]] is now proved as a
corollary.

## Proof idea

$|\ell(u)| \le \int |u|\,d|\nu| \le \|u\|\,|\nu|(K)$ gives $\|\ell\|\le|\nu|(K)$. For the
converse, a Hahn decomposition gives a Borel function $f$ with values $\pm1$ and
$\int f\,d\nu = |\nu|(K)$. Since $|\nu|$ is finite and regular, hence weakly regular, bounded
continuous functions are dense in $L^1(|\nu|)$: take a continuous $g$ with
$\int|f-g|\,d|\nu|\le\varepsilon$, and clip it to $u = \max(-1,\min(1,g))$, which has
$\|u\|\le1$ and is no farther from $f$ pointwise. Then
$|\nu|(K) \le \ell(u) + \varepsilon \le \|\ell\| + \varepsilon$.

## Fidelity

Source: Folland, *Real Analysis*, 2nd ed., Theorem 7.17 (`FollandRealAnalysis`), the isometry
part, specialized to a compact Hausdorff space and the real case, as in
[[Signed-Riesz-Markov-Kakutani]]. The regularity hypothesis is `ν.totalVariation.Regular`, with
Mathlib's `Measure.Regular`; the Fidelity section of [[Signed-Riesz-Markov-Kakutani]] explains
why it agrees with the classical notion here. The proof uses only weak regularity of $|\nu|$,
which on a compact space is equivalent for finite measures. The mass is
`ν.totalVariation.real univ`, the real number $|\nu|(K)$, which is finite. Without
regularity the identity can fail: for the difference of the Dieudonné measure and the Dirac
mass at $\omega_1$ on $[0,\omega_1]$ the functional is $0$ but the total variation mass is
$2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`

**Lean:** `AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani_norm`, in `AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`

```lean
AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani_norm.{u_1} {K : Type u_1}
  [TopologicalSpace K] [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ℓ : StrongDual ℝ C(K, ℝ)) (ν : MeasureTheory.SignedMeasure K) (hreg : ν.totalVariation.Regular)
  (hν : ∀ (u : C(K, ℝ)), ℓ u = ∫ᵛ (x : K), u x ∂•ν) : ‖ℓ‖ = ν.totalVariation.real Set.univ
```

**Proof record:** [[Signed-Riesz-Markov-Kakutani-Norm.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
