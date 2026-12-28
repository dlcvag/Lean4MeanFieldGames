---
type: "theorem"
title: "Integrability of the torus convolution integrand"
summary: "For a continuous torus kernel and an Lp class with p ≥ 1, the convolution integrand is integrable on the product torus."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusDensity.integrable_convolution_prod"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusDensity"
task: "TORUS-AVERAGE-CONVOLUTION-IDENTIFICATION"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$, $1\le p\le\infty$, $\kappa:\mathbb T^d\to\mathbb R$ continuous, and
$u\in L^p(\mathbb T^d)$. Then
$$
(a,x)\mapsto\kappa(a)\,u(x-a)
$$
is integrable on $\mathbb T^d\times\mathbb T^d$ for the product of two copies of [[Torus-Measure|normalized Haar measure]].

## Why it matters

This licenses Fubini in every torus convolution argument, so identities between
iterated integrals of convolutions are between genuine integrals, not totalized values.

## Proof idea

$\kappa$ is bounded on the compact torus, and $u\in L^1$ because the measure is finite.
The map $(a,x)\mapsto x-a$ preserves the product measure in the second variable, so the
integrand is dominated by a bounded constant times an integrable function.

## Fidelity

Compare the Fubini step in the proof of Brezis, Theorem 4.15, pp. 104–105. The exponent
includes $p=\infty$.

The proposal groups this with
`AnalysisBase.Sobolev.TorusDensity.torusAverage_ae_eq_convolution`, which identifies the
Bochner average with the pointwise convolution for finite $p$. That identification is not
stated here, because its signature uses `AnalysisBase.Domains.torusAverage`, defined in
`AnalysisBase.Domains.TorusSmoothing` rather than in a `Spec/` module.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDensity`

**Lean:** `AnalysisBase.Sobolev.TorusDensity.integrable_convolution_prod`, in `AnalysisBase.Sobolev.TorusDensity`

```lean
AnalysisBase.Sobolev.TorusDensity.integrable_convolution_prod {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
  (u : ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))) :
  MeasureTheory.Integrable (fun z => κ z.1 * ↑↑u (z.2 - z.1))
    ((AnalysisBase.Domains.torusMeasure d).prod (AnalysisBase.Domains.torusMeasure d))
```

**Proof record:** [[Torus-Average-Convolution-Identification.proof]]

## Lean dependencies

- [[Torus-Measure]]
<!-- generated:end -->
