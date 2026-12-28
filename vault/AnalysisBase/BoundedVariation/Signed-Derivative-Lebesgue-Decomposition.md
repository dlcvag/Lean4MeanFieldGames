---
type: "theorem"
title: "Lebesgue decomposition of a signed measure"
summary: "A finite signed measure is its integrable density part plus a singular part, and the density part has variation the absolute density."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.signedMeasure_decomposition"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "SIGNED-DERIVATIVE-LEBESGUE-DECOMPOSITION"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $(X,\mathcal A)$ be a measurable space, let $\mu$ be a finite signed measure on $X$, and let $\rho$ be a $\sigma$-finite positive measure on $X$. Write $f_\mu=d\mu/d\rho$ for the Radon–Nikodym density and $\mu_s$ for the singular part of $\mu$ with respect to $\rho$. Then $f_\mu$ is $\rho$-integrable,
$$
\mu=f_\mu\,\rho+\mu_s,
$$
the variation $\lvert\mu_s\rvert$ is mutually singular with $\rho$, and the variation of the signed measure $f_\mu\,\rho$ is the positive measure $\lvert f_\mu\rvert\,\rho$.

## Why it matters

It splits a signed derivative into absolutely continuous and singular parts, as needed for coordinates of BV derivatives in [[BV-Coordinate-Derivative-Lebesgue-Decomposition]] and for signed time derivatives on the cylinder.

## Proof idea

Mathlib's signed Lebesgue decomposition gives integrability, the sum, and singularity; the variation of a measure with density is the measure with the absolute density.

## Fidelity

Evans–Gariepy, revised edition, Theorem 1.31, p. 52, and the signed-coordinate application in §5.1, pp. 196–197. The general measurable space and the finite signed formulation are Mathlib adapters, not the book's Radon-measure statement. $\sigma$-finiteness of $\rho$ is explicit.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.signedMeasure_decomposition`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.signedMeasure_decomposition.{u_1} {α : Type u_1} [MeasurableSpace α]
  (μ : MeasureTheory.SignedMeasure α) (ρ : MeasureTheory.Measure α) [MeasureTheory.SigmaFinite ρ] :
  MeasureTheory.Integrable (μ.rnDeriv ρ) ρ ∧
    μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ ∧
      (MeasureTheory.VectorMeasure.variation (μ.singularPart ρ)).MutuallySingular ρ ∧
        (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation = ρ.withDensity fun x => ‖μ.rnDeriv ρ x‖ₑ
```

**Proof record:** [[Signed-Derivative-Lebesgue-Decomposition.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
