---
type: "theorem"
title: "Uniqueness of the signed Lebesgue decomposition"
summary: "Any decomposition of a signed measure as an integrable density part plus a singular part is the canonical one."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.signedMeasure_decomposition_unique"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "SIGNED-DERIVATIVE-LEBESGUE-DECOMPOSITION-UNIQUENESS"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $(X,\mathcal A)$ be a measurable space, let $\mu$ be a finite signed measure on $X$, and let $\rho$ be a $\sigma$-finite positive measure on $X$. Write $f_\mu=d\mu/d\rho$ for the Radon–Nikodym density and $\mu_s$ for the singular part of $\mu$ with respect to $\rho$. Suppose $f:X\to\mathbb R$ is $\rho$-integrable, $\nu$ is a finite signed measure with $\lvert\nu\rvert$ mutually singular with $\rho$, and $\mu=f\,\rho+\nu$. Then $f=f_\mu$ $\rho$-almost everywhere and $\nu=\mu_s$.

## Why it matters

It identifies the parts of [[Signed-Derivative-Lebesgue-Decomposition]] from any decomposition found by hand.

## Proof idea

Mathlib's characterizations of the singular part and of the Radon–Nikodym density by decompositions.

## Fidelity

Evans–Gariepy, revised edition, Theorem 1.31 and Definition 1.23, p. 52, and §5.1, pp. 196–197, as a uniqueness adapter in Mathlib's finite signed setting.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.signedMeasure_decomposition_unique`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.signedMeasure_decomposition_unique.{u_1} {α : Type u_1}
  [MeasurableSpace α] (μ : MeasureTheory.SignedMeasure α) (ρ : MeasureTheory.Measure α)
  [MeasureTheory.SigmaFinite ρ] {f : α → ℝ} {ν : MeasureTheory.SignedMeasure α}
  (hf : MeasureTheory.Integrable f ρ)
  (hν : (MeasureTheory.VectorMeasure.variation ν).MutuallySingular ρ)
  (hμ : μ = ρ.withDensityᵥ f + ν) : f =ᵐ[ρ] μ.rnDeriv ρ ∧ ν = μ.singularPart ρ
```

**Proof record:** [[Signed-Derivative-Lebesgue-Decomposition-Uniqueness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
