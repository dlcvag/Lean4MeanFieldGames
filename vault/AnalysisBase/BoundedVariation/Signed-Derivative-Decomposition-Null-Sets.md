---
type: "theorem"
title: "Null sets of the parts of a signed Lebesgue decomposition"
summary: "A set of zero variation for a signed measure has zero variation for both of its Lebesgue components."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.signedMeasure_decomposition_null"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "SIGNED-DERIVATIVE-DECOMPOSITION-NULL-SETS"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $(X,\mathcal A)$ be a measurable space, let $\mu$ be a finite signed measure on $X$, and let $\rho$ be a $\sigma$-finite positive measure on $X$. Write $f_\mu=d\mu/d\rho$ for the Radon–Nikodym density and $\mu_s$ for the singular part of $\mu$ with respect to $\rho$. If $s\subseteq X$, not necessarily measurable, has $\lvert\mu\rvert(s)=0$, then $\lvert\mu_s\rvert(s)=0$ and $\lvert f_\mu\,\rho\rvert(s)=0$.

## Why it matters

Both parts of a derivative supported in $\Omega$ are then supported in $\Omega$; see [[BV-Coordinate-Derivative-Lebesgue-Decomposition]].

## Proof idea

The total variation of the singular part is bounded by that of $\mu$, and the density part is the difference of $\mu$ and the singular part, so its variation is bounded by the sum.

## Fidelity

Adapted support consequence of Evans–Gariepy, revised edition, Theorem 1.31, p. 52, and the signed-coordinate split in §5.1, pp. 196–197; not a numbered result. Variation is the outer measure, so $s$ need not be measurable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.signedMeasure_decomposition_null`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.signedMeasure_decomposition_null.{u_1} {α : Type u_1}
  [MeasurableSpace α] (μ : MeasureTheory.SignedMeasure α) (ρ : MeasureTheory.Measure α)
  [MeasureTheory.SigmaFinite ρ] {s : Set α} (hμ : (MeasureTheory.VectorMeasure.variation μ) s = 0) :
  (MeasureTheory.VectorMeasure.variation (μ.singularPart ρ)) s = 0 ∧
    (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation s = 0
```

**Proof record:** [[Signed-Derivative-Decomposition-Null-Sets.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
