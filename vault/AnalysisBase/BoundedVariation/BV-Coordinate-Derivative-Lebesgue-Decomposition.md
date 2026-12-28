---
type: "theorem"
title: "Lebesgue decomposition of a coordinate of a BV derivative"
summary: "Each coordinate of a BV derivative splits into an integrable density part and a singular part, both vanishing outside the domain."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.HasBVGradient.coord_decomposition"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-COORDINATE-DERIVATIVE-LEBESGUE-DECOMPOSITION"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$, let $u:\mathbb R^d\to\mathbb R$, and let $D$ represent the weak gradient of $u$ on $\Omega$, in the sense of [[BV-Derivative]], the derivative of a function of [[Bounded-Variation|bounded variation]]. Fix a coordinate $i$, let $\mu(A)=(D(A))_i$ be the signed coordinate measure, and let $\rho$ be Lebesgue measure restricted to $\Omega$. Then, with $f_\mu=d\mu/d\rho$ and $\mu_s$ the singular part of $\mu$ with respect to $\rho$, $f_\mu$ is $\rho$-integrable, $\mu=f_\mu\,\rho+\mu_s$, the variation $\lvert\mu_s\rvert$ is mutually singular with $\rho$, and both $\lvert\mu_s\rvert$ and $\lvert f_\mu\,\rho\rvert$ vanish on $\mathbb R^d\setminus\Omega$.

## Why it matters

It is the coordinate form of the split of $Du$ into absolutely continuous and singular parts. Coordinate $0$ in dimension $d+1$ gives a time-derivative adapter without a separate anisotropic BV class.

## Proof idea

Apply [[Signed-Derivative-Lebesgue-Decomposition]] to the coordinate measure, whose variation is at most that of $D$ and so vanishes outside $\Omega$; then [[Signed-Derivative-Decomposition-Null-Sets]] gives the support of both parts.

## Fidelity

Evans–Gariepy, revised edition, §5.1, More Notation, pp. 196–197, with the finite ambient zero-extension convention. The coordinate measure is Mathlib's map of $D$ by the coordinate projection. Openness of $\Omega$ is not needed. No cylinder class, trace property or vanishing of the singular part is asserted.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.HasBVGradient.coord_decomposition`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.HasBVGradient.coord_decomposition {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} {u : AnalysisBase.BoundedVariation.E d → ℝ}
  {D :
    MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
      (AnalysisBase.BoundedVariation.E d)}
  (hD : AnalysisBase.BoundedVariation.HasBVGradient Ω u D) (i : Fin d) :
  have μ := D.mapRange (↑(EuclideanSpace.proj i)).toAddMonoidHom ⋯;
  have ρ := MeasureTheory.volume.restrict Ω;
  MeasureTheory.Integrable (μ.rnDeriv ρ) ρ ∧
    μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ ∧
      (MeasureTheory.VectorMeasure.variation (μ.singularPart ρ)).MutuallySingular ρ ∧
        (MeasureTheory.VectorMeasure.variation (μ.singularPart ρ)) Ωᶜ = 0 ∧
          (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation Ωᶜ = 0
```

**Proof record:** [[BV-Coordinate-Derivative-Lebesgue-Decomposition.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
