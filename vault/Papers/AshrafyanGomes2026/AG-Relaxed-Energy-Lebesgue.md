---
type: "theorem"
title: "Lebesgue decomposition of the relaxed energy (Section 5.1)"
summary: "If $TD^2\\psi=g\\,\\mathcal L^2+\\mu^s$ with $g\\in L^1(\\Omega;\\mathbb R^2)$ and $\\mu^s$ singular, then $\\mathcal J[\\psi]=\\pi^{-1}\\int_\\Omega|g|+\\pi^{-1}|\\mu^s|(\\Omega)$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.energyB_lebesgue"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open and $\psi\in$ [[AG-W11|$W^{1,1}(\Omega)$]], and let $\mu$ be a finite vector measure with values in the Euclidean [[AG-Plane|plane]] that [[AG-TD2-Measure|represents]] $TD^2\psi$ on $\Omega$. Suppose $\mu=g\,\mathcal L^2\llcorner\Omega+\mu^s$, where $g=(g_1,g_2)$ is integrable on $\Omega$ and the total variation $|\mu^s|$ is mutually singular with Lebesgue measure. Then the [[AG-Class-B|relaxed energy]] is
$$\mathcal J[\psi]=\frac1\pi\int_\Omega\sqrt{g_1^2+g_2^2}\,dx\,dy+\frac1\pi|\mu^s|(\mathbb{R}^2).$$

## Why it matters

It splits the relaxed energy into the energy of the absolutely continuous part, which is $J$ of a smooth flow, and the collision mass concentrated on null sets, which the paper reads as the singular part of the collision measure.

## Proof idea

By the Riesz reading ([[AG-Energy-Reading]]), $|TD^2\psi|(\Omega)=|\mu|(\mathbb{R}^2)$. Mutual singularity gives a measurable set $T$ with $|\mu^s|(T)=0$ and $\mathcal L^2(T^c)=0$. The density part has no variation on $T^c$, so $\mu$ agrees with $\mu^s$ on subsets of $T^c$ and with $g\,\mathcal L^2\llcorner\Omega$ on subsets of $T$; hence $|\mu|=|g\,\mathcal L^2\llcorner\Omega|+|\mu^s|$ on $\mathbb{R}^2$, and the variation of the density part is $\int_\Omega|g|$.

## Fidelity

Lines 1146–1155: "If $TD^2\psi=g_\psi\mathcal L^2+\mu_\psi^s$ is the Lebesgue decomposition of $TD^2\psi$, then $\mathcal J[\psi]=\dots$".

- **The decomposition is a hypothesis**, as in the paper's "if". The Lean takes any such splitting with an integrable density and a singular part; the Lebesgue decomposition is one, and any splitting of this kind is the Lebesgue decomposition by uniqueness. Its existence is not stated.
- **Measures on the plane.** $TD^2\psi$ is represented by a vector measure on $\mathbb{R}^2$ with no mass outside $\Omega$, as in [[AG-TD2-Measure]], so $|\mu^s|(\mathbb{R}^2)=|\mu^s|(\Omega)$, and the density part is $g$ times Lebesgue measure restricted to $\Omega$. Norms are Euclidean.
- **Hypotheses.** $\Omega$ open and $\psi\in W^{1,1}(\Omega)$, which the Riesz reading uses; the paper's A2–A3 are not needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.energyB_lebesgue`, in `Papers.AshrafyanGomes2026.RelaxedLebesgue`

```lean
CrowdCollision.energyB_lebesgue {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
  (hψ : CrowdCollision.MemW11 Ω ψ) {μ μs : MeasureTheory.VectorMeasure (ℝ × ℝ) CrowdCollision.Plane}
  {g₁ g₂ : ℝ × ℝ → ℝ} (hμ : CrowdCollision.RepresentsTD2 Ω ψ μ)
  (hg₁ : MeasureTheory.IntegrableOn g₁ Ω MeasureTheory.volume)
  (hg₂ : MeasureTheory.IntegrableOn g₂ Ω MeasureTheory.volume)
  (hdec :
    μ =
      ((MeasureTheory.volume.restrict Ω).withDensityᵥ fun p =>
          CrowdCollision.toPlane (g₁ p, g₂ p)) +
        μs)
  (hs : μs.variation.MutuallySingular MeasureTheory.volume) :
  CrowdCollision.energyB Ω ψ =
    ENNReal.ofReal Real.pi⁻¹ *
      (ENNReal.ofReal (∫ (p : ℝ × ℝ) in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) + μs.variation Set.univ)
```

**Proof record:** [[AG-Relaxed-Energy-Lebesgue.proof]]

## Lean dependencies

- [[AG-Class-B]]
- [[AG-Plane]]
- [[AG-TD2-Measure]]
- [[AG-W11]]
<!-- generated:end -->
