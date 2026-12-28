---
type: "theorem"
title: "Integrated sectional variation of an absolutely continuous measure"
summary: "For an integrable density on the cylinder, the total variation of its signed measure on a rectangle is the integral of the variations of its time sections."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.time_density_variation"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Sectional"
task: "ABSOLUTELY-CONTINUOUS-INTEGRATED-SECTIONAL-VARIATION"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $T\in\mathbb R$, and let $h:\mathbb R\times\mathbb T^d\to\mathbb R$ be integrable for the [[Cylinder-Measure]] $\mu_{d,T}$. For $x\in\mathbb T^d$, let $\nu_x$ be the signed measure on $\mathbb R$ with density $h(\cdot,x)$ with respect to Lebesgue measure restricted to $(0,T)$, taken to be zero when $h(\cdot,x)$ is not integrable. Then for all measurable $A\subseteq\mathbb R$ and $B\subseteq\mathbb T^d$,
$$
\lvert h\,\mu_{d,T}\rvert (A\times B)=\int_B|\nu_x|(A)\,dx\quad\text{in }[0,\infty],
$$
with normalized Haar measure from [[Torus-Measure]] on $\mathbb T^d$.

## Why it matters

It is the absolutely continuous case of [[Integrated-Sectional-Variation]]; with $A=\mathbb R$ and $B=\mathbb T^d$ it is equality of total masses.

## Proof idea

The variation of a density measure has density $|h|$, and Tonelli's theorem on the product splits the integral of $|h|$ over $A\times B$ into the time sections.

## Fidelity

Auxiliary absolutely continuous case of the adaptation of Evans–Gariepy (1992), §5.10.2, pp. 219–220. It proves no general signed-kernel variation identity. Only integrability of $h$ is assumed, not Borel measurability.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Sectional`

**Lean:** `AnalysisBase.BoundedVariation.time_density_variation`, in `AnalysisBase.BoundedVariation.Sectional`

```lean
AnalysisBase.BoundedVariation.time_density_variation {d : ℕ} {T : ℝ}
  {h : ℝ × UnitAddTorus (Fin d) → ℝ}
  (hi : MeasureTheory.Integrable h (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)) {A : Set ℝ}
  {B : Set (UnitAddTorus (Fin d))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
  ((AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T).withDensityᵥ h).variation (A ×ˢ B) =
    ∫⁻ (x : UnitAddTorus (Fin d)) in B,
      ((MeasureTheory.volume.restrict (Set.Ioo 0 T)).withDensityᵥ fun t => h (t, x)).variation
        A ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Absolutely-Continuous-Integrated-Sectional-Variation.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
