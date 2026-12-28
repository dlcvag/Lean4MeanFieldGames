---
type: "theorem"
title: "Slicing an absolutely continuous time derivative"
summary: "For a Borel integrable density on the cylinder, the signed time-section measures are measurable in space and reconstruct the signed density measure on rectangles."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.time_density_slicing"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Sectional"
task: "ABSOLUTELY-CONTINUOUS-TIME-DERIVATIVE-SLICING"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $T\in\mathbb R$. Let $h:\mathbb R\times\mathbb T^d\to\mathbb R$ be measurable and integrable for the [[Cylinder-Measure]] $\mu_{d,T}$. For $x\in\mathbb T^d$, let $\nu_x$ be the signed measure on $\mathbb R$ with density $h(\cdot,x)$ with respect to Lebesgue measure restricted to $(0,T)$, taken to be zero when $h(\cdot,x)$ is not integrable. Use normalized Haar measure from [[Torus-Measure]] on $\mathbb T^d$. Then:
- for almost every $x$, $h(\cdot,x)$ is integrable on $(0,T)$;
- for every Borel $A\subseteq\mathbb R$, the maps $x\mapsto\nu_x(A)$ and $x\mapsto|\nu_x|(A)$ are measurable, and the first is integrable;
- for all measurable $A\subseteq\mathbb R$ and $B\subseteq\mathbb T^d$, the signed measure $h\,\mu_{d,T}$ satisfies $(h\,\mu_{d,T})(A\times B)=\int_B\nu_x(A)\,dx$.

## Why it matters

It is the absolutely continuous case of [[Temporal-Sectional-Derivative-Reconstruction]], and confirms that its measurability and reconstruction clauses are the right ones.

## Proof idea

Fubini's theorem on the product measure, together with measurability of the set of $x$ where the section is integrable, which accounts for the zero convention on the remaining null set.

## Fidelity

Auxiliary absolutely continuous case of the adaptation of Evans–Gariepy (1992), §5.10.2, pp. 219–220. The density measures use Mathlib's convention that a non-integrable density gives the zero signed measure; this happens only on a null set of $x$. It asserts no BV representative and does not treat a singular time derivative.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Sectional`

**Lean:** `AnalysisBase.BoundedVariation.time_density_slicing`, in `AnalysisBase.BoundedVariation.Sectional`

```lean
AnalysisBase.BoundedVariation.time_density_slicing {d : ℕ} {T : ℝ}
  {h : ℝ × UnitAddTorus (Fin d) → ℝ} (hm : Measurable h)
  (hi : MeasureTheory.Integrable h (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)) :
  (∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
      MeasureTheory.Integrable (fun t => h (t, x)) (MeasureTheory.volume.restrict (Set.Ioo 0 T))) ∧
    (∀ (A : Set ℝ),
        MeasurableSet A →
          (Measurable fun x =>
              ((MeasureTheory.volume.restrict (Set.Ioo 0 T)).withDensityᵥ fun t => h (t, x)) A) ∧
            MeasureTheory.Integrable
                (fun x =>
                  ((MeasureTheory.volume.restrict (Set.Ioo 0 T)).withDensityᵥ fun t => h (t, x)) A)
                (AnalysisBase.Domains.torusMeasure d) ∧
              Measurable fun x =>
                ((MeasureTheory.volume.restrict (Set.Ioo 0 T)).withDensityᵥ fun t =>
                      h (t, x)).variation
                  A) ∧
      ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
        MeasurableSet A →
          MeasurableSet B →
            ((AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T).withDensityᵥ h) (A ×ˢ B) =
              ∫ (x : UnitAddTorus (Fin d)) in B,
                ((MeasureTheory.volume.restrict (Set.Ioo 0 T)).withDensityᵥ fun t => h (t, x))
                  A ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Absolutely-Continuous-Time-Derivative-Slicing.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
