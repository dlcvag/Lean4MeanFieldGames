---
type: "theorem"
title: "Integrated sectional variation"
summary: "A measurable family of signed time measures that reconstructs a signed measure on rectangles also reconstructs its total variation on rectangles."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.sectional_variation_eq"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SectionalBridge"
task: "INTEGRATED-SECTIONAL-VARIATION"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\mu$ be a finite signed measure on $\mathbb R\times\mathbb T^d$, and let $\nu_x$, for $x\in\mathbb T^d$, be finite signed measures on $\mathbb R$. Use normalized Haar measure from [[Torus-Measure]] on $\mathbb T^d$. Suppose that for every Borel $A\subseteq\mathbb R$ the maps $x\mapsto\nu_x(A)$ and $x\mapsto|\nu_x|(A)$ are measurable and the first is integrable, that $\int|\nu_x|(\mathbb R)\,dx<\infty$, and that
$$
\mu(A\times B)=\int_B\nu_x(A)\,dx
$$
for all measurable $A\subseteq\mathbb R$ and $B\subseteq\mathbb T^d$. Then for all such $A$ and $B$,
$$
\lvert \mu\rvert (A\times B)=\int_B|\nu_x|(A)\,dx\quad\text{in }[0,\infty].
$$

## Why it matters

With $A=\mathbb R$ and $B=\mathbb T^d$ it equates the total time variation with the integrated variation of the sections, which, with [[Temporal-Sectional-Derivative-Reconstruction]], identifies the integrated pointwise variation of normalized sections.

## Proof idea

Rectangles determine $\mu$, so $\mu$ is the mixture of the measures $\nu_x$ placed on the disjoint fibers $\mathbb R\times\{x\}$. The total variation of such a fiberwise mixture is the mixture of the total variations, using measurable Hahn decompositions of the $\nu_x$. [[Absolutely-Continuous-Integrated-Sectional-Variation]] is the case of a density.

## Fidelity

Adapted measure-reconstruction consequence of the slicing route in Evans–Gariepy (1992), §5.10.2, Lemma 1 and Theorem 2, pp. 219–220. The signed-kernel identity on rectangles is stronger than the printed result and needs its own proof. Its measurability and reconstruction hypotheses are outputs of [[Temporal-Sectional-Derivative-Reconstruction]]. Not proved by BV-B2; open.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SectionalBridge`

**Lean:** `AnalysisBase.BoundedVariation.sectional_variation_eq`, in `AnalysisBase.BoundedVariation.SectionalBridge`

```lean
AnalysisBase.BoundedVariation.sectional_variation_eq {d : ℕ}
  {μ : MeasureTheory.SignedMeasure (ℝ × UnitAddTorus (Fin d))}
  {ν : UnitAddTorus (Fin d) → MeasureTheory.SignedMeasure ℝ}
  (hmeas :
    ∀ (A : Set ℝ),
      MeasurableSet A →
        (Measurable fun x => (ν x) A) ∧
          MeasureTheory.Integrable (fun x => (ν x) A) (AnalysisBase.Domains.torusMeasure d) ∧
            Measurable fun x => (MeasureTheory.VectorMeasure.variation (ν x)) A)
  (hfinite :
    ∫⁻ (x : UnitAddTorus (Fin d)),
        (MeasureTheory.VectorMeasure.variation (ν x))
          Set.univ ∂AnalysisBase.Domains.torusMeasure d <
      ⊤)
  (hrect :
    ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A →
        MeasurableSet B →
          μ (A ×ˢ B) =
            ∫ (x : UnitAddTorus (Fin d)) in B, (ν x) A ∂AnalysisBase.Domains.torusMeasure d)
  (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))) :
  MeasurableSet A →
    MeasurableSet B →
      (MeasureTheory.VectorMeasure.variation μ) (A ×ˢ B) =
        ∫⁻ (x : UnitAddTorus (Fin d)) in B,
          (MeasureTheory.VectorMeasure.variation (ν x)) A ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Integrated-Sectional-Variation.proof]]

## Lean dependencies

- [[Torus-Measure]]
<!-- generated:end -->
