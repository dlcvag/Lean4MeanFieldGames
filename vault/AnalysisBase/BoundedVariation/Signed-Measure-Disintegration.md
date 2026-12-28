---
type: "theorem"
title: "Disintegration of a finite signed measure on a product"
summary: "A finite signed measure on a product with a standard Borel fibre disintegrates over any sigma-finite measure dominating its variation marginal, preserving total variation mass."
tags: ["analysis", "bounded-variation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.exists_signed_disintegration"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SignedDisintegration"
sources: []
authored_by: ["antigravity", "codex"]
---

## Statement

Let $T$ and $X$ be measurable spaces, with $T$ a standard Borel space, and equip $T \times X$ with the product $\sigma$-algebra. Let $\mu$ be a finite real-valued signed measure on $T \times X$ with total variation measure $\lvert\mu\rvert$, and let $\eta$ be a $\sigma$-finite positive measure on $X$ such that the second-coordinate marginal $\mathrm{snd}_\#\lvert\mu\rvert$, defined by $(\mathrm{snd}_\#\lvert\mu\rvert)(B) = \lvert\mu\rvert(T \times B)$ for measurable $B \subseteq X$, is absolutely continuous with respect to $\eta$.

Then there exists a family $(\nu_x)_{x \in X}$ of finite real-valued signed measures on $T$, with total variation measures $\lvert\nu_x\rvert$, such that:
- for every measurable set $A \subseteq T$, the real-valued map $x \mapsto \nu_x(A)$ is measurable;
- for every measurable set $A \subseteq T$, the $[0, \infty]$-valued map $x \mapsto \lvert\nu_x\rvert(A)$ is measurable;
- for every measurable set $A \subseteq T$, the map $x \mapsto \nu_x(A)$ is $\eta$-integrable;
- the real-valued total-variation map $x \mapsto \lvert\nu_x\rvert(T)$ is $\eta$-integrable, with $\int_X \lvert\nu_x\rvert(T)\,d\eta(x) = \lvert\mu\rvert(T \times X)$;
- for all measurable sets $A \subseteq T$ and $B \subseteq X$, $\mu(A \times B) = \int_B \nu_x(A)\,d\eta(x)$.

## Why it matters

Disintegrating a finite signed weak time derivative $\mu$ on $\mathbb R \times \mathbb T^d$ over Haar measure on $\mathbb T^d$ produces measurable signed fibre measures $\nu_x$ on $\mathbb R$ with integrable total variation and exact rectangle reconstruction, providing the measure-theoretic slicing step needed by [[Temporal-Sectional-Derivative-Reconstruction]].

## Proof idea

When $T$ is empty, $\mu = 0$ and $\nu_x = 0$ works trivially. When $T$ is nonempty, Jordan–Hahn decomposition expresses $\mu = s\,\lvert\mu\rvert$ for a measurable sign function $s : T \times X \to \{\pm 1\}$ of pointwise norm $1$. Applying Mathlib's conditional probability kernel on the standard Borel fibre $T$ to the swapped finite positive measure $\rho = \mathrm{swap}_\#\lvert\mu\rvert$ on $X \times T$ and weighting each fibre kernel by $r(x)\,s(t, x)$, where $r = d(\mathrm{fst}_\#\rho)/d\eta$ is the real-valued Radon–Nikodym density, gives signed measures $\nu_x$ whose total variation has constant density $r(x)$ over the probability kernel on $T$, so $\lvert\nu_x\rvert(T) = r(x)$. Integrating $r$ against $\eta$ recovers $\lvert\mu\rvert(T \times X)$, and conditional-kernel disintegration together with the Radon–Nikodym identity recovers $\mu(A \times B) = \int_B \nu_x(A)\,d\eta(x)$.

## Fidelity

This is a standard signed-measure disintegration result formulated directly in Mathlib's measure-theoretic types for this project, with no single source matching the general measurable base $X$, standard Borel fibre $T$, and signed-measure family output (compare Ambrosio–Fusco–Pallara, Theorem 2.28, pp. 57–58 on locally compact Euclidean products, and Bogachev, *Measure Theory*, Vol. II, §10.4 for standard Borel disintegration of positive measures). Several Lean and Mathlib conventions affect the reading:
- Mathlib's `MeasureTheory.SignedMeasure` (`VectorMeasure _ ℝ`) automatically has finite total variation (`IsFiniteMeasure μ.variation`), so finiteness of $\mu$ and of every fibre $\nu_x$ is built into the type rather than written as a separate hypothesis.
- `StandardBorelSpace T` asserts that the measurable structure on $T$ is the Borel $\sigma$-algebra of some Polish topology on $T$; no fixed topology or nonemptiness is assumed on $T$, and $X$ carries no topological assumption.
- In the second measurability clause, `(ν x).variation A` takes values in the extended nonnegative reals $[0, \infty]$ (`ℝ≥0∞`) with its Borel $\sigma$-algebra, whereas in the integrability and mass-equality clauses `(ν x).variation.real univ` and `μ.variation.real univ` convert the finite `[0, \infty]` total variation on the whole space to $\mathbb R$ via `ENNReal.toReal`.
- Neither Bochner integral is vacuous: preceding conjuncts explicitly establish $\eta$-integrability of $x \mapsto \lvert\nu_x\rvert(T)$ and of $x \mapsto \nu_x(A)$ on $X$ (hence on every measurable subset $B \subseteq X$), and all set evaluations are guarded by `MeasurableSet A` and `MeasurableSet B`.
- Almost-everywhere uniqueness of the fibre family $(\nu_x)_{x \in X}$ is not asserted.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SignedDisintegration`

**Lean:** `AnalysisBase.BoundedVariation.exists_signed_disintegration`, in `AnalysisBase.BoundedVariation.SignedDisintegration`

```lean
AnalysisBase.BoundedVariation.exists_signed_disintegration.{u_1, u_2} {T : Type u_1} {X : Type u_2}
  [MeasurableSpace T] [MeasurableSpace X] [StandardBorelSpace T]
  (μ : MeasureTheory.SignedMeasure (T × X)) (η : MeasureTheory.Measure X)
  [MeasureTheory.SigmaFinite η]
  (hμ :
    (MeasureTheory.Measure.map Prod.snd
          (MeasureTheory.VectorMeasure.variation μ)).AbsolutelyContinuous
      η) :
  ∃ ν,
    (∀ (A : Set T), MeasurableSet A → Measurable fun x => (ν x) A) ∧
      (∀ (A : Set T),
          MeasurableSet A → Measurable fun x => (MeasureTheory.VectorMeasure.variation (ν x)) A) ∧
        (∀ (A : Set T), MeasurableSet A → MeasureTheory.Integrable (fun x => (ν x) A) η) ∧
          MeasureTheory.Integrable
              (fun x => (MeasureTheory.VectorMeasure.variation (ν x)).real Set.univ) η ∧
            ∫ (x : X), (MeasureTheory.VectorMeasure.variation (ν x)).real Set.univ ∂η =
                (MeasureTheory.VectorMeasure.variation μ).real Set.univ ∧
              ∀ (A : Set T) (B : Set X),
                MeasurableSet A → MeasurableSet B → μ (A ×ˢ B) = ∫ (x : X) in B, (ν x) A ∂η
```

**Proof record:** [[Signed-Measure-Disintegration.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
