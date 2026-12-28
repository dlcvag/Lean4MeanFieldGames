---
type: "theorem"
title: "Measurable momentum-gradient sections"
summary: "Actual momentum derivatives inherit measurability from Hamiltonian sections."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.aestronglyMeasurable_gradient_sections"]
challenge: "Challenges.AnalysisBase.Lp.CaratheodoryComposition"
task: "AESTRONGLYMEASURABLE-GRADIENT-SECTIONS"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $(\Omega,\mu)$ be any measure space, let $M$ be any parameter set, and let
$d\in\mathbb N$. Let $H:\Omega\times\mathbb R^d\times M\to\mathbb R$ and
$D:\Omega\times\mathbb R^d\times M\to\mathbb R^d$, with the Euclidean inner product
on $\mathbb R^d$. Suppose that $z\mapsto H(z,p,m)$ is almost everywhere strongly
measurable for every $p,m$. Suppose also that for almost every $z$, simultaneously
for every $p,m$, the function $q\mapsto H(z,q,m)$ has gradient $D(z,p,m)$ at $p$.
Then for every $p,m$, the section $z\mapsto D(z,p,m)$ is almost everywhere strongly
measurable. No topology or measure is required on $M$, and $\mu$ need not be finite.

## Why it matters

Together with [[AestronglyMeasurable-Sections-Nonnegative-Density]], this supplies
measurability of the Hamiltonian gradient without adding it to the paper hypotheses.

## Proof idea

Each gradient coordinate is an almost-everywhere limit of measurable directional
difference quotients of $H$. Assemble the measurable coordinates in Euclidean space.

## Fidelity

This is a project lemma: no source prints this statement. The source named below is cited only for the context in which the result is used, and it does not state the result.

Source: Gomes–Üçer, `main.tex`, lines 206, 1477, and 1497, as recorded in
`GU_EARLY_PLAN.md`, section 5, deliverable M2. The formal hypothesis is explicit
`HasGradientAt` evidence on a common full-measure set for every momentum and density
parameter. There is no use of a value assigned to an undefined derivative. This follows
owner point 1 of the plan. The result generalizes the cylinder application to any measure
space and parameter set. The plan supplies no book reference or book line numbers for
this deliverable.

Lean declaration: `AnalysisBase.Lp.aestronglyMeasurable_gradient_sections` in
`AnalysisBase.Lp.CaratheodoryComposition`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryComposition`

**Lean:** `AnalysisBase.Lp.aestronglyMeasurable_gradient_sections`, in `AnalysisBase.Lp.CaratheodoryComposition`

```lean
AnalysisBase.Lp.aestronglyMeasurable_gradient_sections.{u_1, u_2} {Ω : Type u_1} {M : Type u_2}
  [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {d : ℕ}
  {H : Ω → EuclideanSpace ℝ (Fin d) → M → ℝ}
  {D : Ω → EuclideanSpace ℝ (Fin d) → M → EuclideanSpace ℝ (Fin d)}
  (hmeas :
    ∀ (p : EuclideanSpace ℝ (Fin d)) (m : M),
      MeasureTheory.AEStronglyMeasurable (fun z => H z p m) μ)
  (hdiff :
    ∀ᵐ (z : Ω) ∂μ,
      ∀ (p : EuclideanSpace ℝ (Fin d)) (m : M), HasGradientAt (fun q => H z q m) (D z p m) p)
  (p : EuclideanSpace ℝ (Fin d)) (m : M) : MeasureTheory.AEStronglyMeasurable (fun z => D z p m) μ
```

**Proof record:** [[AestronglyMeasurable-Gradient-Sections.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
