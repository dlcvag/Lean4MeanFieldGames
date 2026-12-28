---
type: "theorem"
title: "Measurable sections at every nonnegative density"
summary: "Joint measurability and almost-everywhere continuity recover every fixed momentum-density section."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density"]
challenge: "Challenges.AnalysisBase.Lp.CaratheodoryComposition"
task: "AESTRONGLYMEASURABLE-SECTIONS-NONNEGATIVE-DENSITY"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $(\Omega,\mu)$ be an $s$-finite measure space, meaning that $\mu$ is a countable sum
of finite measures, and let $d\in\mathbb N$. Write $P=\mathbb R^d\times[0,\infty)$,
where $\mathbb R^d$ has its Euclidean norm, and equip $P$ with the product $\nu$ of
Lebesgue measure on $\mathbb R^d$ and relative Lebesgue measure on $[0,\infty)$.
Let $H:\Omega\times P\to\mathbb R$ be almost everywhere strongly measurable for
$\mu\otimes\nu$. Suppose $H(z,\cdot)$ is continuous on all of $P$ for $\mu$-almost
every $z$. Then for every $v\in P$, including parameters with density zero,
the section $z\mapsto H(z,v)$ is almost everywhere strongly measurable for $\mu$.

## Why it matters

It recovers the measurable parameter sections needed by Caratheodory composition from
the paper's joint Lebesgue-measurability convention, including the boundary $m=0$.

## Proof idea

Fubini gives measurable sections for almost every parameter. Relative Lebesgue measure
has full support, so these good parameters form a dense set. Approach any fixed parameter
by a sequence from that set and use the almost-everywhere continuity of $H$ and closure
of almost-everywhere strong measurability under pointwise limits.

## Fidelity

This is a project lemma: no source prints this statement. The source named below is cited only for the context in which the result is used, and it does not state the result.

Source: Gomes–Üçer, `main.tex`, line 206 (`prob.mfg`), as recorded in
`GU_EARLY_PLAN.md`, section 5, deliverable M1. This is an explicit measure-theoretic
adapter for the source convention, not a separately numbered paper theorem. The
formal measure on nonnegative density is
`Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume`; no default measure on `ℝ≥0` is assumed.
The planned $s$-finiteness hypothesis is retained exactly. The relative product convention
and recovery at density zero follow the plan's owner points 1–2. The result is stated on
a general measure space rather than only the paper's cylinder. The plan supplies no book
reference or book line numbers for this deliverable.

Lean declaration: `AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density` in
`AnalysisBase.Lp.CaratheodoryComposition`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryComposition`

**Lean:** `AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density`, in `AnalysisBase.Lp.CaratheodoryComposition`

```lean
AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.SFinite μ] {d : ℕ}
  {H : Ω → EuclideanSpace ℝ (Fin d) × NNReal → ℝ}
  (hmeas :
    MeasureTheory.AEStronglyMeasurable (fun z => H z.1 z.2)
      (μ.prod
        (MeasureTheory.volume.prod
          (MeasureTheory.Measure.comap (fun m => ↑m) MeasureTheory.volume))))
  (hcont : ∀ᵐ (z : Ω) ∂μ, Continuous (H z)) (v : EuclideanSpace ℝ (Fin d) × NNReal) :
  MeasureTheory.AEStronglyMeasurable (fun z => H z v) μ
```

**Proof record:** [[AestronglyMeasurable-Sections-Nonnegative-Density.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
