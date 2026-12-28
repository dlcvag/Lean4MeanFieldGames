---
type: "theorem"
title: "Lr norm bounded by the integral of the r-th power"
summary: "If the integral of the r-th power of the norm of f is at most B, then the Lr norm of f is at most B to the 1/r."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.norm_le_of_integral_le"]
challenge: "Challenges.AnalysisBase.Lp.WeakLimitPairings"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

For $r>0$ and $f\in L^r(\mu;E)$ with $\int\|f\|^r\,d\mu\le B$, one has $\|f\|_{L^r}\le B^{1/r}$.

## Why it matters

It converts an integral bound, which is what an energy estimate gives, into a norm bound in the Lebesgue space, as needed to apply weak compactness. It is the inequality form of [[Lp-Norm-Rpow-Integral]].

## Proof idea

The norm is $(\int\|f\|^r)^{1/r}$ by `eLpNorm_real_eq_integral_rpow`, and $t\mapsto t^{1/r}$ is monotone on $[0,\infty)$.

## Fidelity

Valid for every $r>0$ (for $r<1$ the quantity is the quasinorm of Mathlib's `Lp`), so it needs no assumption $r\ge1$. A project lemma; the Lean proof was shortened from the GomesUcer2026 version, which proved it by unfolding the norm.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.WeakLimitPairings`

**Lean:** `AnalysisBase.Lp.norm_le_of_integral_le`, in `AnalysisBase.Lp.WeakLimitPairings`

```lean
AnalysisBase.Lp.norm_le_of_integral_le.{u_1, u_2} {Ω : Type u_1} [MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} {E : Type u_2} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
  (f : ↥(MeasureTheory.Lp E (ENNReal.ofReal r) μ)) {B : ℝ} (hB : ∫ (z : Ω), ‖↑↑f z‖ ^ r ∂μ ≤ B) :
  ‖f‖ ≤ B ^ (1 / r)
```

**Proof record:** [[Lp-Norm-Le-Of-Integral-Le.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
