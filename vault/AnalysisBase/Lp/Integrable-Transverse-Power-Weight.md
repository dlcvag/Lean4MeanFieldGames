---
type: "theorem"
title: "Integrability of the transverse power weight on R^(d-1)"
summary: "For d ≥ 1 and δ > 0 the function (1 + ‖y‖)^(-(d-1) - δ) is Lebesgue integrable on ℝ^(d-1), including d = 1 where ℝ^0 is a point."
tags: ["analysis", "measure-theory", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.integrable_one_add_norm_rpow_neg_sub_one"]
challenge: "Challenges.AnalysisBase.Lp.HyperplaneSplitting"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\ge1$ and $\delta>0$. Then $y\mapsto(1+\|y\|)^{-(d-1)-\delta}$ is Lebesgue integrable on $\mathbb{R}^{d-1}$. For $d=1$ the space $\mathbb{R}^0$ is a point and the function is the constant $1$.

## Why it matters

This is the transverse decay needed after splitting an integral along a direction as in [[Orthogonal-Hyperplane-Splitting]]; it is uniform in $d$.

## Proof idea

Mathlib's `integrable_one_add_norm` gives integrability of $(1+\|y\|)^{-r}$ on a finite-dimensional normed space for $r>\dim$, here $r=(d-1)+\delta$ with $\dim=d-1$; this covers $d=1$ too.

## Fidelity

No printed source is cited, so this is a project lemma, a restatement of Mathlib's Japanese bracket estimate in the exponent form needed here. The Lean statement uses `EuclideanSpace ℝ (Fin (d - 1))` with Lebesgue measure and exponent `-((d - 1 : ℕ) : ℝ) - δ`, with hypotheses $1\le d$ and $0<\delta$, as printed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.HyperplaneSplitting`

**Lean:** `AnalysisBase.Lp.integrable_one_add_norm_rpow_neg_sub_one`, in `AnalysisBase.Lp.HyperplaneSplitting`

```lean
AnalysisBase.Lp.integrable_one_add_norm_rpow_neg_sub_one {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
  MeasureTheory.Integrable (fun y => (1 + ‖y‖) ^ (-↑(d - 1) - δ)) MeasureTheory.volume
```

**Proof record:** [[Integrable-Transverse-Power-Weight.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
