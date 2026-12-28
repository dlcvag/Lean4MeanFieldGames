---
type: "theorem"
title: "Power of the Euclidean norm bounded by the sum of coordinate powers"
summary: "For p in Euclidean R^d and r > 0, the r-th power of the norm is at most (sqrt d)^r times the sum of |p_i|^r."
tags: ["analysis", "inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.norm_rpow_le_sum_abs_rpow"]
challenge: "Challenges.AnalysisBase.Lp.RpowElementary"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

For $p\in\mathbb R^d$ with the Euclidean norm and $r>0$, $\|p\|^r\le(\sqrt d)^r\sum_{i=1}^d|p_i|^r$.

## Why it matters

It converts growth conditions stated for the Euclidean norm of a gradient into conditions on its components, with an explicit dimensional constant $C_{d,r}=d^{r/2}$. Compare [[Pi-Norm-Rpow-Le-Sum-Abs-Rpow]].

## Proof idea

With $S=\sum_j|p_j|^r$ each $|p_i|\le S^{1/r}$, so $\|p\|^2\le d\,S^{2/r}$, that is $\|p\|\le\sqrt d\,S^{1/r}$; raise to the power $r$.

## Fidelity

Stated on `EuclideanSpace ℝ (Fin d)`. The constant is not sharp but explicit. A project lemma, adapted from the author's formalization of a paper on a mean field game system.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RpowElementary`

**Lean:** `AnalysisBase.Lp.norm_rpow_le_sum_abs_rpow`, in `AnalysisBase.Lp.RpowElementary`

```lean
AnalysisBase.Lp.norm_rpow_le_sum_abs_rpow {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {r : ℝ}
  (hr : 0 < r) : ‖p‖ ^ r ≤ √↑d ^ r * ∑ i, |p.ofLp i| ^ r
```

**Proof record:** [[Norm-Rpow-Le-Sum-Abs-Rpow.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
