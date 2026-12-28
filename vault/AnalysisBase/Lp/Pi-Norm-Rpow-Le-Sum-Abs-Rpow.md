---
type: "theorem"
title: "Power of the supremum norm bounded by the sum of coordinate powers"
summary: "For p in R^d and r > 0, the r-th power of the supremum norm is at most the sum of |p_i|^r."
tags: ["analysis", "inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.pi_norm_rpow_le_sum_abs_rpow"]
challenge: "Challenges.AnalysisBase.Lp.RpowElementary"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

For $p\in\mathbb R^d$ with the supremum norm and $r>0$, $\|p\|_\infty^r\le\sum_{i=1}^d|p_i|^r$.

## Why it matters

It compares a power of a norm with a sum of coordinate powers with constant $1$, and is the base of [[Norm-Rpow-Le-Sum-Abs-Rpow]].

## Proof idea

Each $|p_i|\le S^{1/r}$ where $S=\sum_j|p_j|^r$, so $\|p\|_\infty\le S^{1/r}$; raise to the power $r$.

## Fidelity

Stated for `Fin d → ℝ`, whose norm is the supremum norm, and for $d=0$ both sides are $0$. A project lemma, adapted from the author's formalization of a paper on a mean field game system.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RpowElementary`

**Lean:** `AnalysisBase.Lp.pi_norm_rpow_le_sum_abs_rpow`, in `AnalysisBase.Lp.RpowElementary`

```lean
AnalysisBase.Lp.pi_norm_rpow_le_sum_abs_rpow {d : ℕ} (p : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
  ‖p‖ ^ r ≤ ∑ i, |p i| ^ r
```

**Proof record:** [[Pi-Norm-Rpow-Le-Sum-Abs-Rpow.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
