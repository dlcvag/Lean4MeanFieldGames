---
type: "theorem"
title: "Power of a sum with the constant 2^s"
summary: "For x, y, s at least 0, (x+y)^s is at most 2^s (x^s + y^s)."
tags: ["analysis", "inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.add_rpow_le_two_rpow_mul"]
challenge: "Challenges.AnalysisBase.Lp.RpowElementary"
task: "REAL-RPOW-ELEMENTARY-INEQUALITIES"
sources: []
authored_by: ["claude"]
---

## Statement

For all real $x,y,s\ge0$, $(x+y)^s\le 2^s\,(x^s+y^s)$.

## Why it matters

It splits a growth condition on a sum into growth conditions on the summands, for every exponent $s\ge0$ and not only $s\ge1$, which is the range of the sharp Mathlib estimate `Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg`. The three-term version is [[Add-Add-Rpow-Le-Three-Rpow-Mul]].

## Proof idea

Bound $x+y\le 2\max(x,y)$, then $\max(x,y)^s\le x^s+y^s$.

## Fidelity

The constant $2^s$ is not sharp for $s\ge1$ (where Mathlib has $2^{s-1}$) and for $s\le1$ (where the constant is $1$); it is the uniform bound, valid for all $s\ge0$. All quantities are nonnegative, so `Real.rpow` has no junk values. A project lemma, adapted from the author's formalization of a paper on a mean field game system.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RpowElementary`

**Lean:** `AnalysisBase.Lp.add_rpow_le_two_rpow_mul`, in `AnalysisBase.Lp.RpowElementary`

```lean
AnalysisBase.Lp.add_rpow_le_two_rpow_mul {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
  (x + y) ^ s ≤ 2 ^ s * (x ^ s + y ^ s)
```

**Proof record:** [[Add-Rpow-Le-Two-Rpow-Mul.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
