---
type: "theorem"
title: "Power of a three-term sum with the constant 3^s"
summary: "For x, y, z, s at least 0, (x+y+z)^s is at most 3^s (x^s + y^s + z^s)."
tags: ["analysis", "inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.add_add_rpow_le_three_rpow_mul"]
challenge: "Challenges.AnalysisBase.Lp.RpowElementary"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

For all real $x,y,z,s\ge0$, $(x+y+z)^s\le 3^s\,(x^s+y^s+z^s)$.

## Why it matters

Growth conditions with three terms, such as a Hamiltonian bound plus two coupling bounds, need this form. It extends [[Add-Rpow-Le-Two-Rpow-Mul]].

## Proof idea

Bound $x+y+z\le 3\max(x,y,z)$ and use $\max(x,y,z)^s\le x^s+y^s+z^s$.

## Fidelity

The constant $3^s$ improves the constant $4^s$ of iterating the two-term estimate. All quantities are nonnegative. A project lemma, adapted from the author's formalization of a paper on a mean field game system.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RpowElementary`

**Lean:** `AnalysisBase.Lp.add_add_rpow_le_three_rpow_mul`, in `AnalysisBase.Lp.RpowElementary`

```lean
AnalysisBase.Lp.add_add_rpow_le_three_rpow_mul {x y z s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
  (hs : 0 ≤ s) : (x + y + z) ^ s ≤ 3 ^ s * (x ^ s + y ^ s + z ^ s)
```

**Proof record:** [[Add-Add-Rpow-Le-Three-Rpow-Mul.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
