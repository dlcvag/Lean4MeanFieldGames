---
type: "theorem"
title: "A power is dominated by one plus a higher power"
summary: "For x at least 0 and 0 at most a at most b, x^a is at most 1 + x^b."
tags: ["analysis", "inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.rpow_le_one_add_rpow"]
challenge: "Challenges.AnalysisBase.Lp.RpowElementary"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

For all real $x\ge0$ and $0\le a\le b$, $x^a\le 1+x^b$.

## Why it matters

It absorbs lower-order terms of a growth condition into $1+x^b$.

## Proof idea

If $x\le1$ then $x^a\le1$. If $x>1$ then $x^a\le x^b$ since the exponent increases.

## Fidelity

The hypotheses $x\ge0$ and $a\ge0$ are needed: for $x\le 1$ and $a<0$ the real power can exceed $1+x^b$. A project lemma, adapted from the author's formalization of a paper on a mean field game system.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RpowElementary`

**Lean:** `AnalysisBase.Lp.rpow_le_one_add_rpow`, in `AnalysisBase.Lp.RpowElementary`

```lean
AnalysisBase.Lp.rpow_le_one_add_rpow {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
  x ^ a ≤ 1 + x ^ b
```

**Proof record:** [[Rpow-Le-One-Add-Rpow.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
