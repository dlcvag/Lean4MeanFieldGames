---
type: "definition"
title: "Coordinate boxes and finite unions of boxes"
summary: "A compact coordinate box in R^n with positive side lengths, its open interior, its volume, and the union and total volume of a finite list of boxes."
tags: ["analysis", "geometric-measure", "project-lemma"]
aliases: []
lean: ["AnalysisBase.GeometricMeasure.CoordBox", "AnalysisBase.GeometricMeasure.CoordBox.mk", "AnalysisBase.GeometricMeasure.CoordBox.lo", "AnalysisBase.GeometricMeasure.CoordBox.hi", "AnalysisBase.GeometricMeasure.CoordBox.lt", "AnalysisBase.GeometricMeasure.CoordBox.set", "AnalysisBase.GeometricMeasure.CoordBox.int", "AnalysisBase.GeometricMeasure.CoordBox.vol", "AnalysisBase.GeometricMeasure.boxUnion", "AnalysisBase.GeometricMeasure.totalVol"]
sources: []
authored_by: ["claude"]
---

## Statement

A coordinate box in $\mathbb{R}^n$, here the space of functions $\{1, \dots, n\} \to \mathbb{R}$, is given by a lower corner $a$ and an upper corner $b$ with $a_i < b_i$ for every $i$. Its set is the closed box $\prod_{i=1}^n [a_i, b_i]$, its interior is the open box $\prod_{i=1}^n (a_i, b_i)$, and its volume is the real number $\prod_{i=1}^n (b_i - a_i)$, which is positive.

For a finite list $B_1, \dots, B_p$ of boxes, the union is $\bigcup_{j} B_j$ (the empty set for the empty list) and the total volume is $\sum_j |B_j|$ (zero for the empty list). The total volume counts each box separately, so it equals the Lebesgue measure of the union only when the interiors are pairwise disjoint, which is a hypothesis of [[Brunn-Minkowski-Box-Unions]] and not part of these definitions.

## Why it matters

These are the objects of the Brunn–Minkowski inequality for finite unions of boxes, the finite step of its classical proof.

## Fidelity

The boxes are the "boxes" of the Hadwiger–Ohmann proof of the Brunn–Minkowski inequality: compact rectangular parallelepipeds with sides parallel to the coordinate axes and nonempty interior. No source in the project's bibliography or literature prints these definitions, so this is a project definition, tagged `project-lemma`. A list rather than a finite set is used, so a box may occur twice; the theorem's disjointness hypothesis on distinct list positions then excludes repeats, since a box's interior is nonempty. Degenerate boxes, with some $a_i = b_i$, are excluded by the strict inequalities. For $n = 0$ there is one box, the single point, with volume $1$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.GeometricMeasure.CoordBox`, in `AnalysisBase.Spec.GeometricMeasure.Boxes`

```lean
AnalysisBase.GeometricMeasure.CoordBox (n : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
