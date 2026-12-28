---
type: "theorem"
title: "Brunn-Minkowski inequality for finite unions of boxes"
summary: "If U and V are nonempty finite families of compact coordinate boxes in R^n with pairwise disjoint interiors, then the Lebesgue measure of the Minkowski sum of their unions is at least (vol(U)^(1/n) + vol(V)^(1/n))^n, where vol is the total volume of the boxes."
tags: ["analysis", "geometric-measure", "brunn-minkowski", "project-lemma"]
aliases: []
lean: ["AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.BrunnMinkowski"
sources: []
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$. A box ([[Coordinate-Box]]) is a set $B = \prod_{i=1}^n [a_i, b_i] \subseteq \mathbb{R}^n$ with $a_i < b_i$ for every $i$, with interior $\operatorname{int} B = \prod_{i=1}^n (a_i, b_i)$ and volume $|B| = \prod_{i=1}^n (b_i - a_i)$. Let $B_1, \dots, B_p$ and $C_1, \dots, C_q$ be boxes, with $p, q \ge 1$, such that the interiors of $B_j$ and $B_k$ are disjoint for $j \ne k$, and likewise for the $C$'s. Put $U = \bigcup_j B_j$, $V = \bigcup_k C_k$, $u = \sum_j |B_j|$ and $v = \sum_k |C_k|$. Then
$$\bigl(u^{1/n} + v^{1/n}\bigr)^n \le \lambda^n\bigl(U + V\bigr),$$
where $U + V = \{x + y : x \in U,\ y \in V\}$ and $\lambda^n$ is Lebesgue measure on $\mathbb{R}^n$.

## Why it matters

This is the Brunn-Minkowski inequality in the form that is proved by a finite induction. It is the first step toward the inequality for compact sets, by approximation from outside with unions of grid boxes, and so toward the isodiametric inequality by the argument of Hadwiger and Ohmann. The project's public isodiametric inequality is proved by Steiner symmetrization instead, so nothing else in the library uses this result yet.

## Proof idea

Induction on the total number of boxes. For one box on each side the claim is the weighted arithmetic-geometric mean inequality applied to the side lengths of $B_1$ and $C_1$, using that $B_1 + C_1$ is the box with side lengths $(b_i - a_i) + (d_i - c_i)$. Otherwise some two boxes of one family are separated by a coordinate hyperplane, which splits that family into two smaller families. Moving the hyperplane in the other family changes the volume continuously, so one can cut it at the same volume ratio. The two pairs of smaller families have Minkowski sums in the two half-spaces, which overlap in a null set, and the inductive hypothesis applied to each pair adds up to the claim.

## Fidelity

This is the finite-union form for boxes with disjoint interiors (Hadwiger and Ohmann), not the inequality for arbitrary compact or measurable sets. The Lean statement uses `Fin n → ℝ` with its product Lebesgue measure and `[NeZero n]`, so $n \ge 1$. Boxes are lists of a structure `CoordBox` with strict corner inequalities, the volumes are real numbers, and the measure of the sum is in `ℝ≥0∞` compared with `ENNReal.ofReal` of the left side. For $n = 0$ the statement is not made.

No source in the project's bibliography or literature prints this result, so it is a project lemma. It is the box step of the Hadwiger–Ohmann proof of the Brunn–Minkowski inequality, which R. J. Gardner, *The Brunn–Minkowski inequality*, Bull. Amer. Math. Soc. 39 (2002), 355–405, presents; that survey is proposed for the bibliography in `bibliography/proposed.bib` and has not been checked against this statement, so the note makes no claim to follow it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.BrunnMinkowski`

**Lean:** `AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion`, in `AnalysisBase.GeometricMeasure.BrunnMinkowski`

```lean
AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion {n : ℕ} [NeZero n]
  (U V : List (AnalysisBase.GeometricMeasure.CoordBox n)) (hU : U ≠ []) (hV : V ≠ [])
  (hUp : List.Pairwise (fun B₁ B₂ => Disjoint B₁.int B₂.int) U)
  (hVp : List.Pairwise (fun B₁ B₂ => Disjoint B₁.int B₂.int) V) :
  ENNReal.ofReal
      ((AnalysisBase.GeometricMeasure.totalVol U ^ (1 / ↑n) +
          AnalysisBase.GeometricMeasure.totalVol V ^ (1 / ↑n)) ^
        n) ≤
    MeasureTheory.volume
      (AnalysisBase.GeometricMeasure.boxUnion U + AnalysisBase.GeometricMeasure.boxUnion V)
```

**Proof record:** [[Brunn-Minkowski-Box-Unions.proof]]

## Lean dependencies

- [[Coordinate-Box]]
<!-- generated:end -->
