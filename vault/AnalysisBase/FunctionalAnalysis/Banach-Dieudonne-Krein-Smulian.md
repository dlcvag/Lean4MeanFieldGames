---
type: "theorem"
title: "Banach-Dieudonne-Krein-Smulian Theorem"
summary: "A convex subset of the continuous dual of a real Banach space is weak-* closed if and only if its intersection with every closed ball around the origin is weak-* closed."
tags: ["analysis", "functional-analysis", "banach-spaces", "weak-star", "convex"]
aliases: ["Brezis Theorem 3.33", "Krein-Smulian Theorem", "Banach-Dieudonne Theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.banach_dieudonne_krein_smulian"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.KreinSmulian"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space and let $C \subseteq E'$ be a convex subset of its continuous dual. Then the following three conditions are equivalent:
- $C$ is closed in the weak-* topology $\sigma(E', E)$;
- for every real $r \in \mathbb{R}$, $C \cap \overline{B}_{E'}(0, r)$ is closed in the weak-* topology $\sigma(E', E)$;
- for every natural number $n \in \mathbb{N}$, $C \cap \overline{B}_{E'}(0, n)$ is closed in the weak-* topology $\sigma(E', E)$.

## Why it matters

The Krein–Šmulian theorem reduces checking weak-* closedness of an unbounded convex set (or subspace) in $E'$ to checking weak-* closedness on norm-bounded balls, where Banach–Alaoglu compactness applies.

## Proof idea

Since every closed ball $\overline{B}_{E'}(0, r)$ is weak-* compact (hence weak-* closed), weak-* closedness of $C$ immediately passes to $C \cap \overline{B}_{E'}(0, r)$. Conversely, assuming $C \cap \overline{B}_{E'}(0, n)$ is weak-* closed for all $n \in \mathbb{N}$ and translating an exterior point $f_0 \notin C$ to $0$, an inductive finite-subset construction in $E$ (via compactness of balls and geometric Hahn–Banach in the weak-* topology) builds a sequence in $E$ tending to $0$ whose polar neighborhood separates $0$ from $C - f_0$.

## Fidelity

This is Brezis (2011), Theorem 3.33 (Banach–Dieudonné–Krein–Šmulian), printed p. 79. Weak-* closedness of a subset $S \subseteq E'$ is written as `IsClosed (WeakDual.toStrongDual ⁻¹' S)` in `WeakDual ℝ E`, and the equivalence is stated as a conjunction of two `↔` equivalences (for real radii `r : ℝ` and natural radii `n : ℕ`). Vacuity check: holds for any convex subset of `StrongDual ℝ E` for any real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.KreinSmulian`

**Lean:** `AnalysisBase.FunctionalAnalysis.banach_dieudonne_krein_smulian`, in `AnalysisBase.FunctionalAnalysis.KreinSmulian`

```lean
AnalysisBase.FunctionalAnalysis.banach_dieudonne_krein_smulian.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {C : Set (StrongDual ℝ E)}
  (hC : Convex ℝ C) :
  (IsClosed (⇑WeakDual.toStrongDual ⁻¹' C) ↔
      ∀ (r : ℝ), IsClosed (⇑WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 r))) ∧
    (IsClosed (⇑WeakDual.toStrongDual ⁻¹' C) ↔
      ∀ (n : ℕ), IsClosed (⇑WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 ↑n)))
```

**Proof record:** [[Banach-Dieudonne-Krein-Smulian.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
