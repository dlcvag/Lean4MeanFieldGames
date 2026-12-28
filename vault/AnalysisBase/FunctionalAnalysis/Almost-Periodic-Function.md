---
type: "definition"
title: "Almost periodic function on Euclidean space"
summary: "A bounded continuous function on R^n is almost periodic if it is uniformly continuous and the family of its translates f(. + z) is relatively compact in the uniform norm."
tags: ["analysis", "functional-analysis", "homogenization"]
aliases: ["Bohr almost periodic function", "Bochner almost periodic function"]
lean: ["AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic", "AnalysisBase.FunctionalAnalysis.translate"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $f : \mathbb{R}^n \to \mathbb{R}$ be bounded and continuous, regarded as an element of the Banach space $C_b(\mathbb{R}^n)$ with the uniform norm $\|f\| = \sup_x \lvert f(x) \rvert$. For $z \in \mathbb{R}^n$ its translate is the bounded continuous function $f(\cdot + z) : x \mapsto f(x + z)$, which has the same uniform norm.

The function $f$ is *almost periodic* if

1. $f$ is uniformly continuous on $\mathbb{R}^n$, and
2. the set of translates $\{f(\cdot + z) : z \in \mathbb{R}^n\}$ is relatively compact in $C_b(\mathbb{R}^n)$: its closure in the uniform norm is compact.

## Why it matters

Almost periodic coefficients are the first step beyond periodic ones in homogenization. In Chapter 5 of Tran's book, the Hamiltonian is only almost periodic in the space variable ([[Almost-Periodic-Hamiltonian]]), and compactness of the translates replaces compactness of the torus. Periodic functions, and finite sums of periodic functions with different periods, are almost periodic ([[Periodic-Functions-Almost-Periodic]]); such sums, for instance $\cos y + \cos(\sqrt 2\, y)$, are not periodic.

## Behaviour

By Bochner's criterion the second condition says that every sequence of translates $f(\cdot + z_k)$ has a uniformly convergent subsequence, and, since $C_b(\mathbb{R}^n)$ is complete, it is equivalent to total boundedness of the set of translates. Both forms are proved in the library (`isAlmostPeriodic_iff_seq`, `isAlmostPeriodic_iff_totallyBounded`). Constants are almost periodic, and almost periodic functions form an additive group (`isAlmostPeriodic_zero`, `IsAlmostPeriodic.add`, `isAlmostPeriodic_sum`). A bounded uniformly continuous function need not be almost periodic: $f(x) = \arctan x_1$ is bounded and Lipschitz, and its translates $f(\cdot + k e_1)$, $k \in \mathbb{N}$, converge pointwise to $\pi/2$, but $\sup_x \lvert f(x + k e_1) - \pi/2 \rvert = \pi$ for every $k$, so no subsequence converges uniformly.

## Fidelity

Tran (2021), Definition 5.1, `chapter-almostperiodic.tex`, lines 58–65. The book takes $f \in \mathrm{BUC}(\mathbb{R}^n)$ and asks that the translates be relatively compact in $\mathrm{BUC}(\mathbb{R}^n)$. Differences:

- The Lean takes $f$ in `EuclideanSpace ℝ (Fin n) →ᵇ ℝ`, the bounded continuous functions with the uniform norm, and states uniform continuity as the first conjunct, so $f \in \mathrm{BUC}$ as in the book. The translates are compared in $C_b(\mathbb{R}^n)$, not in $\mathrm{BUC}(\mathbb{R}^n)$. The two are the same here: $\mathrm{BUC}$ is a closed subspace of $C_b$ with the same norm, it contains every translate of $f$, so the closure of the translates is the same in both spaces, and it is compact in one exactly when it is compact in the other.
- `translate f z` is defined as the bounded continuous function $x \mapsto f(x + z)$, built with the bound $2\|f\|$ on its oscillation (`BoundedContinuousFunction.mkOfBound`); its values are exactly $f(x + z)$ (`translate_apply`, by `rfl`), so the bound used in the construction does not enter the meaning.
- The definitions were moved unchanged into `AnalysisBase.Spec.FunctionalAnalysis.AlmostPeriodic` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Vacuity check: the predicate is satisfiable (constants, and every continuous $\mathbb{Z}^n$-periodic function, by [[Periodic-Functions-Almost-Periodic]]) and not always true (the example $\arctan x_1$ above). It involves no derivative, integral, division or supremum with a junk value: the uniform norm of a bounded continuous function is a true supremum.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic`, in `AnalysisBase.Spec.FunctionalAnalysis.AlmostPeriodic`

```lean
AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic {n : ℕ}
  (f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
