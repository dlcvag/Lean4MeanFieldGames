---
type: "theorem"
title: "Periodic functions and finite sums of periodic functions are almost periodic"
summary: "A bounded uniformly continuous function that is (sZ)^n-periodic for some s > 0 is almost periodic, and so is a finite sum of such functions with different periods."
tags: ["analysis", "functional-analysis", "homogenization"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_of_periodic_scale", "AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_of_isPeriodic", "AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_sum_of_periodic_scale"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.AlmostPeriodic"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $V : \mathbb{R}^n \to \mathbb{R}$ be bounded and continuous. Almost periodicity is in the sense of [[Almost-Periodic-Function]].

1. (Period $s$.) Let $s > 0$. If $V$ is uniformly continuous and $V(x + s k) = V(x)$ for every $k \in \mathbb{Z}^n$ and $x \in \mathbb{R}^n$, then $V$ is almost periodic.
2. (Period $1$.) If $V$ is uniformly continuous and $\mathbb{Z}^n$-periodic in the sense of [[Smooth-Periodic-Function]] ($V(x + k) = V(x)$ for $k \in \mathbb{Z}^n$), then $V$ is almost periodic.
3. (Finite sums.) Let $s$ be a finite index set and, for each $i \in s$, let $V_i : \mathbb{R}^n \to \mathbb{R}$ be bounded, continuous and uniformly continuous, with $V_i(x + s_i k) = V_i(x)$ for every $k \in \mathbb{Z}^n$ and $x$, for some period $s_i > 0$. Then $\sum_{i \in s} V_i$ is almost periodic. The periods $s_i$ may differ and need not be commensurable.

## Why it matters

These are the examples that motivate Chapter 5: almost periodic coefficients contain all periodic ones, and also quasi-periodic ones such as $\cos y + \cos(\sqrt 2\, y)$, which is not periodic. The quasi-periodic Hamiltonian of [[Quasi-Periodic-Hamiltonian-Example]] is built from part 3.

## Proof idea

For part 1, write a translation vector $z = s k + r$ with $k \in \mathbb{Z}^n$ and $r \in [0, s)^n$. By periodicity $V(\cdot + z) = V(\cdot + r)$, so the translates are the image of the compact cube $[0, s]^n$ under $r \mapsto V(\cdot + r)$, which is continuous into $C_b(\mathbb{R}^n)$ because $V$ is uniformly continuous. A continuous image of a compact set is compact, so the closure of the translates is compact. Part 2 is part 1 with $s = 1$. Part 3 follows from part 1 and the closure of almost periodic functions under finite sums: the translates of a sum lie in the image of the product of the compact closures under addition, which is compact.

## Fidelity

Tran (2021), Example 5.2, `chapter-almostperiodic.tex`, lines 69–91: item 1 (lines 72–82) is part 2 here, with the book's proof by sequences; item 2 (lines 84–90) is part 3, which the book leaves as "a similar argument". Differences:

- The book's item 1 takes $V \in \mathrm{BUC}(\mathbb{R}^n)$; the Lean takes $V$ bounded continuous and uniformly continuous, which is the same. Part 1, with an arbitrary period $s > 0$, is the general form of the book's item 1 that item 2 needs.
- In item 2 the book says only that each $V_i$ is $(s_i \mathbb{Z})^n$-periodic. The Lean also asks each $V_i$ to be bounded and uniformly continuous. This is implicit in the book, which works in $\mathrm{BUC}$, and automatic for a continuous periodic function.
- The proof is direct (compact image of a cube) rather than through sequences of translates; the statements are the book's.

Vacuity check: the hypotheses are satisfiable, for example by $V = 0$ or by $V(x) = \cos(2\pi x_1)$, and the conclusion is not trivial, since a bounded uniformly continuous function need not be almost periodic ([[Almost-Periodic-Function]]). No derivative, integral or division with a junk value occurs; an empty index set gives the zero function, which is almost periodic.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.AlmostPeriodic`

**Lean:** `AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_of_periodic_scale`, in `AnalysisBase.FunctionalAnalysis.AlmostPeriodic`

```lean
AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_of_periodic_scale {n : ℕ} {s : ℝ} (hs : 0 < s)
  {V : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ} (huc : UniformContinuous ⇑V)
  (hper :
    ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      V (x + WithLp.toLp 2 fun i => s * ↑(k i)) = V x) :
  AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic V
```

**Proof record:** [[Periodic-Functions-Almost-Periodic.proof]]

## Lean dependencies

- [[Almost-Periodic-Function]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
