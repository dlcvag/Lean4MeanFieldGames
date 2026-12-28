---
type: "theorem"
title: "The projected Aubry set of |p| - V(x)"
summary: "For V continuous, Z^n-periodic, nonnegative and vanishing somewhere, and H(x, p) = |p| - V(x): H̄(0) = 0, and the projected Aubry set is the zero set of V."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Example 7.36 of Tran"]
lean: ["PDEBase.HamiltonJacobi.projectedAubrySet_norm_sub"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AubrySet"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-EX-7-36-NORM-POTENTIAL"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $V : \mathbb{R}^n \to \mathbb{R}$ be continuous, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] and nonnegative, with $V(x_0) = 0$ for some $x_0$ (so $\min V = 0$). Let $H(x, p) = \lvert p\rvert - V(x)$. Then

1. $0$ is a [[Cell-Constant]] of $H$ at $0$, that is, $\overline{H}(0) = 0$; and
2. the [[Projected-Aubry-Set]] of $H$ at level $0$ is $\{y \in \mathbb{R}^n : V(y) = 0\}$.

## Why it matters

It is the one example in the book where the Aubry set is computed exactly, and it shows that the Aubry set is where the potential is minimal: the vertices from which no strict subsolution can start. The Hamiltonian is not of Tonelli type, which is why the section is stated for general convex coercive $H$.

## Proof idea

The book says it has shown $\overline{H}(0) = 0$. One argument for part 1: $v = 0$ is a periodic subsolution at level $0$, since $H(x, 0) = -V(x) \le 0$, so $\overline{H}(0) \le 0$ by the inf-sup formula; and $\overline{H}(0) \ge \max_x \min_p H(x, p) = -\min V = 0$. A continuous periodic solution at level $0$ then exists by the cell problem theorem ([[Cell-Problem-Existence]]). For part 2, if $V(y) > 0$ then $w = 0$ is a periodic subsolution with $0 \in D^-w(y)$ and $H(y, 0) = -V(y) < 0$, so $y$ is not in the Aubry set ([[Projected-Aubry-Set-Strict-Subsolution-Characterization]]); if $V(y) = 0$, every $q$ satisfies $H(y, q) = \lvert q\rvert \ge 0$, so the supersolution test for $S(\cdot, y)$ at $y$ cannot fail, and $S(\cdot, y)$ is a solution everywhere by [[Periodic-Metric-Subsolution-Properties]].

## Fidelity

1. Tran (2021), Example 7.36, `chapter-weakkam.tex`, lines 1619–1635.
2. Differences from the book:
   - The book states the conclusion $\mathcal{A} = \{V = \min V = 0\}$ and asserts $\overline{H}(0) = 0$ with "we have shown", without a reference. Both are stated here, as one conjunction; the cell constant is part of the statement because the Aubry set is defined at the level $c$, and the level must be $\overline{H}(0)$.
   - The book cites Proposition 2.43, a statement about Chapter 2's $m_0$ on $\mathbb{R}^n$ with vertex $0$, for the torus function $S(\cdot, y)$. The argument transfers, but the citation does not apply as printed (finding 6 of the Chapter 7 proposal, `docs/proposals/TRAN-CH7-STATEMENTS.md`). The proof idea above does not use it.
   - $V \in C(\mathbb{T}^n)$ is a continuous $\mathbb{Z}^n$-periodic function on $\mathbb{R}^n$, and $\min_{\mathbb{T}^n} V = 0$ is "nonnegative and vanishing somewhere". Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, and subsets of $\mathbb{T}^n$ are given by their $\mathbb{Z}^n$-invariant lifts in $\mathbb{R}^n$.
   - No dimension hypothesis is needed: for $n = 0$ both sides are the one point of $\mathbb{R}^0$.
3. Vacuity check: the hypotheses hold for $V = 0$ (Aubry set $\mathbb{R}^n$) and for $n = 1$, $V(x) = 1 - \cos 2\pi x$ (Aubry set $\mathbb{Z}$), where the conclusion is not trivial.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AubrySet`

**Lean:** `PDEBase.HamiltonJacobi.projectedAubrySet_norm_sub`, in `PDEBase.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.projectedAubrySet_norm_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
  (hV_cont : Continuous V) (hV_per : AnalysisBase.Domains.IsPeriodic V)
  (hV_nonneg : ∀ (x : EuclideanSpace ℝ (Fin n)), 0 ≤ V x) (hV_zero : ∃ x, V x = 0) :
  PDEBase.HamiltonJacobi.IsCellConstant (fun x p => ‖p‖ - V x) 0 0 ∧
    PDEBase.HamiltonJacobi.projectedAubrySet (fun x p => ‖p‖ - V x) 0 = {y | V y = 0}
```

**Proof record:** [[Projected-Aubry-Set-Norm-Minus-Potential.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Projected-Aubry-Set]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
