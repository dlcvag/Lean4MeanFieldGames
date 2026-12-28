---
type: "theorem"
title: "The distance to the boundary solves the eikonal equation"
summary: "For an open set with nonempty boundary, the distance to the boundary is 1-Lipschitz, vanishes on the boundary and is a viscosity solution of |Du| - 1 = 0 inside the set; no smoothness of the boundary is needed."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.infDist_frontier_isStaticViscositySolution_eikonal", "PDEBase.HamiltonJacobi.infDist_frontier_isStaticViscositySolution_eikonal_of_isBounded"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EikonalDistance"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $U \subseteq \mathbb{R}^n$ be open, and write $d(x) = \inf\{\|x - y\| : y \in \partial U\}$ for the distance to the boundary $\partial U$ (the frontier of $U$), defined for all $x \in \mathbb{R}^n$.

1. If $\partial U \ne \emptyset$, then $d$ is globally $1$-Lipschitz on $\mathbb{R}^n$, $d(x) = 0$ for every $x \in \partial U$, and $d$ is a [[Static-Viscosity-Solution]] in $U$ of the eikonal equation $\|Du\| - 1 = 0$ (that is, $F(x, r, p) = \|p\| - 1$).
2. If $n > 0$ and $U$ is bounded, open and nonempty, then $\partial U$ is nonempty and the three conclusions of part 1 hold.

## Why it matters

It is the standard geometric example of a viscosity solution of the eikonal equation, with the boundary condition $u = 0$ on $\partial U$, and it is the solution selected by the viscosity framework out of the many almost-everywhere solutions. It also motivates the optimal control representation of such solutions.

## Proof idea

Lipschitz continuity and vanishing on the boundary follow from the standard facts about the distance to a set. For the subsolution property, if $p \in D^+d(x)$, testing the superdifferential inequality along $h = -tp$ for small $t > 0$ and using that $d$ is $1$-Lipschitz gives $\|p\| \le 1$. For the supersolution property, since $\partial U$ is closed and nonempty in the proper space $\mathbb{R}^n$ there is a nearest boundary point $y$ to $x$, with $d(x) = \|x - y\| > 0$ for $x \in U$. Along the segment $x + t(y - x)$ the distance satisfies $d(x + t(y - x)) \le (1 - t)\,d(x)$, and testing $p \in D^-d(x)$ along $h = t(y - x)$ and using Cauchy–Schwarz gives $\|p\| \ge 1$. Part 2 follows from part 1: in positive dimension a bounded open nonempty set is not the whole space and, by connectedness of $\mathbb{R}^n$, has a nonempty boundary.

## Fidelity

1. Tran (2021), Exercise 8 of Chapter 1 (the eighth `\begin{exe}`, label `Exercise Eikonal`), `chapter1-HJ.tex`, lines 601–611.
2. Differences from the book:
   - The book takes $U$ a bounded domain with smooth boundary and $u = \operatorname{dist}(x, \partial U)$ on $\overline{U}$, and asks to show that $u$ is Lipschitz and a viscosity solution of $\lvert Du \rvert = 1$ in $U$ with $u = 0$ on $\partial U$. The Lean needs no smoothness of the boundary: part 1 holds for any open $U$ with nonempty boundary, and part 2 for any bounded open nonempty $U$ in positive dimension. A domain (connectedness) is not needed either.
   - The Lean function is defined on all of $\mathbb{R}^n$ (it is the distance to $\partial U$ also outside $U$), and the Lipschitz statement is global; the viscosity statement is only inside $U$, where it is the book's. The book's $\overline{U}$ is not used separately, since the boundary condition is the vanishing on $\partial U$.
   - Part 2 needs $0 < n$: in $\mathbb{R}^0$ the only nonempty open set is the whole point, whose frontier is empty, so the distance to the empty set takes the Lean junk value $0$ and $0$ is not a solution of $\|p\| - 1 = 0$ ($-1 \ge 0$ fails). The first part avoids this by assuming the frontier is nonempty.
   - Uniqueness, claimed in the later exercise at lines 1023–1025, is not part of this item.
3. Vacuity check: the hypotheses are satisfiable, for example $U = B(0, 1)$ in $\mathbb{R}^n$ with $n > 0$, where $d(x) = 1 - \|x\|$ inside. The infimum $\inf\{\|x - y\| : y \in \partial U\}$ is `infDist`, which is $0$ for an empty set; the hypothesis $\partial U \ne \emptyset$ in part 1 rules this junk case out, and part 2 proves nonemptiness of the frontier from boundedness and $n > 0$. The differentials are inequality-defined sets, so there is no `fderiv` junk value. No integral and no division occurs.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Exercise 8.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalDistance`

**Lean:** `PDEBase.HamiltonJacobi.infDist_frontier_isStaticViscositySolution_eikonal`, in `PDEBase.HamiltonJacobi.EikonalDistance`

```lean
PDEBase.HamiltonJacobi.infDist_frontier_isStaticViscositySolution_eikonal {n : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hfr_ne : (frontier U).Nonempty) :
  (LipschitzWith 1 fun x => Metric.infDist x (frontier U)) ∧
    (∀ x ∈ frontier U, Metric.infDist x (frontier U) = 0) ∧
      PDEBase.HamiltonJacobi.IsStaticViscositySolution U (fun x x_1 p => ‖p‖ - 1) fun x =>
        Metric.infDist x (frontier U)
```

**Proof record:** [[Distance-To-Boundary-Eikonal.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
<!-- generated:end -->
