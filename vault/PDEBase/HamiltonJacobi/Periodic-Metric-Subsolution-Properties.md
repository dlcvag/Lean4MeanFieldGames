---
type: "theorem"
title: "Properties of S(x, y) on the torus"
summary: "For H periodic, coercive and convex in p, and c = H̄(0): x ↦ S(x, y) is Lipschitz and periodic, vanishes at y, solves H(x, Du) = c off y + Z^n, and is the largest Lipschitz periodic subsolution there vanishing at y; and S satisfies the triangle inequality."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Theorem 7.31 of Tran"]
lean: ["PDEBase.HamiltonJacobi.periodicMetricSubsolution_properties"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AubrySet"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-31-METRIC-TORUS"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]] (continuous, $\mathbb{Z}^n$-periodic in $x$, and coercive in $p$ uniformly in $x$) with $p \mapsto H(x, p)$ convex for every $x$, and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Let $S$ be the [[Periodic-Metric-Subsolution]] of $H$ at level $c$, and for $y \in \mathbb{R}^n$ let $\Omega_y = \{x \in \mathbb{R}^n : x \ne y + k \text{ for every } k \in \mathbb{Z}^n\}$, the lift of $\mathbb{T}^n \setminus \{y\}$. Then:

1. For every $y \in \mathbb{R}^n$, $x \mapsto S(x, y)$ is Lipschitz and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]].
2. For every $y$, $S(y, y) = 0$.
3. For every $y$, $x \mapsto S(x, y)$ is a [[Static-Viscosity-Solution]] of $H(x, Du) - c = 0$ on $\Omega_y$.
4. For every $y$ and every Lipschitz, $\mathbb{Z}^n$-periodic $w : \mathbb{R}^n \to \mathbb{R}$ that is a [[Static-Viscosity-Subsolution]] of $H(x, Dw) - c = 0$ on $\Omega_y$ and has $w(y) = 0$, $w(x) \le S(x, y)$ for every $x$.
5. For all $x, y, z \in \mathbb{R}^n$, $S(x, z) \le S(x, y) + S(y, z)$.

## Why it matters

It is the torus version of Chapter 2's metric function ([[Metric-Subsolution-Function]], [[Metric-Subsolution-Triangle-Inequality]]), and the object from which the [[Projected-Aubry-Set]] is defined. Every later result of the section uses it: the Aubry set is closed because limits of $S(\cdot, y_k)$ are bounded below by $S(\cdot, y)$ through the triangle inequality ([[Projected-Aubry-Set-Compact]]), and maximality gives $u(x) \le u(y) + S(x, y)$ in [[Aubry-Set-Representation-Formula]].

## Proof idea

The book refers to Theorem 2.45 and gives no separate proof. That proof transfers. Coercivity gives a common Lipschitz constant $C$ for all members of the class (a subsolution has $\lvert p\rvert \le C$ on its superdifferentials), so the differences $v(x) - v(y)$ are bounded by $C\sqrt{n}$ by periodicity, the set is nonempty at $c = \overline{H}(0)$, and $S(\cdot, y)$ is $C$-Lipschitz, periodic, and a subsolution as a supremum of subsolutions (Lemma 1.29). The supersolution property on $\Omega_y$ is the Perron argument: if a test function touched $S(\cdot, y)$ from below at $x_0 \notin y + \mathbb{Z}^n$ with $H(x_0, D\phi(x_0)) < c$, raising $S(\cdot, y)$ near $x_0$ and its translates would give a larger periodic subsolution vanishing at $y$. Maximality: by convexity a Lipschitz subsolution on $\Omega_y$ is a subsolution on $\mathbb{R}^n$ (as in Remark 2.40), so $w(x) = w(x) - w(y) \le S(x, y)$. The triangle inequality: $x \mapsto S(x, y) + S(y, z)$ dominates $v(x) - v(z)$ for each $v$, since $v(x) - v(y) \le S(x, y)$ and $v(y) - v(z) \le S(y, z)$.

## Fidelity

1. Tran (2021), Theorem 7.31, label `thm: properties of metric problem in T^n`, `chapter-weakkam.tex`, lines 1487–1505, with the definition of $S$ at lines 1474–1477.
2. Differences from the book:
   - The hypotheses are those of Remark 7.34 (lines 1576–1584): $H$ continuous, convex in $p$ and coercive uniformly in $x$, here with the periodicity in $x$ that the torus setting needs, in place of the book's `eq: H weak KAM` (owner's decision 9 of 13 December 2026). The book's level $\overline{H}(0)$ is a number $c$ at which the cell problem at $0$ has a continuous periodic solution, which forces $c = \overline{H}(0)$ ([[Cell-Constant-Uniqueness]]); a challenge cannot name the effective Hamiltonian, whose definition needs a proof of the hypotheses (owner's decision 2).
   - "$x \mapsto S(x, y)$ is Lipschitz" on $\mathbb{T}^n$ is stated as Lipschitz and periodic on $\mathbb{R}^n$. Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, and subsets of $\mathbb{T}^n$ are given by their $\mathbb{Z}^n$-invariant lifts in $\mathbb{R}^n$.
   - "The maximal solution of `eq:metric pb`" is read as maximal among the Lipschitz periodic subsolutions on $\mathbb{T}^n \setminus \{y\}$ vanishing at $y$, as Chapter 2's Corollary 2.41 reads Theorem 2.45 ([[Maximal-Subsolution-Global-Characterization]]). This is stronger than maximality among solutions, and with the solution property it implies it.
   - The triangle inequality is written $S(x, z) \le S(x, y) + S(y, z)$, the book's display read from right to left.
   - Theorem 7.31 is one statement in two parts; it is one conjunction here.
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$ and $c = 0$, witnessed by the solution $v = 0$; there the [[Periodic-Metric-Subsolution]] is $S \equiv 0$, every point is in the [[Projected-Aubry-Set]], and the conclusion is not trivial in general. For a less trivial instance, take $n = 1$ and $H(x, p) = \lvert p\rvert - V(x)$ with $V$ as in [[Projected-Aubry-Set-Norm-Minus-Potential]].
4. Misprints: row 16 of `paper_registry/misprints/Tran2021.md`: the theorem reuses the equation labels `eq:metric pb` and `eq: triangle ineq` of Theorem 2.45. The formal statement writes the equations out.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AubrySet`

**Lean:** `PDEBase.HamiltonJacobi.periodicMetricSubsolution_properties`, in `PDEBase.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.periodicMetricSubsolution_properties {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant H 0 c) :
  (∀ (y : EuclideanSpace ℝ (Fin n)),
      ((∃ K, LipschitzWith K fun x => PDEBase.HamiltonJacobi.periodicMetricSubsolution H c x y) ∧
          AnalysisBase.Domains.IsPeriodic fun x =>
            PDEBase.HamiltonJacobi.periodicMetricSubsolution H c x y) ∧
        PDEBase.HamiltonJacobi.periodicMetricSubsolution H c y y = 0 ∧
          (PDEBase.HamiltonJacobi.IsStaticViscositySolution
              {x | ∀ (k : Fin n → ℤ), x ≠ y + WithLp.toLp 2 fun i => ↑(k i)}
              (fun x x_1 p => H x p - c) fun x =>
              PDEBase.HamiltonJacobi.periodicMetricSubsolution H c x y) ∧
            ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ),
              (∃ K, LipschitzWith K w) →
                AnalysisBase.Domains.IsPeriodic w →
                  PDEBase.HamiltonJacobi.IsStaticViscositySubsolution
                      {x | ∀ (k : Fin n → ℤ), x ≠ y + WithLp.toLp 2 fun i => ↑(k i)}
                      (fun x x_1 p => H x p - c) w →
                    w y = 0 →
                      ∀ (x : EuclideanSpace ℝ (Fin n)),
                        w x ≤ PDEBase.HamiltonJacobi.periodicMetricSubsolution H c x y) ∧
    ∀ (x y z : EuclideanSpace ℝ (Fin n)),
      PDEBase.HamiltonJacobi.periodicMetricSubsolution H c x z ≤
        PDEBase.HamiltonJacobi.periodicMetricSubsolution H c x y +
          PDEBase.HamiltonJacobi.periodicMetricSubsolution H c y z
```

**Proof record:** [[Periodic-Metric-Subsolution-Properties.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Metric-Subsolution]]
- [[Smooth-Periodic-Function]]
- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
<!-- generated:end -->
