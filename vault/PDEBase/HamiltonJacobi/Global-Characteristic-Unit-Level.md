---
type: "theorem"
title: "Global characteristics on the unit level set of Hbar stay within bounded distance of straight lines"
summary: "In dimension two, for H homogeneous of degree k >= 1, smooth away from p = 0 with strictly convex level curves, there is C such that for p with Hbar(p) = 1 every cell solution has a global characteristic with |xi(t) - xi(0) - t DHbar(p)| <= C for all t."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_globalCharacteristic_bound_of_unit_level"]
challenge: "Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim"
task: "TRAN-LEM-G-1"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $n = 2$, and let $H$ be a [[Periodic-Coercive-Hamiltonian]], convex in $p$ and positively homogeneous of degree $k$ in $p$: $H(y, \lambda p) = \lambda^k H(y, p)$ for all $\lambda \ge 0$, $y$, $p$. Let $\overline{H}$ be its [[Effective-Hamiltonian]]. Assume $k \ge 1$, that $H$ is $C^2$ on $\mathbb{R}^2 \times (\mathbb{R}^2 \setminus \{0\})$, and that the sublevel sets $\{q : H(y, q) \le 1\}$ are strictly convex. Then there is $C$ such that for every $p$ with $\overline{H}(p) = 1$:

1. $\overline{H}$ is differentiable at $p$;
2. every continuous [[Smooth-Periodic-Function|$\mathbb{Z}^2$-periodic]] [[Cell-Solution|solution]] $v$ of the cell problem $H(y, p + Dv) = 1$ has a [[Global-Characteristic]] $\xi$ with $\lvert \xi(t) - \xi(0) - t\, D\overline{H}(p) \rvert \le C$ for all $t \in \mathbb{R}$.

## Why it matters

It is the main step of the sketch of [[Optimal-Rate-Two-Dimensions]]: a rate $C/\lvert t \rvert$ for the average velocity, uniform on the level set.

## Proof idea

Take for $\xi$ an orbit of the projected Mather set of an auxiliary smooth strictly convex Hamiltonian equal to $e^{H - 1}$ where $H \ge \frac12$; it is a global characteristic of $v$. Write $D\overline{H}(p) = (a, b)$ with, say, $a > 0$ and $b/a \in [0, 1]$. Aubry–Mather theory identifies $\xi$ with a circle homeomorphism, which gives $\lvert y(t) - \frac{b}{a} x(t) \rvert \le C$ for $\xi = (x, y)$. Along $\xi$, Euler's identity for the homogeneous $H$ gives $p \cdot (\xi(t) - \xi(0)) + v(\xi(t)) - v(\xi(0)) = kt = t\, D\overline{H}(p) \cdot p$. Combining the two controls both components.

## Fidelity

1. Tran (2021), Lemma G.1 (`lem:2d-rotation-rate`), `appendix-2d-rate.tex`, statement lines 57–62, proof lines 64–120; the appendix is a sketch, with details in Mitake, Tran and Yu.
2. Differences from the book: the hypotheses of Theorem 6.26 are the corrected ones (see [[Optimal-Rate-Two-Dimensions]], row 51 of the misprint list). The reductions the appendix makes "by approximation" (lines 19–24: smoothness away from the origin and strictly convex level curves) are hypotheses here; smoothness is taken as $C^2$ jointly in $(y, p)$, which the auxiliary Hamiltonian of the proof needs. The book's $\xi$ is a Mather orbit; the statement asserts that a global characteristic with the bound exists, which is what the later steps use. The book states before the lemma that $\overline{H}$ is $C^1$ away from the origin (line 31); differentiability on the level set is item 1.
3. Vacuity check: the hypotheses can be met ($H(y, p) = \lvert p \rvert^2$, $k = 2$, where $\overline{H}(p) = \lvert p \rvert^2$, $v = 0$ and straight lines work). The level set is nonempty by coercivity and homogeneity. No junk value occurs: the gradient of $\overline{H}$ is taken where item 1 makes it a true derivative.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim`

**Lean:** `PDEBase.HamiltonJacobi.exists_globalCharacteristic_bound_of_unit_level`, in `Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim`

```lean
PDEBase.HamiltonJacobi.exists_globalCharacteristic_bound_of_unit_level {k : ℝ}
  {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin 2)), ConvexOn ℝ Set.univ (H y)) (hk : 1 ≤ k)
  (hhom :
    ∀ (lam : ℝ), 0 ≤ lam → ∀ (y p : EuclideanSpace ℝ (Fin 2)), H y (lam • p) = lam ^ k * H y p)
  (hsmooth : ContDiffOn ℝ 2 (Function.uncurry H) (Set.univ ×ˢ {0}ᶜ))
  (hstrict : ∀ (y : EuclideanSpace ℝ (Fin 2)), StrictConvex ℝ {q | H y q ≤ 1}) :
  ∃ C,
    ∀ (p : EuclideanSpace ℝ (Fin 2)),
      PDEBase.HamiltonJacobi.effectiveHamiltonian hH p = 1 →
        DifferentiableAt ℝ (PDEBase.HamiltonJacobi.effectiveHamiltonian hH) p ∧
          ∀ (v : EuclideanSpace ℝ (Fin 2) → ℝ),
            Continuous v →
              AnalysisBase.Domains.IsPeriodic v →
                PDEBase.HamiltonJacobi.IsCellSolution H p 1 v →
                  ∃ ξ,
                    PDEBase.HamiltonJacobi.IsGlobalCharacteristic H p v ξ ∧
                      ∀ (t : ℝ),
                        ‖ξ t - ξ 0 -
                              t • gradient (PDEBase.HamiltonJacobi.effectiveHamiltonian hH) p‖ ≤
                          C
```

## Lean dependencies

- [[Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Global-Characteristic]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
