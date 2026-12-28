---
type: "theorem"
title: "For k > 1 every cell solution has a global characteristic within bounded distance of a straight line"
summary: "In dimension two, for H homogeneous of degree k > 1, smooth away from p = 0 with strictly convex level curves, there is C such that for every p_0 every cell solution at p_0 has a global characteristic with |xi(t) - xi(0) - t DHbar(p_0)| <= C."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_globalCharacteristic_bound"]
challenge: "Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim"
task: "TRAN-LEM-G-2"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $n = 2$, and let $H$ be a [[Periodic-Coercive-Hamiltonian]], convex in $p$ and positively homogeneous of degree $k$ in $p$: $H(y, \lambda p) = \lambda^k H(y, p)$ for all $\lambda \ge 0$, $y$, $p$. Let $\overline{H}$ be its [[Effective-Hamiltonian]]. Assume $k > 1$, that $H$ is $C^2$ on $\mathbb{R}^2 \times (\mathbb{R}^2 \setminus \{0\})$, and that the sublevel sets $\{q : H(y, q) \le 1\}$ are strictly convex. Then there is $C$ such that for every $p_0 \in \mathbb{R}^2$:

1. $\overline{H}$ is differentiable at $p_0$;
2. every continuous [[Smooth-Periodic-Function|$\mathbb{Z}^2$-periodic]] [[Cell-Solution|solution]] $v_0$ of the cell problem $H(y, p_0 + Dv_0) = \overline{H}(p_0)$ has a [[Global-Characteristic]] $\xi_0$ with $\lvert \xi_0(t) - \xi_0(0) - t\, D\overline{H}(p_0) \rvert \le C$ for all $t \in \mathbb{R}$.

## Why it matters

It extends [[Global-Characteristic-Unit-Level]] from the level set $\overline{H} = 1$ to every $p_0$, which is what the rate argument of [[Optimal-Rate-Two-Dimensions]] needs for $k > 1$.

## Proof idea

If $\overline{H}(p_0) = 0$ then $p_0 = 0$ by coercivity and homogeneity, $D\overline{H}(0) = 0$, and a constant curve at a point where $Dv_0 = 0$ works. Otherwise write $p_0 = \lambda p$ with $\overline{H}(p) = 1$ and $\lambda > 0$. Then $\lambda v$ solves the cell problem at $p_0$ when $v$ solves it at $p$, and by homogeneity a global characteristic for $p$, reparametrized in time by the factor $\lambda^{k - 1}$, is one for $p_0$; the deviation from a straight line is unchanged by reparametrization, so the constant of Lemma G.1 works.

## Fidelity

1. Tran (2021), Lemma G.2 (`lem:2d-general p`), `appendix-2d-rate.tex`, statement lines 124–135, proof lines 137–160; a sketch, with details in Mitake, Tran and Yu.
2. Misprint: the bound prints $D\overline{H}(p)$ for $D\overline{H}(p_0)$ (row 21 of `paper_registry/misprints/Tran2021.md`); the statement uses $p_0$.
3. Differences from the book: the hypotheses are those of [[Global-Characteristic-Unit-Level]]. The book says the constant is that of Lemma G.1; the statement asks only for a constant independent of $p_0$. Differentiability of $\overline{H}$ at $p_0$ is part of the conclusion, so that $D\overline{H}(p_0)$ is not a junk value.
4. Vacuity check: the hypotheses can be met ($H(y, p) = \lvert p \rvert^2$, $k = 2$). No junk value occurs.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim`

**Lean:** `PDEBase.HamiltonJacobi.exists_globalCharacteristic_bound`, in `Challenges.PDEBase.HamiltonJacobi.OptimalRateTwoDim`

```lean
PDEBase.HamiltonJacobi.exists_globalCharacteristic_bound {k : ℝ}
  {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin 2)), ConvexOn ℝ Set.univ (H y)) (hk : 1 < k)
  (hhom :
    ∀ (lam : ℝ), 0 ≤ lam → ∀ (y p : EuclideanSpace ℝ (Fin 2)), H y (lam • p) = lam ^ k * H y p)
  (hsmooth : ContDiffOn ℝ 2 (Function.uncurry H) (Set.univ ×ˢ {0}ᶜ))
  (hstrict : ∀ (y : EuclideanSpace ℝ (Fin 2)), StrictConvex ℝ {q | H y q ≤ 1}) :
  ∃ C,
    ∀ (p₀ : EuclideanSpace ℝ (Fin 2)),
      DifferentiableAt ℝ (PDEBase.HamiltonJacobi.effectiveHamiltonian hH) p₀ ∧
        ∀ (v₀ : EuclideanSpace ℝ (Fin 2) → ℝ),
          Continuous v₀ →
            AnalysisBase.Domains.IsPeriodic v₀ →
              PDEBase.HamiltonJacobi.IsCellSolution H p₀
                  (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p₀) v₀ →
                ∃ ξ₀,
                  PDEBase.HamiltonJacobi.IsGlobalCharacteristic H p₀ v₀ ξ₀ ∧
                    ∀ (t : ℝ),
                      ‖ξ₀ t - ξ₀ 0 -
                            t • gradient (PDEBase.HamiltonJacobi.effectiveHamiltonian hH) p₀‖ ≤
                        C
```

## Lean dependencies

- [[Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Global-Characteristic]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
