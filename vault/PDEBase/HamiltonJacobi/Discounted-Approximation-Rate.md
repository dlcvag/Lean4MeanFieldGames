---
type: "theorem"
title: "Rate of the discounted approximation of the effective Hamiltonian"
summary: "Bounded continuous solutions w of lambda w + H(y, p + Dw) = 0 satisfy |lambda w + Hbar(p)| <= C lambda, and lambda w(x/lambda) solves u + H(x/lambda, p + Du) = 0 within C lambda of -Hbar(p)."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_scaled_discounted_rate"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], $p \in \mathbb{R}^n$, and $\overline{H}$ its [[Effective-Hamiltonian]].

1. There is $C \ge 0$ such that for every $\lambda > 0$ and every continuous, bounded $w : \mathbb{R}^n \to \mathbb{R}$ that is a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $\lambda w + H(y, p + Dw) = 0$,
$$
\lvert \lambda w(y) + \overline{H}(p) \rvert \le C \lambda \qquad \text{for all } y \in \mathbb{R}^n.
$$
2. There is $C \ge 0$ such that for every $\lambda > 0$ and every such $w$, the function $u(x) = \lambda w(x/\lambda)$ is a static viscosity solution on $\mathbb{R}^n$ of $u + H(x/\lambda, p + Du) = 0$, and $\lvert u(x) + \overline{H}(p) \rvert \le C \lambda$ for all $x$.

## Why it matters

Part 1 is the rate at which $-\lambda v^\lambda$ approximates $\overline{H}(p)$. Part 2 is the homogenization of the static problem with oscillating coefficients: as $\lambda \to 0$ the solutions $u^\lambda$ converge uniformly to the constant $-\overline{H}(p)$, at rate $C\lambda$.

## Proof idea

A cell solution $v$ with constant $\overline{H}(p)$ is bounded, say by $M$, and Lipschitz. Then $v - M - \overline{H}(p)/\lambda$ and $v + M - \overline{H}(p)/\lambda$ are a sub- and a supersolution of the discounted equation, and comparison ([[Static-Viscosity-Comparison-Lipschitz]], after dividing by $\lambda$) gives $\lvert w - (v - \overline{H}(p)/\lambda) \rvert \le M$, hence part 1 with $C = 2M$. Part 2 is the change of variables $x = \lambda y$ in the differentials, with part 1 at $x/\lambda$.

## Fidelity

1. Tran (2021): part 1 is the exercise `rate of convergence in cell problem`, `chapter-periodic.tex`, lines 376–382; part 2 is Corollary 4.6, label `coro: rate E-p`, lines 414–423.
2. Differences from the book:
   - The book states part 1 for the unique periodic solution $v^\lambda$ of the discounted problem, in $L^\infty(\mathbb{T}^n)$. The Lean states it for every bounded continuous solution on $\mathbb{R}^n$; since there is only one, the statements agree.
   - $C$ is nonnegative where the book says $C > 0$; it depends on $H$ and $p$, not on $\lambda$ or $w$.
   - Part 2 states that the scaled function solves the oscillating equation (the book's definition of $u^\lambda$) together with the rate. The uniform convergence to $-\overline{H}(p)$ as $\lambda \to 0$ that the corollary also states follows at once from the rate and is not a separate statement.
   - $x/\lambda$ is $\lambda^{-1} x$.
3. Vacuity check: the hypotheses are satisfiable ($w$ exists by [[Discounted-Cell-Problem]]). $C$ is chosen before $\lambda$ and $w$. $\overline{H}(p)$ is a genuine cell constant ([[Effective-Hamiltonian-Characterization]]). Division is only by $\lambda > 0$. No integral, infimum or supremum appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns these lines.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
  ∃ C,
    0 ≤ C ∧
      ∀ (lam : ℝ),
        0 < lam →
          ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ),
            Continuous w →
              Bornology.IsBounded (Set.range w) →
                PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
                    (fun y r q => lam * r + H y (p + q)) w →
                  ∀ (y : EuclideanSpace ℝ (Fin n)),
                    |lam * w y + PDEBase.HamiltonJacobi.effectiveHamiltonian hH p| ≤ C * lam
```

**Proof record:** [[Discounted-Approximation-Rate.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
