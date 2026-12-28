---
type: "theorem"
title: "Oscillation of almost periodic discounted solutions vanishes in the limit"
summary: "Under the standing assumptions of Chapter 5, for bounded continuous viscosity solutions v^lambda of lambda v + H(y, p + Dv) = 0, lambda times the oscillation sup_y |v^lambda(y) - v^lambda(0)| tends to 0 as lambda tends to 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.discounted_osc_small", "PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendsto_discounted_osc"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted"
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]] and $p \in \mathbb{R}^n$. For each $\lambda > 0$ let $v^\lambda : \mathbb{R}^n \to \mathbb{R}$ be bounded, continuous, and a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $\lambda v + H(y, p + Dv) = 0$. Then

1. for every $\varepsilon > 0$ there is $\lambda_0 > 0$ such that $\lambda \lvert v^\lambda(y) - v^\lambda(0) \rvert \le \varepsilon$ for all $\lambda \in (0, \lambda_0)$ and all $y \in \mathbb{R}^n$;
2. equivalently, $\lambda \sup_{y \in \mathbb{R}^n} \lvert v^\lambda(y) - v^\lambda(0) \rvert \to 0$ as $\lambda \to 0^+$.

## Why it matters

In the periodic case the oscillation of $v^\lambda$ is bounded, by the Lipschitz bound on a compact torus. On $\mathbb{R}^n$ it may grow, and this result says it grows more slowly than $1/\lambda$. It is the step that gives the approximate correctors of [[Almost-Periodic-Cell-Constant]].

## Proof idea

The book's proof, by contradiction. If $\lambda_k \lvert v^{\lambda_k}(y_k) - v^{\lambda_k}(0) \rvert \ge \varepsilon$ along $\lambda_k \to 0$, almost periodicity gives a subsequence along which the translates $H(\cdot + y_k, \cdot)$ are uniformly Cauchy on $\mathbb{R}^n \times \overline{B}(0, R)$, with $R$ from the uniform Lipschitz bound of the $v^\lambda$. Comparison for the discounted equation bounds $\lambda \lvert v^\lambda(\cdot + s) - v^\lambda \rvert$ by the distance between $H$ and its translate by $s$, and the uniform bounds $\lvert \lambda v^\lambda \rvert \le C$ make the oscillation small, a contradiction.

## Fidelity

Tran (2021), Proposition 5.5 (`pro: AP osc`), `chapter-almostperiodic.tex`, statement lines 167–175, proof lines 178–229. Differences: the book takes $v^\lambda \in \mathrm{BUC}(\mathbb{R}^n)$, the unique such solution; the Lean asks only bounded and continuous, which is weaker, and the statement holds for every such family. The Cauchy subsequence of translates is extracted at the single radius the proof needs.

Vacuity check: for each $\lambda > 0$ a bounded continuous solution exists (`exists_discounted_solution` in the same module), so the family hypothesis can be met. The supremum in item 2 is of a bounded family (the range of $v^\lambda$ is bounded), so it is not a junk value. No derivative or integral appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.discounted_osc_small`, in `PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.discounted_osc_small {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
  {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  (hv :
    ∀ (lam : ℝ),
      0 < lam →
        Continuous (v lam) ∧
          Bornology.IsBounded (Set.range (v lam)) ∧
            PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
              (fun y r q => lam * r + H y (p + q)) (v lam))
  (ε : ℝ) :
  ε > 0 →
    ∃ lam₀ > 0,
      ∀ lam ∈ Set.Ioo 0 lam₀, ∀ (y : EuclideanSpace ℝ (Fin n)), lam * |v lam y - v lam 0| ≤ ε
```

**Proof record:** [[Almost-Periodic-Discounted-Oscillation.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
