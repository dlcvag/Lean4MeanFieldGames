---
type: "theorem"
title: "Existence of a minimizer with fixed endpoints"
summary: "For a periodic Tonelli Lagrangian and T > 0, among L^2 velocities whose path goes from x0 to x1 in time T there is one of least action."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.exists_minimizer_fixedEndpoints"]
challenge: "Challenges.PDEBase.Control.PeriodicActionMinimizers"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]], $T > 0$ and $x_0, x_1 \in \mathbb{R}^n$. There is $\omega \in L^2(0, T)$ whose path from $x_0$ ([[Velocity-Path]]) ends at $x_1$ at time $T$ and such that $A_T(x_0, \omega) \le A_T(x_0, \omega')$ for every $\omega' \in L^2(0, T)$ whose path from $x_0$ ends at $x_1$ ([[Periodic-Lagrangian-Action]]). So the infimum $V(x_0)$ of [[Fixed-Endpoint-Value]] is attained.

## Why it matters

It is the classical existence theorem of the calculus of variations for fixed endpoints, and the second half of the existence of minimizers with an initial cost ([[Periodic-Action-Minimizer-Initial-Cost]]).

## Proof idea

$V(x_0)$ is finite: the action is at least $-KT$, and the straight path bounds it above. Take a minimizing sequence; its actions are bounded, so [[Periodic-Action-Compactness]] gives a subsequence converging uniformly to a path with action at most $V(x_0)$; uniform convergence keeps both endpoints, since all start at $x_0$ and end at $x_1$.

## Fidelity

Tran (2021), Lemma D.2, `appendix-minimizers.tex`, lines 59–66, proof lines 100–117. The book's $x_1$ is not introduced in the statement (misprint 20); it is the fixed end point of the problem, as here.

Difference: the endpoints are points of $\mathbb{R}^n$, lifts of the book's torus points, and the paths have $L^2$ velocity (see [[Velocity-Path]]). On the torus the minimizer over all lifts of $x_0$ is obtained by also minimizing over the lift, which [[Periodic-Action-Minimizer-Initial-Cost]] does.

Vacuity check: satisfiable ($L = \frac12 |v|^2$, where the straight path is the minimizer). The actions are true integrals under the Tonelli bounds.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.PeriodicActionMinimizers`

**Lean:** `PDEBase.Control.exists_minimizer_fixedEndpoints`, in `PDEBase.Control.PeriodicActionMinimizers`

```lean
PDEBase.Control.exists_minimizer_fixedEndpoints {n : ℕ}
  {L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ} {θ : ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
  (x₀ x₁ : PDEBase.Control.Euc n) :
  ∃ ω,
    PDEBase.Control.Admissible 2 T 0 ω ∧
      PDEBase.Control.path x₀ 0 ω T = x₁ ∧
        ∀ (ω' : ℝ → PDEBase.Control.Euc n),
          PDEBase.Control.Admissible 2 T 0 ω' →
            PDEBase.Control.path x₀ 0 ω' T = x₁ →
              PDEBase.Control.lagAction L T x₀ ω ≤ PDEBase.Control.lagAction L T x₀ ω'
```

**Proof record:** [[Periodic-Action-Fixed-Endpoint-Minimizer.proof]]

## Lean dependencies

- [[Periodic-Lagrangian-Action]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Velocity-Path]]
<!-- generated:end -->
