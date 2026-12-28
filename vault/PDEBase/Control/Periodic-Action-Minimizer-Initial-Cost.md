---
type: "theorem"
title: "Existence of a minimizer of the action with an initial cost"
summary: "For a periodic Tonelli Lagrangian, T > 0, x1 and a Lipschitz periodic initial cost g, some path ending at x1 minimizes the action plus g at its starting point."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.exists_minimizer_initialCost"]
challenge: "Challenges.PDEBase.Control.PeriodicActionMinimizers"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]], $T > 0$, $x_1 \in \mathbb{R}^n$, and $g : \mathbb{R}^n \to \mathbb{R}$ Lipschitz and $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]). There are $x_0 \in \mathbb{R}^n$ and $\omega \in L^2(0, T)$ whose path from $x_0$ ([[Velocity-Path]]) ends at $x_1$ at time $T$, such that
$$
A_T(x_0, \omega) + g(x_0) \le A_T(x, \omega') + g(x)
$$
for every $x \in \mathbb{R}^n$ and every $\omega' \in L^2(0, T)$ whose path from $x$ ends at $x_1$ ([[Periodic-Lagrangian-Action]]).

## Why it matters

It shows that the value function $u(x_1, T) = \inf \{ \int_0^T L(\gamma, \gamma') + g(\gamma(0)) : \gamma(T) = x_1 \}$ is attained, the starting point of the regularity theory of minimizers and of the weak KAM theory of Chapters 6 and 7.

## Proof idea

As in the book, $V + g$, with $V$ the [[Fixed-Endpoint-Value]], is lower semicontinuous ([[Fixed-Endpoint-Value-Lower-Semicontinuous]]) and attains its minimum at some $x_0$; a minimizer for $V(x_0)$ ([[Periodic-Action-Fixed-Endpoint-Minimizer]]) is then the required path. On $\mathbb{R}^n$ the compactness of the torus is replaced by the quadratic growth of $V$, $V(x_0) \ge c|x_1 - x_0|^2/T - KT$, against the linear growth of the Lipschitz $g$, so the minimum of $V + g$ is attained on a closed ball.

## Fidelity

Tran (2021), Theorem D.1, `appendix-minimizers.tex`, lines 50–53, with the problem `eq: value function u` (lines 38–43); proof lines 150–157.

Differences: the problem is on $\mathbb{R}^n$, with paths lifted from the torus and ending at a chosen lift of $x_1$. Since $g$ is periodic it takes the same value at all lifts of a starting point, so this is the torus problem; the periodicity of $g$ is a hypothesis, as the book's $g \in \mathrm{Lip}(\mathbb{T}^n)$, though the proof does not use it. The paths have $L^2$ velocity (see [[Velocity-Path]]).

Vacuity check: satisfiable ($L = \frac12|v|^2$, $g = 0$). The actions are true integrals under the Tonelli bounds.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.PeriodicActionMinimizers`

**Lean:** `PDEBase.Control.exists_minimizer_initialCost`, in `PDEBase.Control.PeriodicActionMinimizers`

```lean
PDEBase.Control.exists_minimizer_initialCost {n : ℕ}
  {L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ} {θ : ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) (x₁ : PDEBase.Control.Euc n)
  {g : PDEBase.Control.Euc n → ℝ} {Kg : NNReal} (hg : LipschitzWith Kg g)
  (_hgper : AnalysisBase.Domains.IsPeriodic g) :
  ∃ x₀ ω,
    PDEBase.Control.Admissible 2 T 0 ω ∧
      PDEBase.Control.path x₀ 0 ω T = x₁ ∧
        ∀ (x : PDEBase.Control.Euc n) (ω' : ℝ → PDEBase.Control.Euc n),
          PDEBase.Control.Admissible 2 T 0 ω' →
            PDEBase.Control.path x 0 ω' T = x₁ →
              PDEBase.Control.lagAction L T x₀ ω + g x₀ ≤ PDEBase.Control.lagAction L T x ω' + g x
```

**Proof record:** [[Periodic-Action-Minimizer-Initial-Cost.proof]]

## Lean dependencies

- [[Periodic-Lagrangian-Action]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Velocity-Path]]
<!-- generated:end -->
