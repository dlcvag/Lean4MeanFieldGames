---
type: "theorem"
title: "The fixed-endpoint value is lower semicontinuous"
summary: "For a periodic Tonelli Lagrangian, T > 0 and x1 fixed, the fixed-endpoint value V(x0) is lower semicontinuous in x0."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.lowerSemicontinuous_fixedEndpointValue"]
challenge: "Challenges.PDEBase.Control.PeriodicActionMinimizers"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]], $T > 0$ and $x_1 \in \mathbb{R}^n$. The function $x_0 \mapsto V(x_0)$ of [[Fixed-Endpoint-Value]], an infimum of actions over paths from $x_0$ to $x_1$ ([[Velocity-Path]]), is lower semicontinuous on $\mathbb{R}^n$.

## Why it matters

With a continuous initial cost $g$, it lets $V + g$ attain its minimum, which gives a minimizer with an initial cost ([[Periodic-Action-Minimizer-Initial-Cost]]).

## Proof idea

Let $y_k \to x_0$ and pass to a subsequence along which $V(y_k)$ tends to its lower limit. Take minimizers for $V(y_k)$ ([[Periodic-Action-Fixed-Endpoint-Minimizer]]); their actions are bounded, so [[Periodic-Action-Compactness]] gives a uniformly convergent subsequence whose limit path starts at $x_0$, ends at $x_1$, and has action at most $\liminf V(y_k)$; hence $V(x_0) \le \liminf V(y_k)$.

## Fidelity

Tran (2021), Lemma D.4, `appendix-minimizers.tex`, lines 121–123, proof lines 126–148.

Difference: $V$ is the value on $\mathbb{R}^n$ with fixed lifts of both endpoints (see [[Fixed-Endpoint-Value]]); the book's torus value is the infimum of this one over the lifts of $x_0$, and its lower semicontinuity follows from this and the periodicity of $L$, but the Lean states the $\mathbb{R}^n$ form, which is what the proof of Theorem D.1 uses.

Vacuity check: satisfiable ($L = \frac12|v|^2$, where $V(x_0) = |x_1 - x_0|^2/(2T)$). The value is a real infimum of a set bounded below, so not a junk value.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.PeriodicActionMinimizers`

**Lean:** `PDEBase.Control.lowerSemicontinuous_fixedEndpointValue`, in `PDEBase.Control.PeriodicActionMinimizers`

```lean
PDEBase.Control.lowerSemicontinuous_fixedEndpointValue {n : ℕ}
  {L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ} {θ : ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) (x₁ : PDEBase.Control.Euc n) :
  LowerSemicontinuous fun x₀ => PDEBase.Control.fixedEndpointValue L T x₀ x₁
```

**Proof record:** [[Fixed-Endpoint-Value-Lower-Semicontinuous.proof]]

## Lean dependencies

- [[Fixed-Endpoint-Value]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Velocity-Path]]
<!-- generated:end -->
