---
type: "theorem"
title: "Representation of the gradient by the nonlinear adjoint method"
summary: "If u solves -u_t + |Du|²/2 + V = Δu and ρ solves ρ_t - div(Du ρ) = Δρ, periodic in x, then for each coordinate i, ∫ ∂_i u(·,0)ρ(·,0) = -∫_0^T ∫ ∂_i V ρ + ∫ ∂_i u(·,T)ρ(·,T) (GPV Proposition 5.4, for a smooth adjoint variable)."
tags: ["pde", "hamilton-jacobi", "fokker-planck", "adjoint-method"]
aliases: []
lean: ["PDEBase.FokkerPlanck.adjoint_gradient_representation"]
challenge: "Challenges.PDEBase.FokkerPlanck.AdjointEstimates"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$ and $i \in \{1, \dots, d\}$. Let $u$ be $C^2$ on $\mathbb{R}^d \times [0, T]$ with $u(\cdot, t)$ of class $C^3$ and $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]) for each $t \in [0, T]$; let $\rho$ be $C^1$ on $\mathbb{R}^d \times [0, T]$ with $\rho(\cdot, t)$ of class $C^2$ and periodic; and let $V(\cdot, t)$ be $C^1$ for each $t \in [0, T]$. Suppose $u$ and $\rho$ solve, on $\mathbb{R}^d \times [0, T]$,
$$
-\partial_t u + \tfrac12|Du|^2 + V = \Delta u, \qquad \partial_t\rho - \sum_j\partial_{x_j}\bigl(\partial_{x_j}u\,\rho\bigr) = \Delta\rho,
$$
with classical coordinate derivatives and the time derivative within $[0, T]$. With $Q = (0, 1]^d$ ([[Torus-Measure]]),
$$
\int_Q \partial_{x_i}u(x, 0)\,\rho(x, 0)\,dx = -\int_{(0, T]}\int_Q \partial_{x_i}V(x, t)\,\rho(x, t)\,dx\,dt + \int_Q \partial_{x_i}u(x, T)\,\rho(x, T)\,dx.
$$

## Why it matters

With $\rho(\cdot, 0) = \delta_{x_0}$ this represents $D_{x_i}u(x_0, 0)$ by $D_{x_i}V$ and the terminal datum, so a bound on $DV$ and $Du(\cdot, T)$ gives a Lipschitz bound for $u$ by the adjoint method; it is the derivative counterpart of [[Adjoint-Representation]].

## Proof idea

Differentiate the equation of $u$ in $x_i$: $w = \partial_{x_i}u$ solves $-w_t + Du \cdot Dw + \partial_{x_i}V = \Delta w$ (mixed derivatives commute, $u$ being $C^2$ in $(x, t)$ and $C^3$ in $x$). Then $\frac{d}{dt}\int_Q w\rho = \int_Q(w_t\rho + w\rho_t)$, and periodic integration by parts with the adjoint equation cancels the transport and diffusion terms, leaving $\int_Q\partial_{x_i}V\,\rho$. Integrate from $0$ to $T$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 5, Proposition 5.4, printed p. 52.
2. Differences from the source:
   - **The adjoint variable is a smooth periodic solution, not the solution with Dirac initial datum**; the left side is the pairing $\int_Q \partial_{x_i}u(\cdot, 0)\rho(\cdot, 0)$ in place of $D_{x_i}u(x_0, 0)$.
   - The book assumes $V$ smooth; the Lean asks $u \in C^2$ jointly and $C^3$ in $x$, $\rho \in C^1$ jointly and $C^2$ in $x$, and $V(\cdot, t) \in C^1$. No sign or normalization of $\rho$ is assumed.
3. Vacuity check: all derivatives in the hypotheses and the conclusion are genuine by the regularity assumptions; the space integrals are of continuous functions over the bounded cell, and the time integrand is minus the derivative of the $C^1$ function $t \mapsto \int_Q\partial_{x_i}u\,\rho$, hence continuous, so no junk value enters. Satisfiable: $u = a - ct$, $V = -c$, $\rho = 1$ (both sides $0$); more generally any smooth periodic solution pair.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.AdjointEstimates`

**Lean:** `PDEBase.FokkerPlanck.adjoint_gradient_representation`, in `PDEBase.FokkerPlanck.AdjointEstimates.ConservedQuantities`

```lean
PDEBase.FokkerPlanck.adjoint_gradient_representation {d : ℕ} {T : ℝ} (hT : 0 < T)
  {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (i : Fin d)
  (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T))
  (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 3 fun x => u (x, t))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (x, t))
  (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
  (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => ρ (x, t))
  (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => ρ (x, t))
  (hVx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 fun x => V (x, t))
  (h_hj :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
              (∑ j, AnalysisBase.Domains.partialDeriv j (fun y => u (y, t)) x ^ 2) / 2 +
            V (x, t) =
          ∑ j,
            AnalysisBase.Domains.partialDeriv j
              (AnalysisBase.Domains.partialDeriv j fun y => u (y, t)) x)
  (h_adj :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
            ∑ j,
              AnalysisBase.Domains.partialDeriv j
                (fun y => AnalysisBase.Domains.partialDeriv j (fun z => u (z, t)) y * ρ (y, t)) x =
          ∑ j,
            AnalysisBase.Domains.partialDeriv j
              (AnalysisBase.Domains.partialDeriv j fun y => ρ (y, t)) x) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      AnalysisBase.Domains.partialDeriv i (fun y => u (y, 0)) x * ρ (x, 0) =
    (-∫ (t : ℝ) in Set.Ioc 0 T,
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            AnalysisBase.Domains.partialDeriv i (fun y => V (y, t)) x * ρ (x, t)) +
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (fun y => u (y, T)) x * ρ (x, T)
```

**Proof record:** [[Adjoint-Gradient-Representation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
