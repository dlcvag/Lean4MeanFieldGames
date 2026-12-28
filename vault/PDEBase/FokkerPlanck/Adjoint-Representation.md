---
type: "theorem"
title: "Representation formula of the nonlinear adjoint method"
summary: "If u solves -u_t + |Du|²/2 + V = Δu and ρ solves the adjoint equation ρ_t - div(Du ρ) = Δρ, periodic in x, then ∫ u(·,0)ρ(·,0) = ∫_0^T ∫ (|Du|²/2 - V)ρ + ∫ u(·,T)ρ(·,T) (GPV Proposition 5.1, for a smooth adjoint variable)."
tags: ["pde", "hamilton-jacobi", "fokker-planck", "adjoint-method"]
aliases: []
lean: ["PDEBase.FokkerPlanck.adjoint_representation"]
challenge: "Challenges.PDEBase.FokkerPlanck.AdjointEstimates"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $u, \rho, V : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be such that $u$ and $\rho$ are $C^1$ on $\mathbb{R}^d \times [0, T]$ and, for every $t \in [0, T]$, $u(\cdot, t)$ and $\rho(\cdot, t)$ are $C^2$ and $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]) and $V(\cdot, t)$ is continuous. Suppose that on $\mathbb{R}^d \times [0, T]$, with $\partial_t$ the derivative within $[0, T]$ and $\partial_{x_i}$ the classical coordinate derivative,
$$
-\partial_t u + \tfrac12\sum_{i}(\partial_{x_i}u)^2 + V = \sum_i \partial_{x_i}^2 u, \qquad \partial_t\rho - \sum_i \partial_{x_i}\bigl(\partial_{x_i}u\,\rho\bigr) = \sum_i \partial_{x_i}^2\rho.
$$
Let $Q = (0, 1]^d$ ([[Torus-Measure]]). Then
$$
\int_Q u(x, 0)\rho(x, 0)\,dx = \int_{(0, T]}\int_Q \Bigl(\tfrac12|Du(x, t)|^2 - V(x, t)\Bigr)\rho(x, t)\,dx\,dt + \int_Q u(x, T)\rho(x, T)\,dx.
$$

## Why it matters

This is the starting point of the nonlinear adjoint method: the solution of the viscous Hamilton–Jacobi equation is represented by integrals against the adjoint density $\rho$, which replaces the method of characteristics for second-order equations. With $\rho(\cdot, 0) = \delta_{x_0}$ the left side is $u(x_0, 0)$; compare the upper bound [[Adjoint-Upper-Bound]].

## Proof idea

Differentiate $t \mapsto \int_Q u\rho$: its derivative is $\int_Q(u_t\rho + u\rho_t)$. Substitute $u_t = \frac12|Du|^2 + V - \Delta u$ and $\rho_t = \operatorname{div}(Du\,\rho) + \Delta\rho$; periodic integration by parts gives $\int_Q u\Delta\rho = \int_Q \rho\Delta u$ and $\int_Q u\operatorname{div}(Du\,\rho) = -\int_Q |Du|^2\rho$, so the derivative is $-\int_Q(\frac12|Du|^2 - V)\rho$. Integrate from $0$ to $T$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 5, (5.1), (5.2) and Proposition 5.1, printed p. 51.
2. Differences from the source:
   - **The adjoint variable is a smooth periodic solution, not the solution with Dirac initial datum.** The book's $\rho$ solves (5.2) with $\rho(\cdot, 0) = \delta_{x_0}$, and the left side is $u(x_0, 0)$. The Lean states the identity for every $C^{2,1}$ periodic solution $\rho$, with the pairing $\int_Q u(\cdot, 0)\rho(\cdot, 0)$ on the left; the Dirac case would follow by approximation, which is not formalized.
   - The book assumes $V \in C^\infty(\mathbb{T}^d \times [0, T])$ and writes $u_T$ for $u(\cdot, T)$. The Lean asks $C^1$ in $(x, t)$ and $C^2$ in $x$ for $u$ and $\rho$, only continuity in $x$ for $V$, and no sign or normalization of $\rho$.
   - The torus is modelled by periodic functions on $\mathbb{R}^d$ and integrals over the unit cell.
3. Vacuity check: the coordinate and time derivatives in the hypotheses are genuine by the regularity assumptions. The space integrals are of continuous functions on the bounded cell. The time integrand equals minus the derivative of the $C^1$ function $t \mapsto \int_Q u\rho$, so it is continuous and the time integral is not a junk value. The hypotheses are satisfiable: $u(x, t) = a - ct$, $V = -c$, $\rho = 1$ solve both equations, and the identity reads $a = cT + (a - cT)$. The conclusion is not implied by the hypotheses trivially: it is the integrated form of the duality between the two equations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.AdjointEstimates`

**Lean:** `PDEBase.FokkerPlanck.adjoint_representation`, in `PDEBase.FokkerPlanck.AdjointEstimates.Representation`

```lean
PDEBase.FokkerPlanck.adjoint_representation {d : ℕ} {T : ℝ} (hT : 0 < T)
  {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
  (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => u (x, t))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (x, t))
  (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
  (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => ρ (x, t))
  (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => ρ (x, t))
  (hVx : ∀ t ∈ Set.Icc 0 T, Continuous fun x => V (x, t))
  (h_hj :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
              (∑ i, AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x ^ 2) / 2 +
            V (x, t) =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i fun y => u (y, t)) x)
  (h_adj :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (fun y => AnalysisBase.Domains.partialDeriv i (fun z => u (z, t)) y * ρ (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i fun y => ρ (y, t)) x) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, u (x, 0) * ρ (x, 0) =
    (∫ (t : ℝ) in Set.Ioc 0 T,
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          ((∑ i, AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x ^ 2) / 2 - V (x, t)) *
            ρ (x, t)) +
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, u (x, T) * ρ (x, T)
```

**Proof record:** [[Adjoint-Representation.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
