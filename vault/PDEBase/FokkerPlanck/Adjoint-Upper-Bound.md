---
type: "theorem"
title: "Upper bound of the nonlinear adjoint method"
summary: "If u solves -u_t + |Du|²/2 + V = Δu and ρ ≥ 0 solves ρ_t - div(b ρ) = Δρ for some drift b, periodic in x, then ∫ u(·,0)ρ(·,0) ≤ ∫_0^T ∫ (|b|²/2 - V)ρ + ∫ u(·,T)ρ(·,T) (GPV Proposition 5.2, for a smooth adjoint variable)."
tags: ["pde", "hamilton-jacobi", "fokker-planck", "adjoint-method"]
aliases: []
lean: ["PDEBase.FokkerPlanck.adjoint_upper_bound"]
challenge: "Challenges.PDEBase.FokkerPlanck.AdjointEstimates"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $u$ and $\rho$ be as in [[Adjoint-Representation]] ($C^1$ on $\mathbb{R}^d \times [0, T]$, $C^2$ and $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]) in $x$ for each $t \in [0, T]$), with moreover $\rho \ge 0$ there. Let $V$ be continuous on $\mathbb{R}^d \times [0, T]$, and let $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be continuous on $\mathbb{R}^d \times [0, T]$ with $b(\cdot, t)$ of class $C^1$ and periodic for each $t \in [0, T]$. Suppose that on $\mathbb{R}^d \times [0, T]$
$$
-\partial_t u + \tfrac12|Du|^2 + V = \Delta u, \qquad \partial_t\rho - \sum_i\partial_{x_i}(b_i\rho) = \Delta\rho,
$$
with classical coordinate derivatives and the time derivative within $[0, T]$. With $Q = (0, 1]^d$ ([[Torus-Measure]]),
$$
\int_Q u(x, 0)\rho(x, 0)\,dx \le \int_{(0, T]}\int_Q \Bigl(\tfrac12\|b(x, t)\|^2 - V(x, t)\Bigr)\rho(x, t)\,dx\,dt + \int_Q u(x, T)\rho(x, T)\,dx.
$$

## Why it matters

It is the stochastic control interpretation of the viscous Hamilton–Jacobi equation: any drift $b$ gives an upper bound for $u$, and $b = Du$ gives equality ([[Adjoint-Representation]]), so $Du$ is the optimal drift. With $b = 0$ it gives explicit bounds for $u$ in terms of $V$ and $u(\cdot, T)$.

## Proof idea

As in [[Adjoint-Representation]], differentiate $\int_Q u\rho$ and integrate by parts on the cell: the derivative is $-\int_Q(b \cdot Du - \frac12|Du|^2 - V)\rho$. Since $b \cdot Du - \frac12|Du|^2 \le \frac12|b|^2$ and $\rho \ge 0$, integrating from $0$ to $T$ gives the inequality.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 5, (5.3), Proposition 5.2 and (5.4), printed pp. 51–52.
2. Differences from the source:
   - **The adjoint variable is a smooth nonnegative periodic solution, not the solution with Dirac initial datum** $\tilde\rho(\cdot, 0) = \delta_{x_0}$; the left side is the pairing $\int_Q u(\cdot, 0)\rho(\cdot, 0)$ in place of $u(x_0, 0)$. Nonnegativity of $\rho$, which the book gets from the Dirac datum and Chapter 4, is a hypothesis.
   - The book does not state hypotheses on $b$; the Lean asks $b$ continuous, $C^1$ and periodic in $x$. Regularity of $u$, $\rho$, $V$ is as in [[Adjoint-Representation]], with $V$ jointly continuous.
3. Vacuity check: the derivatives in the hypotheses are genuine by the regularity assumptions; the integrands are continuous on $\mathbb{R}^d \times [0, T]$, so the space and time integrals are finite and none is a junk value. Satisfiable: $u = a - ct$, $V = -c$, $\rho = 1$, $b = 0$ (equality); with $b$ a nonzero constant vector and $\rho = 1$ the inequality is strict.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.AdjointEstimates`

**Lean:** `PDEBase.FokkerPlanck.adjoint_upper_bound`, in `PDEBase.FokkerPlanck.AdjointEstimates.Representation`

```lean
PDEBase.FokkerPlanck.adjoint_upper_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
  {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
  (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
  (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => u (x, t))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (x, t))
  (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
  (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 fun x => ρ (x, t))
  (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => ρ (x, t))
  (hρ_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc 0 T, 0 ≤ ρ (x, t))
  (hb : ContinuousOn b (Set.univ ×ˢ Set.Icc 0 T))
  (hbx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 fun x => b (x, t))
  (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => b (x, t))
  (hV : ContinuousOn V (Set.univ ×ˢ Set.Icc 0 T))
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
            ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b (y, t)).ofLp i * ρ (y, t)) x =
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i fun y => ρ (y, t)) x) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, u (x, 0) * ρ (x, 0) ≤
    (∫ (t : ℝ) in Set.Ioc 0 T,
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (‖b (x, t)‖ ^ 2 / 2 - V (x, t)) * ρ (x, t)) +
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, u (x, T) * ρ (x, T)
```

**Proof record:** [[Adjoint-Upper-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
