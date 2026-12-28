---
type: "theorem"
title: "Paths with bounded action are equi-absolutely continuous"
summary: "For a periodic Tonelli Lagrangian, paths with action at most C have velocities bounded in L^2, a common Holder-1/2 modulus, and are equi-absolutely continuous."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.equiAbsolutelyContinuous_of_action_le"]
challenge: "Challenges.PDEBase.Control.PeriodicActionMinimizers"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, $T > 0$, $C \in \mathbb{R}$, and for each $k \in \mathbb{N}$ let $x_k \in \mathbb{R}^n$ and $\omega_k \in L^2(0, T)$ with action $A_T(x_k, \omega_k) \le C$ ([[Periodic-Lagrangian-Action]]). Let $\gamma_k$ be the path of $\omega_k$ from $x_k$ ([[Velocity-Path]]). Then there is $M \ge 0$ such that, for every $k$:

1. $\int_0^T |\omega_k|^2 \le M^2$;
2. $\int_B |\omega_k| \le M\, |B|^{1/2}$ for every measurable $B \subseteq (0, T]$;
3. $|\gamma_k(b) - \gamma_k(a)| \le M\, |b - a|^{1/2}$ for all $a, b \in [0, T]$;

and the sequence $\gamma_k$ is [[Equi-Absolutely-Continuous-Paths]] on $[0, T]$.

## Why it matters

It is the compactness estimate behind the existence of minimizers ([[Periodic-Action-Compactness]]).

## Proof idea

The quadratic lower bound $L(y, v) \ge \frac{\theta}{4}|v|^2 - K$ gives $\frac{\theta}{4} \int_0^T |\omega_k|^2 \le C + KT$. The Cauchy–Schwarz inequality then bounds $\int_B |\omega_k|$ by $M|B|^{1/2}$, which gives the Hölder bound and, summed over disjoint intervals, equi-absolute continuity.

## Fidelity

Tran (2021), Lemma D.5, `appendix-minimizers.tex`, lines 161–164, proof lines 167–178. The book states the equi-absolute continuity; the Lean also states the $L^2$, integral and Hölder bounds its proof gives.

Differences: the paths are in $\mathbb{R}^n$, lifts of the book's torus paths, with $L^2$ velocities (see [[Velocity-Path]]); the action of a lift is the action on the torus. The book's constant in the lower bound is $\theta/2$ after shrinking $\theta$; the Lean uses $\theta/4$ with the given $\theta$, which changes only $M$.

Vacuity check: satisfiable ($L = \frac12|v|^2$, $\omega_k = 0$, $C = 0$). The integrals are of functions shown integrable from admissibility, and the actions are true integrals under the Tonelli bounds.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.PeriodicActionMinimizers`

**Lean:** `PDEBase.Control.equiAbsolutelyContinuous_of_action_le`, in `PDEBase.Control.PeriodicActionCompactness`

```lean
PDEBase.Control.equiAbsolutelyContinuous_of_action_le {n : ℕ}
  {L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ} {θ : ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) {C : ℝ}
  {x : ℕ → PDEBase.Control.Euc n} {ω : ℕ → ℝ → PDEBase.Control.Euc n}
  (hω : ∀ (k : ℕ), PDEBase.Control.Admissible 2 T 0 (ω k))
  (hC : ∀ (k : ℕ), PDEBase.Control.lagAction L T (x k) (ω k) ≤ C) :
  ∃ M,
    0 ≤ M ∧
      (∀ (k : ℕ), ∫ (s : ℝ) in 0..T, ‖ω k s‖ ^ 2 ≤ M ^ 2) ∧
        (∀ (k : ℕ) (B : Set ℝ),
            MeasurableSet B →
              B ⊆ Set.Ioc 0 T →
                ∫ (s : ℝ) in B, ‖ω k s‖ ≤ M * (MeasureTheory.volume B).toReal ^ (1 / 2)) ∧
          (∀ (k : ℕ),
              ∀ a ∈ Set.Icc 0 T,
                ∀ b ∈ Set.Icc 0 T,
                  ‖PDEBase.Control.path (x k) 0 (ω k) b - PDEBase.Control.path (x k) 0 (ω k) a‖ ≤
                    M * |b - a| ^ (1 / 2)) ∧
            PDEBase.Control.EquiAbsolutelyContinuousOnInterval
              (fun k => PDEBase.Control.path (x k) 0 (ω k)) 0 T
```

**Proof record:** [[Periodic-Action-Equi-Absolute-Continuity.proof]]

## Lean dependencies

- [[Equi-Absolutely-Continuous-Paths]]
- [[Periodic-Lagrangian-Action]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Velocity-Path]]
<!-- generated:end -->
