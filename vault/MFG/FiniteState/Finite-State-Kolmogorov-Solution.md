---
type: "definition"
title: "Finite-state Kolmogorov solution"
summary: "A trajectory solving the forward Kolmogorov ODE on a time interval with given initial data and rate matrices."
tags: ["mfg", "finite-state", "kolmogorov"]
aliases: []
lean: ["MFG.FiniteState.IsKolmogorovSolution"]
sources: ["gomesContinuousTimeFinite2013", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $Q : \mathbb{R} \to \iota \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $T \in \mathbb{R}$, and let $m : \mathbb{R} \to \iota \to \mathbb{R}$. The trajectory $m$ is a finite-state Kolmogorov solution on $[0, T]$ with rate family $Q$ and initial data $m_0$ if $m(0) = m_0$ and, for every $t \in [0, T]$ and every $i \in \iota$, the function $s \mapsto m_i(s)$ is differentiable within $[0, T]$ at $t$ with derivative
$$
\frac{d}{ds} m_i(s)\Big\rvert_{s = t} = \sum_{j \in \iota} m_j(t) Q_{ji}(t).
$$

## Why it matters

This is the finite-state forward Fokker–Planck / master equation governing the evolution of the population distribution under time-dependent transition rates $Q(t)$.

## Proof idea

This is a definition; no proof is required.

## Fidelity

Matches Gomes, Mohr, and Souza (2013), Section 2, eq. (2), p. 102, and is the finite-state counterpart of the transport equation in Gomes, Pimentel, and Voskanyan (2016), Section 1.1.2, eq. (1.17), printed p. 11. The definition does not require $Q(t)$ to be a Markov rate matrix or $m_0 \in \Delta(\iota)$; those hypotheses are added by the theorems that need them.

Vacuity check: differentiation is stated via Mathlib's `HasDerivWithinAt` on `Icc 0 T`, avoiding the vacuity of `deriv` at non-differentiable points. Constant trajectories with $Q = 0$ satisfy the predicate. Edge cases: when $T < 0$, $[0, T]$ is empty so only $m(0) = m_0$ is constrained; when $T = 0$, $[0, T] = \{0\}$ and `HasDerivWithinAt` within a singleton holds for any derivative value, so theorems using `IsKolmogorovSolution` take $0 \le T$ and handle $T = 0$ via $m(0) = m_0$. This definition currently resides in `lean/MFG/FiniteState/Basic.lean` rather than `lean/MFG/Spec/`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.IsKolmogorovSolution`, in `MFG.Spec.FiniteState.Basic`

```lean
MFG.FiniteState.IsKolmogorovSolution.{u_1} {ι : Type u_1} [Fintype ι] (Q : ℝ → ι → ι → ℝ)
  (m₀ : ι → ℝ) (T : ℝ) (m : ℝ → ι → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
