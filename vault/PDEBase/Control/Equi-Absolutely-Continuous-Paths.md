---
type: "definition"
title: "Equi-absolutely continuous family of paths"
summary: "A sequence of paths is equi-absolutely continuous on [a, b] if for every eps > 0 one delta > 0 works for all of them in the definition of absolute continuity."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.EquiAbsolutelyContinuousOnInterval"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

A sequence of paths $\gamma_k : \mathbb{R} \to \mathbb{R}^n$, with values in the Euclidean space $\mathbb{R}^n$ of [[Velocity-Path]], is **equi-absolutely continuous** between $a$ and $b$ if for every $\varepsilon > 0$ there is $\delta > 0$ such that, for every $k$ and every finite family of pairwise disjoint intervals with endpoints $a_i, b_i$ in $[\min(a,b), \max(a,b)]$ with $\sum_i |b_i - a_i| < \delta$, one has $\sum_i |\gamma_k(b_i) - \gamma_k(a_i)| < \varepsilon$. The order of $a$ and $b$ doesn't matter: the condition is on the closed interval between them, which is $[a, b]$ when $a \le b$, as in Tran's use with $(a, b) = (0, T)$.

## Why it matters

It is the compactness property that bounded action gives ([[Periodic-Action-Equi-Absolute-Continuity]]), and with the Arzelà–Ascoli theorem it yields uniformly convergent subsequences ([[Periodic-Action-Compactness]]).

## Behaviour

Each member is then absolutely continuous on $[a, b]$. A family of paths with a common Lipschitz constant, $|\gamma_k(t) - \gamma_k(s)| \le M |t - s|$, is equi-absolutely continuous, and so is a family of paths $\gamma_k(t) = x_k + \int_a^t \omega_k$ with $\int_a^b |\omega_k|^2 \le M^2$ for all $k$, since then $\sum_i |\gamma_k(b_i) - \gamma_k(a_i)| \le M \bigl(\sum_i |b_i - a_i|\bigr)^{1/2}$ by Cauchy–Schwarz, which is the case of Lemma D.5. A common Hölder modulus $|\gamma_k(t) - \gamma_k(s)| \le M |t - s|^{1/2}$ is not enough: $f(t) = t \sin(\pi / t)$, $f(0) = 0$, satisfies it on $[0, 1]$ but is not absolutely continuous there.

## Fidelity

Tran (2021), Lemma D.5, `appendix-minimizers.tex`, lines 161–164, where the notion is used without a formal definition. Moved unchanged from `PDEBase.Control.PeriodicActionCompactness` to `PDEBase.Spec.Control.PeriodicTonelli` on 11 December 2026 (`docs/SPEC_CHANGES.md`). It is Mathlib's $\varepsilon$–$\delta$ form of absolute continuity (`AbsolutelyContinuousOnInterval.disjWithin`, a finite family of disjoint intervals inside $[a, b]$ given by their endpoints) with one $\delta$ for all $k$.

Vacuity check: satisfiable (a constant sequence of Lipschitz paths) and not always true ($\gamma_k(t) = \sin(kt)$ on $[0, 1]$). No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.EquiAbsolutelyContinuousOnInterval`, in `PDEBase.Spec.Control.PeriodicTonelli`

```lean
PDEBase.Control.EquiAbsolutelyContinuousOnInterval {n : ℕ} (γ : ℕ → ℝ → PDEBase.Control.Euc n)
  (a b : ℝ) : Prop
```

## Lean dependencies

- [[Velocity-Path]]
<!-- generated:end -->
