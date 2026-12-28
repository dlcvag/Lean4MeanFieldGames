---
type: "theorem"
title: "Short-time superlinear Bernoulli and Bihari inequalities"
summary: "Explicit short-time blow-up bounds on [0, T] ∩ [0, t₁) for superlinear differential inequalities H' ≤ C (1 + H)^β and y' ≤ C y^a + C, and for the integral inequality h(t) ≤ C + C ∫₀ᵗ h(s)^β ds."
tags: ["analysis", "time-spaces", "ode"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_rpow_short_time", "AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_rpow_le_short_time", "AnalysisBase.TimeSpaces.le_of_integral_rpow_le_short_time"]
challenge: "Challenges.AnalysisBase.TimeSpaces.DifferentialInequalities"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $T \ge 0$ and $C > 0$.
- Let $\beta > 1$, and suppose $H : \mathbb{R} \to \mathbb{R}$ is non-negative on $[0, T]$, has derivative $H'(t)$ within $[0, T]$ at every $t \in [0, T]$, and satisfies $H'(t) \le C (1 + H(t))^\beta$ on $[0, T]$. Set $t_1 = (1 + H(0))^{1 - \beta} / ((\beta - 1) C)$. Then $t_1 > 0$ and for every $t \in [0, T]$ with $t < t_1$,
$$
1 + H(t) \le \frac{1}{((\beta - 1) C)^{1 / (\beta - 1)} (t_1 - t)^{1 / (\beta - 1)}}.
$$
- Let $a > 1$, and suppose $y : \mathbb{R} \to \mathbb{R}$ is non-negative on $[0, T]$, has derivative $y'(t)$ within $[0, T]$ at every $t \in [0, T]$, and satisfies $y'(t) \le C y(t)^a + C$ on $[0, T]$. Set $t_1 = (1 + y(0))^{1 - a} / ((a - 1) C)$. Then $t_1 > 0$ and for every $t \in [0, T]$ with $t < t_1$,
$$
y(t) \le \frac{1}{((a - 1) C)^{1 / (a - 1)} (t_1 - t)^{1 / (a - 1)}} - 1.
$$
- Let $\beta > 1$, and suppose $h : \mathbb{R} \to \mathbb{R}$ is continuous and non-negative on $[0, T]$ and satisfies $h(t) \le C + C \int_0^t h(s)^\beta \, ds$ for all $t \in [0, T]$. Set $t_1 = 1 / ((\beta - 1) C^\beta)$. Then $t_1 > 0$ and for every $t \in [0, T]$ with $t < t_1$,
$$
h(t) \le \frac{1}{((\beta - 1) C)^{1 / (\beta - 1)} (t_1 - t)^{1 / (\beta - 1)}}.
$$

## Why it matters

Superlinear differential and integral inequalities arise in short-time lower bounds on the density $m$ (via upper bounds on $\int m^{-r}$) for logarithmic mean-field games, where finite-time blow-up bounds control solutions on $[0, t_1)$.

## Proof idea

For the first inequality, differentiate $G(t) = (1 + H(t))^{1 - \beta}$ within $[0, T]$: its derivative is $(1 - \beta)(1 + H(t))^{-\beta} H'(t) \ge -(\beta - 1) C$, so $G(t) \ge G(0) - (\beta - 1) C t = (\beta - 1) C (t_1 - t) > 0$ for $t < t_1$; raising to the power $-1 / (\beta - 1)$ gives the bound. The second follows from $1 + y^a \le (1 + y)^a$. For the third, set $H(t) = \int_0^t h(s)^\beta \, ds$ so $H(0) = 0$ and $H'(t) = h(t)^\beta \le C^\beta (1 + H(t))^\beta$, and apply the first inequality with constant $C^\beta$.

## Fidelity

This formalizes the superlinear Bernoulli/Bihari bounds closing Gomes, Pimentel, and Voskanyan (2016), Proposition 9.11 (p. 87) and Theorem 9.12, eqs. (9.8)–(9.9) (printed pp. 88–89). The first inequality generalizes eq. (9.9) from $H(0) = 0$ to arbitrary $H(0) \ge 0$, and all three restrict $t$ explicitly to both $[0, T]$ and $[0, t_1)$.

Vacuity check: $C > 0$, $\beta > 1$ (or $a > 1$), and $t < t_1$ ensure every denominator and power base is strictly positive, `HasDerivWithinAt` avoids bare `deriv`, and `ContinuousOn h (Icc 0 T)` ensures integrability of $h^\beta$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.DifferentialInequalities`

**Lean:** `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_rpow_short_time`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`

```lean
AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_rpow_short_time {H H' : ℝ → ℝ} {T C β : ℝ}
  (hT : 0 ≤ T) (hC : 0 < C) (hβ : 1 < β) (hH_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ H t)
  (hH_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H (H' t) (Set.Icc 0 T) t)
  (hH_le : ∀ t ∈ Set.Icc 0 T, H' t ≤ C * (1 + H t) ^ β) :
  have t₁ := (1 + H 0) ^ (1 - β) / ((β - 1) * C);
  0 < t₁ ∧
    ∀ t ∈ Set.Icc 0 T,
      t < t₁ → 1 + H t ≤ 1 / (((β - 1) * C) ^ (1 / (β - 1)) * (t₁ - t) ^ (1 / (β - 1)))
```

**Proof record:** [[Short-time.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
