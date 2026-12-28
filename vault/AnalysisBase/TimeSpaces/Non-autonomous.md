---
type: "theorem"
title: "Non-autonomous linear and sublinear differential Grönwall inequalities"
summary: "Differential Grönwall bounds on [0, T] for y'(t) ≤ w(t) y(t) + D with continuous non-negative w, and for the sublinear inequality y'(t) ≤ C y(t)^a + D with 0 ≤ a ≤ 1."
tags: ["analysis", "time-spaces", "ode"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_mul_add", "AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_rpow_le_of_le_one"]
challenge: "Challenges.AnalysisBase.TimeSpaces.DifferentialInequalities"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $T \ge 0$ and $D \ge 0$.
- Suppose $w : \mathbb{R} \to \mathbb{R}$ is continuous and non-negative on $[0, T]$, and $y : \mathbb{R} \to \mathbb{R}$ has derivative $y'(t)$ within $[0, T]$ at every $t \in [0, T]$ satisfying $y'(t) \le w(t) y(t) + D$. Then for all $t \in [0, T]$,
$$
y(t) \le (y(0) + D t) \exp\!\left(\int_0^t w(s) \, ds\right).
$$
- Suppose $C \ge 0$, $0 \le a \le 1$, and $y : \mathbb{R} \to \mathbb{R}$ is non-negative on $[0, T]$ with derivative $y'(t)$ within $[0, T]$ at every $t \in [0, T]$ satisfying $y'(t) \le C y(t)^a + D$. Then for all $t \in [0, T]$,
$$
y(t) \le (y(0) + (C + D) t) e^{C t}.
$$

## Why it matters

These global-in-time Grönwall bounds close linear and sublinear differential energy inequalities arising in $L^p$ density estimates for Fokker–Planck and mean-field game systems.

## Proof idea

For the first inequality, multiply $y$ by the integrating factor $e^{-W(t)}$ where $W(t) = \int_0^t w(s)\,ds \ge 0$; its derivative within $[0, T]$ is at most $D e^{-W(t)} \le D$, so monotonicity of $t \mapsto e^{-W(t)} y(t) - D t$ yields the bound. For the second inequality, use $y(t)^a \le y(t) + 1$ for $y(t) \ge 0$ and $0 \le a \le 1$ to reduce to the constant-weight case $w \equiv C$ and drift $C + D$.

## Fidelity

This formalizes the linear ($q = 1, p = \infty$) and sublinear ($0 \le a \le 1$) differential Grönwall step closing Gomes, Pimentel, and Voskanyan (2016), Proposition 4.12, printed p. 41. Derivatives are stated with `HasDerivWithinAt` on $[0, T]$ and $w$ is assumed continuous on $[0, T]$ so that $W(t) = \int_0^t w(s)\,ds$ is differentiable everywhere on $[0, T]$.

Vacuity check: all derivative hypotheses use `HasDerivWithinAt` (never bare `deriv`), $w$ is continuous on $[0, T]$ (hence integrable), and $y \ge 0$ is explicit whenever $y^a$ is formed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.DifferentialInequalities`

**Lean:** `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_mul_add`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`

```lean
AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_mul_add {y y' w : ℝ → ℝ} {T D : ℝ} (hT : 0 ≤ T)
  (hD : 0 ≤ D) (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t)
  (hy_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (y' t) (Set.Icc 0 T) t)
  (hy_le : ∀ t ∈ Set.Icc 0 T, y' t ≤ w t * y t + D) (t : ℝ) :
  t ∈ Set.Icc 0 T → y t ≤ (y 0 + D * t) * Real.exp (∫ (s : ℝ) in 0..t, w s)
```

**Proof record:** [[Non-autonomous.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
