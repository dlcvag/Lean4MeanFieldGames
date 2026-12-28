---
type: "theorem"
title: "Single-step and iterated time-weighted differential inequalities"
summary: "Single-step and n-step iterated bounds on [0, T] for hierarchies y'_{k+1}(t) ≤ C_k (1 + w(t) y_k(t)^θ) and y'_{k+1}(t) ≤ C_k + C_k B^r y_k(t)^θ with θ > 1."
tags: ["analysis", "time-spaces", "ode"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_mul_rpow", "AnalysisBase.TimeSpaces.iterated_le_of_hasDerivWithinAt_one_add_mul_rpow", "AnalysisBase.TimeSpaces.iterated_le_of_hasDerivWithinAt_const_mul_rpow"]
challenge: "Challenges.AnalysisBase.TimeSpaces.DifferentialInequalities"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $T \ge 0$.
- Let $C \ge 0$ and $\theta \ge 0$. Suppose $w : \mathbb{R} \to \mathbb{R}$ is integrable and non-negative on $[0, T]$, $0 \le y_0(t) \le M$ on $[0, T]$, and $y : \mathbb{R} \to \mathbb{R}$ has derivative $y'(t)$ within $[0, T]$ satisfying $y'(t) \le C (1 + w(t) y_0(t)^\theta)$ for all $t \in [0, T]$. Then for every $\tau \in [0, T]$,
$$
y(\tau) \le y(0) + C \tau + C M^\theta \int_0^\tau w(t) \, dt.
$$
- Let $\theta > 1$, let $(M_k)_{k \in \mathbb{N}}$ and $(C_k)_{k \in \mathbb{N}}$ be non-negative sequences, and let $n \in \mathbb{N}$. There exists $K \ge 0$ (depending only on $T, \theta, M, C, n$) such that for every non-negative integrable $w$ on $[0, T]$ and any sequences $y, y' : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ satisfying $y_0(t) \le M_0$ on $[0, T]$ and, for every $k < n$, $y_k \ge 0$ on $[0, T]$, $y_{k+1}(0) \le M_{k+1}$, that $y_{k+1}$ has derivative $y'_{k+1}(t)$ within $[0, T]$ at every $t \in [0, T]$, and $y'_{k+1}(t) \le C_k (1 + w(t) y_k(t)^\theta)$ on $[0, T]$, one has
$$
y_n(\tau) \le K \left(1 + \left(\int_0^T w(t) \, dt\right)^{(\theta^n - 1) / (\theta - 1)}\right)
$$
for every $\tau \in [0, T]$.
- Under the same setup with $r > 0$ and constant drift $B \ge 0$, if $y'_{k+1}(t) \le C_k + C_k B^r y_k(t)^\theta$ on $[0, T]$ for all $k < n$, then there exists $K \ge 0$ (depending only on $T, r, \theta, M, C, n$) such that
$$
y_n(\tau) \le K \left(1 + B^{r (\theta^n - 1) / (\theta - 1)}\right)
$$
for every $\tau \in [0, T]$.

## Why it matters

These iterated inequalities close the Moser-type $L^p$ bootstrapping hierarchies for Fokker–Planck densities with $L^r_t L^p_x$ or $L^\infty$ drifts, yielding explicit polynomial dependence on the drift norm.

## Proof idea

Integrate the one-step inequality against the integrable majorant $C(1 + w(t) M^\theta)$ without assuming integrability of $y'$ itself. Induct on $n \in \mathbb{N}$ using the geometric-series exponent identity $1 + \theta \frac{\theta^n - 1}{\theta - 1} = \frac{\theta^{n+1} - 1}{\theta - 1}$ and $(1 + x^\alpha)^\theta \le 2^{\theta - 1}(1 + x^{\theta \alpha})$. The constant-drift corollary specializes $w \equiv B^r$.

## Fidelity

This formalizes the time-integration and iteration steps closing Gomes, Pimentel, and Voskanyan (2016), Proposition 4.12 (p. 41), Proposition 4.15 (p. 42), Proposition 4.17 (pp. 43–44), Proposition 4.20 (p. 44), and Corollary 4.21 (pp. 45–46). The constant $K$ is quantified before the trajectory $y$ and weight $w$ (or $B$) to guarantee uniformity.

Vacuity check: all derivative hypotheses use `HasDerivWithinAt` on $[0, T]$, `IntegrableOn w (Icc 0 T)` is explicit, and all bases of real powers are non-negative.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.DifferentialInequalities`

**Lean:** `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_mul_rpow`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`

```lean
AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_mul_rpow {y y₀ y' w : ℝ → ℝ} {T C M θ : ℝ}
  (hC : 0 ≤ C) (hθ : 0 ≤ θ)
  (hw_int : MeasureTheory.IntegrableOn w (Set.Icc 0 T) MeasureTheory.volume)
  (hw_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t) (hy₀_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ y₀ t)
  (hy₀_le : ∀ t ∈ Set.Icc 0 T, y₀ t ≤ M)
  (hy_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (y' t) (Set.Icc 0 T) t)
  (hy_le : ∀ t ∈ Set.Icc 0 T, y' t ≤ C * (1 + w t * y₀ t ^ θ)) (τ : ℝ) :
  τ ∈ Set.Icc 0 T → y τ ≤ y 0 + C * τ + C * M ^ θ * ∫ (t : ℝ) in 0..τ, w t
```

**Proof record:** [[Single-step.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
