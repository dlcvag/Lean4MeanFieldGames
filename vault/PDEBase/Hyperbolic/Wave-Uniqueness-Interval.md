---
type: "theorem"
title: "Uniqueness for the one-dimensional wave equation on a bounded interval"
summary: "Two C² functions on [a, b] × [0, T] with the same wave operator u_tt - u_xx on (a, b) × (0, T] and agreeing on the lateral boundary and initial displacement and velocity agree throughout [a, b] × [0, T]."
tags: ["pde", "hyperbolic", "wave-equation", "energy-method"]
aliases: []
lean: ["PDEBase.Hyperbolic.wave_unique_interval"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveEnergy"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $a < b$ and $T > 0$, and let $Q := [a, b] \times [0, T]$. Suppose $u, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ both belong to $C^2(Q)$ and satisfy:
1. $u_{tt}(x, t) - u_{xx}(x, t) = v_{tt}(x, t) - v_{xx}(x, t)$ for all $x \in (a, b)$ and $t \in (0, T]$ (with first and second [[Wave-Space-Time-Partial-Derivatives|partial derivatives taken within]] $Q$);
2. $u(a, t) = v(a, t)$ and $u(b, t) = v(b, t)$ for all $t \in [0, T]$;
3. $u(x, 0) = v(x, 0)$ for all $x \in [a, b]$; and
4. $u_t(x, 0) = v_t(x, 0)$ for all $x \in (a, b)$ (with time derivative taken within $Q$).

Then $u(x, t) = v(x, t)$ for all $(x, t) \in Q$.

## Why it matters

This is the one-dimensional energy-method uniqueness theorem for the mixed initial-boundary value problem of the linear wave equation, showing that initial displacement, initial velocity, lateral Dirichlet data, and forcing uniquely determine a $C^2$ solution on $[a, b] \times [0, T]$.

## Proof idea

Set $w = u - v \in C^2(Q)$, which solves $w_{tt} = w_{xx}$ on $(a, b) \times (0, T]$ with zero lateral boundary values and zero initial displacement and velocity. Define the energy $e(t) = \frac{1}{2} \int_a^b (w_t(x, t)^2 + w_x(x, t)^2)\,dx$. Differentiating under the integral sign and integrating by parts in $x$ using $w_t(a, t) = w_t(b, t) = 0$ gives $e'(t) = \int_a^b w_t(x, t)(w_{tt}(x, t) - w_{xx}(x, t))\,dx = 0$ on $(0, T]$. Since $e(0) = 0$, $e(t) = 0$ for all $t \in [0, T]$, forcing $w_t \equiv 0$ and $w_x \equiv 0$ on $Q$, and hence $w \equiv 0$ on $Q$.

## Fidelity

This formalizes the $n = 1$ specialization of Evans (2010), §2.4.3, Theorem 5 (*Uniqueness for wave equation*), printed p. 82. Differences from Evans:
- Evans states the theorem on a bounded smooth domain $U \subset \mathbb{R}^n$ with $U_T = U \times (0, T]$ and explicit forcing $f$ and boundary/initial data $g, h$; Lean specializes to $U = (a, b) \subset \mathbb{R}$ and formulates equal forcing and traces directly for two $C^2([a, b] \times [0, T])$ functions $u, v$.
- Partial derivatives are evaluated via within-domain Fréchet derivatives (`waveDx`, `waveDt`) on $Q = [a, b] \times [0, T]$ so no extension outside $Q$ is required.

Vacuity check: the hypotheses are satisfiable (e.g., $a = 0$, $b = 1$, $T = 1$, $u = v \equiv 0$). Because $a < b$ and $T > 0$, the rectangle $Q = [a, b] \times [0, T]$ has unique derivatives everywhere (`UniqueDiffOn`), and `ContDiffOn ℝ 2` on $Q$ guarantees that all first and second within-domain partial derivatives (`waveDx`, `waveDt`) are genuine classical derivatives rather than default zeros. No integrals or divisions appear in the theorem signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveEnergy`

**Lean:** `PDEBase.Hyperbolic.wave_unique_interval`, in `PDEBase.Hyperbolic.WaveEnergy`

```lean
PDEBase.Hyperbolic.wave_unique_interval {u v : ℝ × ℝ → ℝ} {a b T : ℝ} (hab : a < b) (hT : 0 < T)
  (hu : ContDiffOn ℝ 2 u (Set.Icc a b ×ˢ Set.Icc 0 T))
  (hv : ContDiffOn ℝ 2 v (Set.Icc a b ×ˢ Set.Icc 0 T))
  (hforcing :
    ∀ x ∈ Set.Ioo a b,
      ∀ t ∈ Set.Ioc 0 T,
        PDEBase.Hyperbolic.waveDt (PDEBase.Hyperbolic.waveDt u (Set.Icc a b ×ˢ Set.Icc 0 T))
              (Set.Icc a b ×ˢ Set.Icc 0 T) (x, t) -
            PDEBase.Hyperbolic.waveDx (PDEBase.Hyperbolic.waveDx u (Set.Icc a b ×ˢ Set.Icc 0 T))
              (Set.Icc a b ×ˢ Set.Icc 0 T) (x, t) =
          PDEBase.Hyperbolic.waveDt (PDEBase.Hyperbolic.waveDt v (Set.Icc a b ×ˢ Set.Icc 0 T))
              (Set.Icc a b ×ˢ Set.Icc 0 T) (x, t) -
            PDEBase.Hyperbolic.waveDx (PDEBase.Hyperbolic.waveDx v (Set.Icc a b ×ˢ Set.Icc 0 T))
              (Set.Icc a b ×ˢ Set.Icc 0 T) (x, t))
  (hboundary : ∀ t ∈ Set.Icc 0 T, u (a, t) = v (a, t) ∧ u (b, t) = v (b, t))
  (hinitial : ∀ x ∈ Set.Icc a b, u (x, 0) = v (x, 0))
  (hvelocity :
    ∀ x ∈ Set.Ioo a b,
      PDEBase.Hyperbolic.waveDt u (Set.Icc a b ×ˢ Set.Icc 0 T) (x, 0) =
        PDEBase.Hyperbolic.waveDt v (Set.Icc a b ×ˢ Set.Icc 0 T) (x, 0)) :
  Set.EqOn u v (Set.Icc a b ×ˢ Set.Icc 0 T)
```

**Proof record:** [[Wave-Uniqueness-Interval.proof]]

## Lean dependencies

- [[Wave-Space-Time-Partial-Derivatives]]
<!-- generated:end -->
