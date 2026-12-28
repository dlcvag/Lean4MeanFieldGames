---
type: "theorem"
title: "Finite propagation speed for the one-dimensional wave equation"
summary: "If a C² solution of u_tt = u_xx on ℝ × [0, ∞) has zero initial displacement and velocity on (x₀ - t₀, x₀ + t₀) for t₀ > 0, then u(x, t) = 0 throughout the closed backward cone 0 ≤ t ≤ t₀, |x - x₀| ≤ t₀ - t."
tags: ["pde", "hyperbolic", "wave-equation", "finite-propagation"]
aliases: []
lean: ["PDEBase.Hyperbolic.wave_finite_propagation"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveEnergy"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $x_0 \in \mathbb{R}$ and $t_0 > 0$, and let $H := \mathbb{R} \times [0, \infty)$. Suppose $u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ belongs to $C^2(H)$ and satisfies:
1. $u_{tt}(x, t) = u_{xx}(x, t)$ for all $x \in \mathbb{R}$ and $t > 0$ (with first and second [[Wave-Space-Time-Partial-Derivatives|partial derivatives taken within]] $H$);
2. $u(x, 0) = 0$ for all $x \in (x_0 - t_0, x_0 + t_0)$; and
3. $u_t(x, 0) = 0$ for all $x \in (x_0 - t_0, x_0 + t_0)$ (with time derivative taken within $H$).

Then $u(x, t) = 0$ for all $(x, t) \in \mathbb{R} \times \mathbb{R}$ such that $0 \le t \le t_0$ and $\lvert x - x_0 \rvert \le t_0 - t$.

## Why it matters

This establishes the domain-of-dependence property (unit propagation speed) for the one-dimensional wave equation: disturbances outside the interval $(x_0 - t_0, x_0 + t_0)$ at $t = 0$ cannot influence the solution anywhere in the closed backward light cone with apex $(x_0, t_0)$.

## Proof idea

Using the characteristic combinations $v_+ = u_t + u_x$ and $v_- = u_t - u_x$ on $\mathbb{R} \times [0, \infty)$, the wave equation $u_{tt} = u_{xx}$ implies that $v_+$ is constant along left-moving characteristics $s \mapsto (x - s, t + s)$ and $v_-$ is constant along right-moving characteristics $s \mapsto (x + s, t + s)$. For any $(x, t)$ in the open backward cone, both characteristics hit $t = 0$ inside $(x_0 - t_0, x_0 + t_0)$ where $u_t = u_x = 0$, forcing $v_+ = v_- = 0$, hence $u_t = 0$ and $u = 0$ on the open cone; continuity of $u$ extends $u = 0$ to the entire closed cone $0 \le t \le t_0$, $\lvert x - x_0 \rvert \le t_0 - t$.

## Fidelity

This formalizes the $n = 1$ specialization of Evans (2010), §2.4.3, Theorem 6 (*Finite propagation speed*), printed p. 84 (cone defined on p. 83). Differences from Evans:
- Evans states the theorem in $n$ dimensions on $\mathbb{R}^n \times [0, \infty)$ using shrinking-ball energies; Lean specializes to $n = 1$ and proves the exact same statement via the 1D characteristic quantities $u_t \pm u_x$.
- Partial derivatives are evaluated via within-domain Fréchet derivatives (`waveDx`, `waveDt`) on $\mathbb{R} \times [0, \infty)$ so no extension to $t < 0$ is needed.

Vacuity check: the hypotheses are satisfiable (e.g., $x_0 = 0$, $t_0 = 1$, $u \equiv 0$). The closed half-space $\mathbb{R} \times [0, \infty)$ has unique derivatives everywhere, and `ContDiffOn ℝ 2` guarantees that all first and second within-domain partial derivatives (`waveDx`, `waveDt`) are genuine classical derivatives. No integrals or divisions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveEnergy`

**Lean:** `PDEBase.Hyperbolic.wave_finite_propagation`, in `PDEBase.Hyperbolic.WaveEnergy`

```lean
PDEBase.Hyperbolic.wave_finite_propagation {u : ℝ × ℝ → ℝ} {x₀ t₀ : ℝ} (ht₀ : 0 < t₀)
  (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Ici 0))
  (hpde :
    ∀ (x t : ℝ),
      0 < t →
        PDEBase.Hyperbolic.waveDt (PDEBase.Hyperbolic.waveDt u (Set.univ ×ˢ Set.Ici 0))
            (Set.univ ×ˢ Set.Ici 0) (x, t) =
          PDEBase.Hyperbolic.waveDx (PDEBase.Hyperbolic.waveDx u (Set.univ ×ˢ Set.Ici 0))
            (Set.univ ×ˢ Set.Ici 0) (x, t))
  (hinitial : ∀ x ∈ Set.Ioo (x₀ - t₀) (x₀ + t₀), u (x, 0) = 0)
  (hvelocity :
    ∀ x ∈ Set.Ioo (x₀ - t₀) (x₀ + t₀),
      PDEBase.Hyperbolic.waveDt u (Set.univ ×ˢ Set.Ici 0) (x, 0) = 0)
  (x t : ℝ) : t ∈ Set.Icc 0 t₀ → |x - x₀| ≤ t₀ - t → u (x, t) = 0
```

**Proof record:** [[Wave-Finite-Propagation-One-Dimensional.proof]]

## Lean dependencies

- [[Wave-Space-Time-Partial-Derivatives]]
<!-- generated:end -->
