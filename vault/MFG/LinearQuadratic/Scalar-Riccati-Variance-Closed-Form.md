---
type: "theorem"
title: "Closed forms of the variance equation attached to the scalar Riccati equation"
summary: "The solution of Σ' = 2νd - 2PΣ, Σ(0) = Σ₀ is explicit through cosh and sinh for θ > 0, cos and sin for θ < 0, and Σ₀ + 2νd t for θ = 0."
tags: ["mfg", "linear-quadratic", "riccati", "lyapunov", "project-lemma"]
aliases: ["Scalar Lyapunov equation closed form"]
lean: ["MFG.LinearQuadratic.scalar_riccati_variance_of_pos", "MFG.LinearQuadratic.scalar_riccati_variance_of_zero", "MFG.LinearQuadratic.scalar_riccati_variance_of_neg"]
challenge: "Challenges.MFG.LinearQuadratic.ScalarRiccati"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $T>0$, $\nu,\Sigma_0\in\mathbb R$, $d\in\mathbb N$, let $P$ solve $\dot P=P^2-\theta$ on $[0,T]$ with $P(T)=0$ (see [[Scalar-Riccati-Exists-Unique]]), and let $\Sigma$ satisfy $\Sigma(0)=\Sigma_0$ and $\dot\Sigma(t)=2\nu d-2P(t)\Sigma(t)$ on $[0,T]$ (derivatives within $[0,T]$). Then for $t\in[0,T]$:

* if $\theta>0$, $\Sigma(t)=\Sigma_0\bigl(\tfrac{\cosh(\kappa(T-t))}{\cosh(\kappa T)}\bigr)^2+\tfrac{2\nu d}{\kappa}\,\tfrac{\sinh(\kappa t)\cosh(\kappa(T-t))}{\cosh(\kappa T)}$ with $\kappa=\sqrt\theta$;
* if $\theta=0$, $\Sigma(t)=\Sigma_0+2\nu d\,t$;
* if $\theta<0$ and $\kappa T<\pi/2$ with $\kappa=\sqrt{-\theta}$, the same formula with $\cos,\sin$ in place of $\cosh,\sinh$.

## Why it matters

This is the scalar case of the Lyapunov equation for the covariance of the optimally controlled linear system (groups LQ4 and LQ6 of `docs/LQ_PLAN.md` plan the matrix case). In general $\Sigma(t)=\Phi(0,t)^2\Sigma_0+2\nu d\int_0^t\Phi(s,t)^2\,ds$ with $\Phi$ the integrating factor of [[Scalar-Riccati-Integrating-Factor]], and the library proves this formula solves the equation and is the only solution on $[0,T]$.

## Proof idea

By uniqueness for the Riccati equation, $P$ is the explicit solution; by uniqueness for the linear equation (the product $(\Sigma-\Sigma^\star)\Phi(0,\cdot)^{-2}$ has zero derivative), $\Sigma$ equals the integral formula $\Sigma^\star$. For $\theta>0$ the integral $\int_0^t\cosh^{-2}(\kappa(T-s))\,ds=\kappa^{-1}(\tanh(\kappa T)-\tanh(\kappa(T-t)))$ and the identity $\tanh a-\tanh b=\sinh(a-b)/(\cosh a\cosh b)$ give the closed form; for $\theta<0$ the same with $\tan$.

## Fidelity

No printed source states it: it is a project lemma. The sign of $\theta$ selects the regime exactly, with the horizon condition for $\theta<0$ keeping $\cos(\kappa T)\ne0$ so no division by zero occurs; for $\theta>0$ and $\theta<0$ the quotient by $\kappa$ has $\kappa>0$. The count $d$ enters only through the real number $\nu d$ (in the application it is the dimension).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.ScalarRiccati`

**Lean:** `MFG.LinearQuadratic.scalar_riccati_variance_of_pos`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`

```lean
MFG.LinearQuadratic.scalar_riccati_variance_of_pos {θ T ν σ₀ : ℝ} {d : ℕ} (hθ : 0 < θ) (hT : 0 < T)
  {P σ : ℝ → ℝ} (hP : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Set.Icc 0 T) t)
  (hPT : P T = 0) (hσ₀ : σ 0 = σ₀)
  (hσ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt σ (2 * ν * ↑d - 2 * P t * σ t) (Set.Icc 0 T) t)
  (t : ℝ) :
  t ∈ Set.Icc 0 T →
    σ t =
      σ₀ * (Real.cosh (√θ * (T - t)) / Real.cosh (√θ * T)) ^ 2 +
        2 * ν * ↑d / √θ * (Real.sinh (√θ * t) * Real.cosh (√θ * (T - t)) / Real.cosh (√θ * T))
```

**Proof record:** [[Scalar-Riccati-Variance-Closed-Form.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
