---
type: "theorem"
title: "Sign of the variance attached to the scalar Riccati equation"
summary: "For ν, Σ₀ ≥ 0 the solution of Σ' = 2νd - 2PΣ is nonnegative on [0, T], and positive on (0, T] when also ν > 0 and d > 0."
tags: ["mfg", "linear-quadratic", "riccati", "lyapunov", "project-lemma"]
aliases: []
lean: ["MFG.LinearQuadratic.scalar_riccati_variance_nonneg_pos"]
challenge: "Challenges.MFG.LinearQuadratic.ScalarRiccati"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $T>0$, and when $\theta<0$ assume $\sqrt{|\theta|}\,T<\pi/2$. Let $P$ solve $\dot P=P^2-\theta$ on $[0,T]$ with $P(T)=0$ ([[Scalar-Riccati-Exists-Unique]]), and let $\Sigma$ satisfy $\Sigma(0)=\Sigma_0$ and $\dot\Sigma=2\nu d-2P\Sigma$ on $[0,T]$ ([[Scalar-Riccati-Variance-Closed-Form]]). If $\nu\ge0$ and $\Sigma_0\ge0$ then $\Sigma(t)\ge0$ on $[0,T]$; if moreover $\nu>0$ and $d>0$ then $\Sigma(t)>0$ for $t\in(0,T]$.

## Why it matters

The variance of a controlled diffusion is nonnegative and, with nondegenerate noise, strictly positive after time zero; this lets the variance be divided out, as in the recovery $P=(2\nu d-\dot\Sigma)/(2\Sigma)$ and the closed second-order equation for $\Sigma$ that the library proves.

## Proof idea

By the integral formula $\Sigma(t)=\Phi(0,t)^2\bigl(\Sigma_0+2\nu d\int_0^t\Phi(0,s)^{-2}ds\bigr)$ with $\Phi>0$, the integrand is nonnegative, and strictly positive and continuous so the integral on $(0,t]$ is positive.

## Fidelity

No printed source states it: it is a project lemma. The hypotheses $\nu\ge0$, $\Sigma_0\ge0$ are stated as in the Lean; the strict conclusion assumes $\nu>0$, $d>0$ separately, so for $\nu=0$ or $d=0$ only nonnegativity is claimed, which is all that is true when $\Sigma_0=0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.ScalarRiccati`

**Lean:** `MFG.LinearQuadratic.scalar_riccati_variance_nonneg_pos`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`

```lean
MFG.LinearQuadratic.scalar_riccati_variance_nonneg_pos {θ T ν σ₀ : ℝ} {d : ℕ} (hT : 0 < T)
  (hκ : θ < 0 → √|θ| * T < Real.pi / 2) {P σ : ℝ → ℝ}
  (hP : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Set.Icc 0 T) t) (hPT : P T = 0)
  (hσ₀ : σ 0 = σ₀)
  (hσ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt σ (2 * ν * ↑d - 2 * P t * σ t) (Set.Icc 0 T) t)
  (hν : 0 ≤ ν) (hσ₀nn : 0 ≤ σ₀) :
  (∀ t ∈ Set.Icc 0 T, 0 ≤ σ t) ∧ (0 < ν → 0 < d → ∀ t ∈ Set.Ioc 0 T, 0 < σ t)
```

**Proof record:** [[Scalar-Riccati-Variance-Sign.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
