---
type: "theorem"
title: "Third-order equation of the variance attached to the scalar Riccati equation"
summary: "With Σ' = 2νd - 2PΣ and P' = P² - θ, the second derivative of Σ is 2(P²+θ)Σ - 4νdP, its third derivative is 4θ Σ', and Σ'(T) = 2νd, Σ''(T) = 2θΣ(T)."
tags: ["mfg", "linear-quadratic", "riccati", "lyapunov", "project-lemma"]
aliases: []
lean: ["MFG.LinearQuadratic.scalar_riccati_variance_third_order"]
challenge: "Challenges.MFG.LinearQuadratic.ScalarRiccati"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $P$ satisfy $\dot P=P^2-\theta$ on $[0,T]$ with $P(T)=0$ and let $\Sigma$ satisfy $\dot\Sigma=2\nu d-2P\Sigma$ on $[0,T]$ (derivatives within $[0,T]$; see [[Scalar-Riccati-Exists-Unique]] and [[Scalar-Riccati-Variance-Closed-Form]]). Write $S_1=2\nu d-2P\Sigma$ and $S_2=2(P^2+\theta)\Sigma-4\nu dP$. Then at every $t\in(0,T)$ the function $S_1$ has derivative $S_2(t)$ and $S_2$ has derivative $4\theta\,S_1(t)$, that is, $\ddot\Sigma=S_2$ and $\dddot\Sigma=4\theta\dot\Sigma$. At $T$: $S_1(T)=2\nu d$ and $S_2(T)=2\theta\,\Sigma(T)$.

## Why it matters

The equation $\dddot\Sigma=4\theta\dot\Sigma$ with the terminal data $\dot\Sigma(T)=2\nu d$, $\ddot\Sigma(T)=2\theta\Sigma(T)$ characterizes the variance without referring to the Riccati solution, and shows the exponents $\pm2\kappa$ of the regimes of [[Scalar-Riccati-Variance-Closed-Form]].

## Proof idea

Differentiate $S_1$ and $S_2$ with the product rule, using $\dot P=P^2-\theta$ and $\dot\Sigma=S_1$, then simplify. The terminal values use $P(T)=0$.

## Fidelity

No printed source states it: it is a project lemma. The derivatives are stated at interior points, where the one-sided derivatives within $[0,T]$ are ordinary derivatives; at the endpoints only the values are asserted. No uniqueness is used, so the statement holds for every solution pair.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.ScalarRiccati`

**Lean:** `MFG.LinearQuadratic.scalar_riccati_variance_third_order`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`

```lean
MFG.LinearQuadratic.scalar_riccati_variance_third_order {θ T ν : ℝ} {d : ℕ} {P σ : ℝ → ℝ}
  (hP : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Set.Icc 0 T) t) (hPT : P T = 0)
  (hσ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt σ (2 * ν * ↑d - 2 * P t * σ t) (Set.Icc 0 T) t) :
  (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s => 2 * ν * ↑d - 2 * P s * σ s) (2 * (P t ^ 2 + θ) * σ t - 4 * ν * ↑d * P t)
          t ∧
        HasDerivAt (fun s => 2 * (P s ^ 2 + θ) * σ s - 4 * ν * ↑d * P s)
          (4 * θ * (2 * ν * ↑d - 2 * P t * σ t)) t) ∧
    2 * ν * ↑d - 2 * P T * σ T = 2 * ν * ↑d ∧
      2 * (P T ^ 2 + θ) * σ T - 4 * ν * ↑d * P T = 2 * θ * σ T
```

**Proof record:** [[Scalar-Riccati-Variance-Third-Order.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
