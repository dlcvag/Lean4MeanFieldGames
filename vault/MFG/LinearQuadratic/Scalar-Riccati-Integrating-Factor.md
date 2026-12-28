---
type: "theorem"
title: "Closed form of the integrating factor of the scalar Riccati solution"
summary: "exp(-∫ₛᵗ P) equals cosh(κ(T-t))/cosh(κ(T-s)) for θ > 0 and cos(κ(T-t))/cos(κ(T-s)) for θ < 0."
tags: ["mfg", "linear-quadratic", "riccati", "project-lemma"]
aliases: ["Riccati integrating factor"]
lean: ["MFG.LinearQuadratic.scalar_riccati_factor_of_pos", "MFG.LinearQuadratic.scalar_riccati_factor_of_neg"]
challenge: "Challenges.MFG.LinearQuadratic.ScalarRiccati"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $T>0$ and let $P$ satisfy $\dot P=P^2-\theta$ on $[0,T]$ (derivative within $[0,T]$) with $P(T)=0$; this solution is unique by [[Scalar-Riccati-Exists-Unique]]. For $s,t\in[0,T]$:

* if $\theta>0$, then $\exp\bigl(-\int_s^tP(r)\,dr\bigr)=\cosh(\sqrt\theta\,(T-t))/\cosh(\sqrt\theta\,(T-s))$;
* if $\theta<0$ and $\sqrt{-\theta}\,T<\pi/2$, then $\exp\bigl(-\int_s^tP(r)\,dr\bigr)=\cos(\sqrt{-\theta}\,(T-t))/\cos(\sqrt{-\theta}\,(T-s))$.

## Why it matters

The factor $\Phi(s,t)=\exp(-\int_s^tP)$ is the fundamental solution of the closed-loop dynamics of the linear-quadratic problem, and it is the kernel of the variance formula of [[Scalar-Riccati-Variance-Closed-Form]]. In the library it is positive, satisfies $\Phi(r,s)\Phi(s,t)=\Phi(r,t)$, $\partial_t\Phi=-P\Phi$ and $\partial_s\Phi=P\Phi$.

## Proof idea

By uniqueness $P$ is the explicit tanh or tan solution on $[0,T]$. For $\theta>0$ the function $r\mapsto-\log\cosh(\kappa(T-r))$ has derivative $\kappa\tanh(\kappa(T-r))=P(r)$, and for $\theta<0$ the function $r\mapsto\log\cos(\kappa(T-r))$ has derivative $-P(r)$; the fundamental theorem of calculus and $\exp\circ\log=\mathrm{id}$ on positive numbers finish.

## Fidelity

No printed source states it: it is a project lemma. The cosine is positive on $[0,T]$ by the horizon hypothesis, so $\log\cos$ is evaluated on positive numbers only. The integral is the interval integral of $P$, which is continuous on $[0,T]$, so no integrability is hidden.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.ScalarRiccati`

**Lean:** `MFG.LinearQuadratic.scalar_riccati_factor_of_pos`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`

```lean
MFG.LinearQuadratic.scalar_riccati_factor_of_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) {P : ℝ → ℝ}
  (hP : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Set.Icc 0 T) t) (hPT : P T = 0)
  {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
  Real.exp (-∫ (r : ℝ) in s..t, P r) = Real.cosh (√θ * (T - t)) / Real.cosh (√θ * (T - s))
```

**Proof record:** [[Scalar-Riccati-Integrating-Factor.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
