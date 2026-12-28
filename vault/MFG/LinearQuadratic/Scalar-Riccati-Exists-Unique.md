---
type: "theorem"
title: "The scalar backward Riccati equation: existence, uniqueness and explicit solution"
summary: "The terminal-value problem P' = P² - θ, P(T) = 0 has exactly one solution on [0, T], explicit through tanh, tan or 0, with its sign and range."
tags: ["mfg", "linear-quadratic", "riccati", "project-lemma"]
aliases: ["Scalar Riccati terminal-value problem"]
lean: ["MFG.LinearQuadratic.scalar_riccati_exists_unique", "MFG.LinearQuadratic.scalar_riccati_of_pos", "MFG.LinearQuadratic.scalar_riccati_of_neg", "MFG.LinearQuadratic.scalar_riccati_of_zero"]
challenge: "Challenges.MFG.LinearQuadratic.ScalarRiccati"
task: "LQ-SCALAR-RICCATI"
sources: []
authored_by: ["claude"]
---

## Statement

Let $\theta\in\mathbb R$ and $T>0$, and when $\theta<0$ assume $\sqrt{|\theta|}\,T< \pi/2$. Then the terminal-value problem
$$
\dot P(t)=P(t)^2-\theta\quad(t\in[0,T]),\qquad P(T)=0,
$$
where the derivative is the derivative within $[0,T]$, has a solution $P$ that is $C^\infty$ on $[0,T]$, and every function $Q$ with $\dot Q(t)=Q(t)^2-\theta$ on $[0,T]$ and $Q(T)=0$ agrees with $P$ on $[0,T]$.

With $\kappa=\sqrt{|\theta|}$, the solution is explicitly, for a solution $Q$ of the terminal-value problem and $t\in[0,T]$:

* for $\theta>0$: $Q(t)=\sqrt\theta\tanh(\sqrt\theta\,(T-t))$, $0\le Q(t)<\sqrt\theta$, and $Q(t)>0$ for $t< T$;
* for $\theta<0$ (with $\sqrt{-\theta}\,T< \pi/2$): $Q(t)=-\sqrt{-\theta}\tan(\sqrt{-\theta}\,(T-t))$, $Q(t)\le0$, and $Q(t)<0$ for $t< T$;
* for $\theta=0$: $Q(t)=0$.

## Why it matters

This is the scalar, constant-coefficient case of the backward Riccati equation of a linear-quadratic control problem; the matrix form is planned in groups LQ4 and LQ6 of `docs/LQ_PLAN.md`. Its solution gives the coefficient $P$ of the quadratic value function in [[Quadratic-HJB-Ansatz-Coefficient-ODEs]] when $c_2=\theta/2$, and the integrating factor and variance equations that follow ([[Scalar-Riccati-Integrating-Factor]], [[Scalar-Riccati-Variance-Closed-Form]]).

## Proof idea

The three explicit functions are differentiated directly: $\tanh' = 1-\tanh^2$ and $\tan'=1+\tan^2$ give $\dot P=P^2-\theta$ because $\kappa^2=\pm\theta$, and $\kappa(T-t)\in[0,\kappa T]\subset[0,\pi/2)$ keeps $\cos>0$ when $\theta<0$. For uniqueness, if $Q$ and $P$ solve the problem then $F=(Q-P)\exp\bigl(\int_t^T(Q+P)\bigr)$ has derivative $0$ on $[0,T]$ and $F(T)=0$, hence $F\equiv0$ by the mean value inequality on the convex set $[0,T]$. The signs follow from $\tanh>0$ on $(0,\infty)$, $\tanh<1$, and $\sin\ge0$, $\cos>0$ on the relevant interval.

## Fidelity

No printed source states it: it is a project lemma, the standard explicit solution of the scalar Riccati equation. The horizon condition $\sqrt{|\theta|}T<\pi/2$ for $\theta<0$ is exactly the condition for the tangent to be finite on $[0,T]$, and it is a hypothesis, so no value of `tan` at a pole (where Lean would return $0$) occurs. The uniqueness is for solutions differentiable within $[0,T]$, so it uses no information outside the interval.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.ScalarRiccati`

**Lean:** `MFG.LinearQuadratic.scalar_riccati_exists_unique`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`

```lean
MFG.LinearQuadratic.scalar_riccati_exists_unique {θ T : ℝ} (hT : 0 < T)
  (hκ : θ < 0 → √|θ| * T < Real.pi / 2) :
  ∃ P,
    ContDiffOn ℝ (↑⊤) P (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Set.Icc 0 T) t) ∧
        P T = 0 ∧
          ∀ (Q : ℝ → ℝ),
            (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Set.Icc 0 T) t) →
              Q T = 0 → Set.EqOn Q P (Set.Icc 0 T)
```

**Proof record:** [[Scalar-Riccati-Exists-Unique.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
