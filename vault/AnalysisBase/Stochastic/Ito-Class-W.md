---
type: "definition"
title: "The class W(S, T)"
summary: "W(S, T) is the set of processes f(t, ω) that are jointly measurable, adapted to the filtration, and have ∫_S^T f(t, ω)² dt < ∞ for P-almost every ω (Øksendal, Definition 3.3.2)."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal Definition 3.3.2", "class W", "W_H(S, T)"]
lean: ["AnalysisBase.Stochastic.itoClassW"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $0\le S\le T$. The class $\mathcal W(S,T)$ is the set of processes $f:[0,\infty)\times\Omega\to\mathbb R$ such that

1. $(t,\omega)\mapsto f(t,\omega)$ is measurable for the product of the Borel $\sigma$-algebra of $[0,\infty)$ and $\mathcal F$;
2. $f$ is adapted: $f(t,\cdot)$ is $\mathcal F_t$-measurable for every $t$;
3. $\int_S^Tf(t,\omega)^2\,dt<\infty$ for $P$-almost every $\omega$.

## Why it matters

It is the class of integrands of the extended Itô integral (3.3.1) ([[Ito-Integral-W]]), and Øksendal's Itô processes (Definition 4.1.1) take their $dB$-coefficient in it. It contains $\mathcal V(S,T)$ ([[Ito-Class]], [[Ito-Integral-W-Properties]]), whose processes also satisfy $E\int_S^Tf^2\,dt<\infty$.

## Behaviour

In Lean it is `itoClassW ℱ P S T : Set (ℝ≥0 → Ω → ℝ)`, the processes with `Measurable (Function.uncurry f)`, `Adapted ℱ f` and `∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) < ∞`, where `timeVolume S T` is Lebesgue measure on $[S,T]$ on the time axis `ℝ≥0`. Unlike $\mathcal V(S,T)$, which is a subspace of $L^2(dt\otimes P)$ ([[Ito-Class]]), it is a set of processes, not of classes: its processes need not be square integrable on $[S,T]\times\Omega$.

## Fidelity

Øksendal (6th edition), Section 3.3, printed p. 34: the integral is extended by replacing (iii) of Definition 3.1.4 with the weaker (iii)' $P[\int_S^Tf(s,\omega)^2ds<\infty]=1$. Definition 3.3.2 writes $\mathcal W_{\mathcal H}(S,T)$ for the real processes $f(t,\omega)$ that satisfy (i) of Definition 3.1.4, (ii)' and (iii)'. Condition (ii)' (p. 34) is: for some increasing family $\mathcal H_t$, $t\ge0$, of $\sigma$-algebras, a) $B_t$ is an $\mathcal H_t$-martingale and b) $f_t$ is adapted to $\mathcal H_t$. Differences, all deliberate and to be confirmed by the owner:

- The filtration `ℱ` is a parameter, as for $\mathcal V(S,T)$ ([[Ito-Class]]). Condition (ii)' b) is `Adapted ℱ f`; condition (ii)' a) is not part of the class but a hypothesis of the theorems about the integral, which assume that $B$ is a pre-Brownian motion for `ℱ` ([[Filtered-Brownian-Motion]]): a martingale for `ℱ`, with increments independent of the past.
- $\int_S^Tf^2\,dt$ is the lower Lebesgue integral `∫⁻` of `ENNReal.ofReal (f t ω ^ 2)`, which is never a junk value.
- Øksendal's $\mathcal W_{\mathcal H}=\bigcap_{T>0}\mathcal W_{\mathcal H}(0,T)$ and the matrix classes are not defined separately.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.itoClassW`, in `AnalysisBase.Spec.Stochastic.ItoIntegralW`

```lean
AnalysisBase.Stochastic.itoClassW.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (ℱ : MeasureTheory.Filtration NNReal mΩ) (P : MeasureTheory.Measure Ω) (S T : NNReal) :
  Set (NNReal → Ω → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
