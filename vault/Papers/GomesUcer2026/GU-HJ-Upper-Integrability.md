---
type: "definition"
title: "Integrability of the Hamilton–Jacobi defect"
summary: "The positive part of -u_t + H(t,x,Du,0) is in L^beta'."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.HJUpperIntegrability", "TimeDependentMFGChallenge.HJUpperIntegrability.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T,\beta\in\mathbb{R}$, $H$ and $Du$ as before, and $\nu$ a finite signed measure with [[GU-Time-Derivative-Parts|parts]] $u_t^{\rm ac}$, $u_t^{\rm s}$. The data satisfy the **Hamilton–Jacobi upper bound** if $u_t^{\rm s}\ge0$ and
$$
\max\bigl(-u_t^{\rm ac}(z)+H(z,Du(z),0),\,0\bigr)\in L^{\beta'}(Q),\qquad \beta'=\beta/(\beta-1)\ \text{([[GU-Conjugate-Exponent]])},
$$
with $Q$ the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]].

The paper uses this only for $\beta>1$, where $\beta'$ is the conjugate exponent and exceeds $1$. The Lean predicate takes any real $\beta$, and outside that range it is not the paper's condition: at $\beta=1$ Lean's division by $0$ gives $\beta'=0$, and whenever $\beta'\le0$ the extended-real exponent $\max(\beta',0)$ is $0$, so the integrability clause asks only almost-everywhere strong measurability. No statement uses it there: every statement that uses it takes $\beta$ from [[GU-Power-Growth-Assumption|basic power growth]], which assumes $\beta>1$.

## Why it matters

It is the fifth integrability bound of Theorem 1.5, with [[GU-Solution-Regularity]], a conclusion of [[GU-Theorem-Weak-Exists]] under [[GU-No-Density-High-Order]], a hypothesis of [[GU-Theorem-Weak-Is-Strong]], and a part of the classes of [[GU-Value-Class]] and [[GU-Subsolution-Class]].

## Fidelity

This is `integrability.further.H`, $(-u_t+H(t,x,Du,0))^+\in L^{\beta'}(Q)$, `main.tex`, l. 364–366. As in [[GU-Solution-Regularity]], the Lean states it through the Lebesgue decomposition: singular part nonnegative, and the positive part of the density $-u_t^{\rm ac}+H(\cdot,Du,0)$ in $L^{\beta'}$.

- **Measure versus function.** For $(-u_t+H(t,x,Du,0))$ to be a measure, $H(\cdot,Du,0)$ should be in $L^1(Q)$; this holds under Assumption 2 with $Du\in L^\alpha$ but is not restated here. The Lean states only the density condition, and does not assert that $H(\cdot,Du,0)$ is integrable, nor measurability of $H(\cdot,Du,0)$ beyond what `MemLp` of the max function (almost-everywhere strong measurability) requires, which is a real requirement.
- **Convention.** $H$ is evaluated at $m=0$, inside its domain.

**Point for the author.** Is (1.5) a statement about the positive part of the measure $-u_t+H(\cdot,Du,0)\,dz$, so that it entails $u_t^{\rm s}\ge0$ (l. 2061, 2141, 2613)? It is used in Definition 1.7 without restating the $L^1$ requirement on $H(\cdot,Du,0)$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.HJUpperIntegrability`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.HJUpperIntegrability {d : ℕ} (T β : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (Du : TimeDependentMFGChallenge.STGradient d)
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d)) : Prop
```

## Lean dependencies

- [[GU-Conjugate-Exponent]]
- [[GU-Cylinder]]
- [[GU-Time-Derivative-Parts]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
