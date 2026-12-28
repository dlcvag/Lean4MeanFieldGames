---
type: "definition"
title: "Regular and monotone Hamiltonians, in the exact form"
summary: "A Lebesgue measurable Hamiltonian, continuous and differentiable as in (H1), with the Lasry–Lions inequality."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGExact.RegularityH", "StationaryMFGExact.RegularityH.mk", "StationaryMFGExact.HypothesisMonotone", "StationaryMFGExact.HypothesisMonotone.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $Q$ be the [[FGU-Exact-Torus|unit cube]]. Let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $D_pH : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be functions. Only their values at $(x,p,m)$ with $x \in Q$ and $m > 0$ matter.

The pair satisfies **(H1)** if:
- $H$ is Lebesgue measurable on $Q \times \mathbb{R}^d \times (0,\infty)$: it agrees with a Borel function outside a set of measure zero for the product of the Lebesgue measures;
- for almost every $x \in Q$, the maps $(p,m) \mapsto H(x,p,m)$ and $(p,m) \mapsto D_pH(x,p,m)$ are continuous on $\mathbb{R}^d \times (0,\infty)$;
- for almost every $x \in Q$, every $p$ and every $m > 0$, the function $q \mapsto H(x,q,m)$ is differentiable at $p$ with gradient $D_pH(x,p,m)$.

It is **monotone** if it satisfies (H1) and, for almost every $x \in Q$, all $p_1,p_2 \in \mathbb{R}^d$ and all $m_1,m_2 > 0$,
$$
\bigl(-H(x,p_1,m_1) + H(x,p_2,m_2)\bigr)(m_1-m_2) + \bigl(m_1D_pH(x,p_1,m_1) - m_2D_pH(x,p_2,m_2)\bigr)\cdot(p_1-p_2) \ge 0 .
$$

## Why it matters

It is the standing assumption of the paper's three existence theorems.

## Fidelity

This is (H1), `a:regularityH`, and the monotonicity assumption `onH.monotone`.

- **Measurability.** The paper says "measurable", and an author confirmed that this means Lebesgue measurable. That is the clause here. [[FGU-Regularity-H]] asks for a Borel function instead, so this note covers more Hamiltonians.
- **The torus.** No periodicity of $H$ is asked. The paper's $H$ is defined for $x \in \mathbb{T}^d$, that is, on the cube up to null sets.
- **The derivative clause.** The paper's symbol $D_pH$ presupposes that $H$ is differentiable in $p$. Here it is an explicit clause, so that $D_pH$ can't be an unrelated function.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGExact.RegularityH`, in `Papers.FerreiraGomesUcer2025.Spec.Exact`

```lean
StationaryMFGExact.RegularityH {d : ℕ}
  (H : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → ℝ)
  (DpH : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → StationaryMFGExact.Point d) :
  Prop
```

## Lean dependencies

- [[FGU-Exact-Torus]]
<!-- generated:end -->
