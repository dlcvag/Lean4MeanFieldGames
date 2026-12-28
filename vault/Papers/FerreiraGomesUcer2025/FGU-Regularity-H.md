---
type: "definition"
title: "Standing regularity of the Hamiltonian"
summary: "Periodicity, Borel measurability, continuity, and differentiability in momentum, for positive mass."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.RegularityH", "StationaryMFGChallenge.Hamiltonian.RegularityH.mk", "StationaryMFGChallenge.Hamiltonian.dotFunctional"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

For $q \in \mathbb{R}^d$, the **dot functional** of $q$ is the continuous linear map $w \mapsto \sum_i q_i w_i$ from $\mathbb{R}^d$ to $\mathbb{R}$, on the [[FGU-Unit-Cube|coordinate space]].

Let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $D_pH : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be functions, whose values at nonpositive mass are irrelevant. The pair satisfies **(H1)** if:
- for all $p$ and all $m > 0$, the function $x \mapsto H(x,p,m)$ is [[FGU-Periodic-Function|periodic]];
- $H$ is Borel measurable on $\mathbb{R}^d \times \mathbb{R}^d \times (0,\infty)$;
- for almost every $x$ in the [[FGU-Unit-Cube|unit cube]], $(p,m) \mapsto H(x,p,m)$ is continuous on $\mathbb{R}^d \times (0,\infty)$;
- for almost every $x$ in the unit cube, all $p$ and all $m > 0$, the function $q \mapsto H(x,q,m)$ is Fréchet differentiable at $p$, with derivative the dot functional of $D_pH(x,p,m)$;
- for almost every $x$ in the unit cube, $(p,m) \mapsto D_pH(x,p,m)$ is continuous on $\mathbb{R}^d \times (0,\infty)$.

## Why it matters

It's the regularity behind every assumption in the paper, and it's what makes the notation $D_pH$ mean a gradient.

## Fidelity

This is (H1), `a:regularityH`. The five clauses say the same as in the previous version here. Differences from the paper:

- **Measurability.** The paper says "measurable", and the author confirms that this means Lebesgue measurable. Here it's Borel, jointly on the positive-mass domain. A Hamiltonian that is only Lebesgue measurable in $x$ is excluded. **The author has chosen Borel (2 November, `docs/SPEC_CHANGES.md`), with the Lebesgue case to be proved later as a corollary (task FGU-LEBESGUE-COROLLARY). Until then, the formal statement doesn't cover a Hamiltonian that is only Lebesgue measurable.** This is the one difference in wording that could exclude admissible data.
- **The derivative clause.** The paper's notation $D_pH$ presumes that $H$ is differentiable in $p$. Here it's an explicit clause, so that $D_pH$ can't be an unrelated function. It adds no smoothness beyond what the notation says.
- **Domain.** The paper's $H$ is defined on $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$. Here it's total, with conditions only for $m > 0$, and periodicity encodes the torus.
- **The dot functional.** The derivative is stated with `dotFunctional`, defined in the challenge as `∑ i, q i • ContinuousLinearMap.proj i`. The previous version used Mathlib's `dotProductBilin`. Both are the map $w \mapsto q \cdot w$, so the clause is unchanged. This is argued here, not proved in Lean.
- **Where it sits.** (H1) is now assumed once, inside [[FGU-Monotonicity-Assumption]]. The previous growth assumptions each repeated it, and the new ones don't.

The measurability of $D_pH$ isn't assumed, in the paper or here.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.RegularityH`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.RegularityH {d : ℕ}
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d) :
  Prop
```

## Lean dependencies

- [[FGU-Periodic-Function]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
