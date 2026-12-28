---
type: "definition"
title: "The transport condition for strong solutions"
summary: "The flux is integrable, and the transport identity holds for all smooth periodic tests."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Solutions.Strong.IsStrongSolution_Transport"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

Let $J : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be a supplied flux, as in [[FGU-Limiting-Flux]] or [[FGU-Simple-Flux]], let $m : \mathbb{R}^d \to \mathbb{R}$ be a [[FGU-Unit-Cube|field]], and let $Du$ be a [[FGU-Partial-Derivative|gradient field]]. Write $Q$ for the [[FGU-Unit-Cube|unit cube]]. The **transport condition** is that $x \mapsto J(x, Du(x), m(x))$ is integrable on $Q$, with values in $\mathbb{R}^d$, and that for every [[FGU-Smooth-Periodic-Test-Function|test function]] $\varphi$,
$$
\int_Q \bigl[ (m - 1) \varphi + J(x, Du, m) \cdot D\varphi \bigr] \, dx = 0.
$$
The dot is the standard dot product and $D\varphi$ is the [[FGU-Partial-Derivative|gradient]] of $\varphi$.

Nothing is required of $m$ itself. The integral is $0$ by convention when its integrand isn't integrable on $Q$.

## Why it matters

It's the second half of being a strong solution, and the weak form of the Fokker–Planck equation.

## Fidelity

This is `def:transport-strong` with the flux integrability of `def:strong`. The paper writes $m D_pH$ for the extended flux $J$ by the convention in (H3).

**Weaker than the previous version: integrability of $m$ is no longer required.** The previous version here, called `IsStrongSolutionTransport`, required both $m$ and the flux in $L^1(Q)$. The first was added on 4 November (`docs/SPEC_CHANGES.md`) to answer an audit. This version requires only the flux. Since Lean's integral of a non-integrable function is $0$, the predicate alone accepts junk: with $J = 0$ and a density $m$ such that $(m-1)\varphi$ is integrable on $Q$ only when $\varphi = 0$ almost everywhere on $Q$, every identity reads $0 = 0$. In particular, the identity with $\varphi = 1$ no longer forces $\int_Q m = 1$ by itself.

**What compensates.** Each theorem that concludes this condition also concludes [[FGU-Solution-Regularity]], which gives $m \in L^{\bar\beta}(Q)$ with $\bar\beta > 1$, hence $m \in L^1(Q)$. A test function and its gradient are bounded on $Q$, so the integrand is then integrable and the identity is the paper's, with $\int_Q m = 1$. The condition must be read with that regularity, not alone. The submission to the Palomar registry proves this integrability in its `Integrability.lean` (`theorem1_with_integrability` and `theorem2_with_integrability`), for its own library's predicates. That file isn't part of this project, and nothing is proved here.

This remains a condition on supplied $J$, $Du$ and $m$. The theorem hypotheses identify $J$ with the Hamiltonian flux.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Solutions.Strong.IsStrongSolution_Transport`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Solutions.Strong.IsStrongSolution_Transport {d : ℕ}
  (J :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d)
  (Du : StationaryMFGChallenge.Gradient d) (m : StationaryMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[FGU-Partial-Derivative]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
