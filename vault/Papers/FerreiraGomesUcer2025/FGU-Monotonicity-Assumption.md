---
type: "definition"
title: "The monotonicity assumption"
summary: "The Lasry-Lions monotonicity inequality for the Hamiltonian, on top of the standing regularity."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.HypothesisMonotone", "StationaryMFGChallenge.Hamiltonian.HypothesisMonotone.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Functions $H$ and $D_pH$ on the [[FGU-Unit-Cube|coordinate space]] satisfy the **monotonicity assumption** if they satisfy [[FGU-Regularity-H|(H1)]], and for almost every $x$ in the [[FGU-Unit-Cube|unit cube]], all $p_1, p_2 \in \mathbb{R}^d$ and all $m_1, m_2 > 0$,
$$
\begin{aligned}
&\bigl(-H(x,p_1,m_1) + H(x,p_2,m_2)\bigr)(m_1 - m_2) \\
&\quad + \bigl(m_1 D_pH(x,p_1,m_1) - m_2 D_pH(x,p_2,m_2)\bigr) \cdot (p_1 - p_2) \ge 0,
\end{aligned}
$$
where the dot is the standard dot product, the sum of the products of the coordinates.

## Why it matters

It's the standing assumption of all three theorems, and it makes the MFG operator monotone. It's also the only place where the theorems assume (H1).

## Fidelity

This is `onH.monotone`, with inequality `hmon`, and the inequality has no difference from the paper. It's unchanged from the previous version here: the local notation `⬝` is Mathlib's `dotProduct`, which the previous version wrote `⬝ᵥ`. The difference from the paper lies only in (H1), recorded in [[FGU-Regularity-H]].

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.HypothesisMonotone`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.HypothesisMonotone {d : ℕ}
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d) :
  Prop
```

## Lean dependencies

- [[FGU-Regularity-H]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
