---
type: "definition"
title: "Congestion growth"
summary: "Bounds allowing a singularity at zero mass, with constants C, alpha, beta and tau, and a continuous flux extension."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth", "StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth.mk", "StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth.C", "StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth.α", "StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth.β", "StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth.τ"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ be functions as in [[FGU-Regularity-H]], and let $J$ be a function with the same type as $D_pH$. They have **congestion growth with flux $J$ and constants $C, \alpha, \beta, \tau$** if $C, \alpha, \beta, \tau$ are real numbers with $C > 0$, $\alpha > 1$, $\beta > 0$ and $0 \le \tau \le 1$, $J$ is a [[FGU-Limiting-Flux|continuous flux extension]] of $D_pH$, and for almost every $x$ in the [[FGU-Unit-Cube|unit cube]], all $p \in \mathbb{R}^d$ and all $m > 0$,
$$
H(x,0,m) \le -\frac{m^\beta}{C} + C,
$$
$$
\Vert D_pH(x,p,m) \Vert_\infty \le C \Bigl( \frac{1}{m} + \frac{1}{m^\tau} \Bigr) \Vert p \Vert_\infty^{\alpha (1 + \tau/\beta) - 1} + C \Bigl( m^{\beta - \beta/\alpha} + \frac{1}{m} \Bigr),
$$
$$
H(x,p,m) \ge \frac{1}{C} \cdot \frac{1}{m^\tau + 1} \Vert p \Vert_\infty^{\alpha (1 + \tau/\beta)} - C (m^\beta + 1),
$$
where $\Vert \cdot \Vert_\infty$ is the sup norm on $\mathbb{R}^d$. The constants are part of the assumption. (H1) is not.

## Why it matters

It's the growth assumption of the second main theorem, and covers Hamiltonians that are singular at zero mass, such as $|p|^{\alpha(1+\tau/\beta)}/m^\tau - m^\beta$.

## Fidelity

This is `onH.congestiongrowth`, with bounds `eq:assH.upper.congestion`, `eq:assH.DpH.upper.congestion` and `eq:assH.lower.congestion`, and (H3). Differences:

- **Sup norm.** As in [[FGU-Power-Growth-Assumption]]. The exponents $\alpha(1+\tau/\beta)$ and $\alpha(1+\tau/\beta) - 1$ are positive, so constants absorb the change of norm. This is argued here, not proved in Lean.
- **Constants as fields,** as in that note, including $\tau$. The structure is data, and the theorem reads `hcong.α` and `hcong.β` from it.
- **No (H1),** as in that note. The theorem assumes it through [[FGU-Monotonicity-Assumption]].
- **The flux.** The paper's $J$ is determined by $D_pH$. Here it's a supplied function, and [[FGU-Limiting-Flux]] pins it down.

The three inequalities and the range of $\tau$ are those of the previous version here. No finite boundary value of $H$ and no vanishing limiting flux is assumed.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth {d : ℕ}
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (DpH J :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d) :
  Type
```

## Lean dependencies

- [[FGU-Limiting-Flux]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
