---
type: "definition"
title: "Simple power growth"
summary: "Polynomial bounds on the Hamiltonian and its momentum gradient, with constants C, alpha and beta."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth", "StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth.mk", "StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth.C", "StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth.α", "StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth.β"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ be functions as in [[FGU-Regularity-H]]. They have **simple power growth with constants $C, \alpha, \beta$** if $C, \alpha, \beta$ are real numbers with $C > 0$, $\alpha > 1$ and $\beta > 0$, and for almost every $x$ in the [[FGU-Unit-Cube|unit cube]], all $p \in \mathbb{R}^d$ and all $m > 0$,
$$
H(x,0,m) \le -\frac{m^\beta}{C} + C,
$$
$$
\Vert D_pH(x,p,m) \Vert_\infty \le C \bigl( \Vert p \Vert_\infty^{\alpha - 1} + m^{\beta - \beta/\alpha} + 1 \bigr),
$$
$$
H(x,p,m) \ge \frac{\Vert p \Vert_\infty^\alpha}{C} - C (m^\beta + 1),
$$
where $\Vert \cdot \Vert_\infty$ is the sup norm on $\mathbb{R}^d$. The constants are part of the assumption. (H1) is not.

## Why it matters

It's the growth assumption of the first main theorem.

## Fidelity

This is `onH.powergrowth`, with bounds `eq:assH.upper.simple`, `eq:assH.DpH.upper.simple` and `eq:assH.lower.simple`. Differences:

- **Sup norm.** The paper's $|p|$ and $|D_pH|$ are Euclidean. Since $\Vert p \Vert_\infty \le |p| \le \sqrt d \, \Vert p \Vert_\infty$ and $\alpha > 1$, each form implies the other with a different $C$, and the same $\alpha$ and $\beta$. So the class of Hamiltonians is the same, but the constant $C$ isn't. This is argued here, not proved in Lean.
- **Constants as fields.** The paper says "there exist $C, \alpha, \beta$". Here `HypothesisPowerGrowth H DpH` is a structure whose fields are the three constants, their bounds and the three inequalities, so it is data, not a proposition. A theorem that assumes such a structure holds for every admissible choice of constants, which is the paper's meaning. The previous version here took the constants as parameters of a proposition, and the theorem named them as arguments. Now the theorem reads them from the structure, as `hpow.α` and `hpow.β`. The two forms say the same. This is argued here, not proved in Lean.
- **No (H1).** The previous version included (H1) in this assumption. This one doesn't, and alone it says nothing about measurability, continuity or the meaning of $D_pH$. The theorem assumes (H1) through [[FGU-Monotonicity-Assumption]] for the same $H$ and $D_pH$, so the theorem's hypotheses are unchanged.

The three inequalities are those of the previous version, with two fields renamed. Real powers need no care: $m > 0$, and the exponent of $\Vert p \Vert_\infty$ is positive.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth {d : ℕ}
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d) :
  Type
```

## Lean dependencies

- [[FGU-Unit-Cube]]
<!-- generated:end -->
