---
type: "theorem"
title: "Strong solutions under simple power growth"
summary: "Monotonicity and simple power growth give a strong solution in the natural spaces."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper"]
challenge: "Challenges.Papers.FerreiraGomesUcer2025.MainTheorems"
task: "FGU-MAIN-SIMPLE-POWER"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

Let $d \ge 1$, and let $Q$ be the [[FGU-Unit-Cube|unit cube]] in $\mathbb{R}^d$. Let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $D_pH : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ satisfy the [[FGU-Monotonicity-Assumption|monotonicity assumption]], which includes (H1), and have [[FGU-Power-Growth-Assumption|simple power growth]] with constants $C, \alpha, \beta$. Let $\bar\beta, \bar\gamma, \bar\beta'$ be the [[FGU-Exponents|exponents]] of $\alpha$ and $\beta$. Let $V : \mathbb{R}^d \to \mathbb{R}$ be [[FGU-Periodic-Function|periodic]], with $V \in L^{\bar\beta'}(Q)$.

Then there are functions $m, u : \mathbb{R}^d \to \mathbb{R}$ and a [[FGU-Partial-Derivative|gradient field]] $Du$ such that $(m, u, Du)$ is a [[FGU-Strong-Solution|strong solution]] for $V$, $H$ and the [[FGU-Simple-Flux|simple flux]] of $D_pH$, and the triple has the [[FGU-Solution-Regularity|solution regularity]] with constants $\alpha, \beta$. That is:
- $m \in L^{\bar\beta}(Q)$ and $m \ge 0$ almost everywhere on $Q$;
- $Du$ is a [[FGU-Sobolev-Gradient|Sobolev gradient]] of $u$ with exponent $\bar\gamma$: $u \in L^{\bar\gamma}(Q)$, and for each $i$, the component $D_i u$ of $Du$ is in $L^{\bar\gamma}(Q)$ and is the [[FGU-Weak-Partial-Derivative|weak $i$-th partial derivative]] of $u$.

## Why it matters

It's the paper's first main theorem, and the model case for strong solutions.

## Proof idea

The paper regularizes with a low-order $p$-Laplacian to gain coercivity, applies the [[Weak-VI-Reflexive]] theorem, derives uniform estimates, and passes to the limit by Minty's argument, with no compact embedding. It then proves that the weak solution is strong (`lem:weak.is.strong`). The port plan proposes deriving this from the congestion theorem at $\tau=0$ (`rem:hierarchy`). This project's proof is in `Papers.FerreiraGomesUcer2025.SimplePower`.

## Fidelity

This is `thm:main-simple.power.growth`. The statement is the challenge submitted to the Palomar registry, adopted verbatim, and replaces the previous target here.

The paper uses the (H3) flux; `rmk:implied-a` identifies it with [[FGU-Simple-Flux]] under simple growth, so no separate (H3) hypothesis is added.

- **Integrals.** [[FGU-Strong-Transport-Condition]] no longer requires $m \in L^1(Q)$, and [[FGU-Weak-Partial-Derivative]] no longer requires $u \in L^1(Q)$. Lean's integral of a non-integrable function is $0$, so each identity means something only with integrability. Here the conclusion supplies it: $m \in L^{\bar\beta}(Q)$ and $u \in L^{\bar\gamma}(Q)$ with both exponents above $1$, on a cube of finite measure, and the flux is integrable by the transport condition. So in this theorem every integral identity is between finite integrals, and the conclusion is not weaker than the previous one in positive dimension. The submission proves the integrability of the transport integrand separately, as `theorem1_with_integrability` in its `Integrability.lean`.

- **Dimension.** The theorem assumes $d \ge 1$, as `[Fact (0 < d)]`. The previous version here ranged over all $d \in \mathbb{N}$, including $0$, so this one is weaker in that case. Nothing compensates: dimension zero is simply not covered. The earlier note recorded that the paper doesn't fix whether its natural numbers include zero; whether the paper intends $d = 0$ needs checking.
- **Conclusion in two parts.** The conclusion is a solution predicate and [[FGU-Solution-Regularity]]. The previous version put $m, u \in L^1$, $m \ge 0$ and the weak-gradient link inside the solution predicate, and repeated the stronger regularity in the conclusion. Together, the two parts give the same regularity as before. But the solution predicate alone no longer excludes spurious candidates, and must be read with the regularity.
- **Constants.** $C$, $\alpha$ and $\beta$ are no longer arguments of the theorem. They are fields of the growth assumption, and the theorem holds for every such assumption, so nothing changes.
- **(H1) once.** (H1) is assumed only through [[FGU-Monotonicity-Assumption]]. The previous growth assumptions repeated it. The hypotheses are the same.
- **Representatives and periodicity.** Periodic $V$ represents the paper's potential on the torus; the paper has no such hypothesis because its $V$ lives on the torus. Returned functions are cube representatives: restriction and periodization produce torus functions. The periodic weak-derivative tests enforce the matching-face condition, not just an interior cube derivative.
- **Norm.** The growth assumption uses the coordinate sup norm. It is equivalent to the Euclidean norm, with a possible increase of $C$; the numerical constant isn't preserved. The exponents and the class of Hamiltonians are unchanged. This is argued, not proved in Lean.
- **Measurability.** The author's decision of 2 November in `docs/SPEC_CHANGES.md` reads Hamiltonian measurability as Borel. The Lebesgue-only case remains the separate task FGU-LEBESGUE-COROLLARY; see [[FGU-Regularity-H]].
- **Proof status.** The paper's three main theorems are proved in this project and checked against their challenges: [[FGU-Theorem-Congestion-Growth]] in `Papers.FerreiraGomesUcer2025.Congestion.Main`, [[FGU-Theorem-Simple-Power-Growth]] in `Papers.FerreiraGomesUcer2025.SimplePower.Main` and [[FGU-Theorem-Weak-Growth]] in `Papers.FerreiraGomesUcer2025.WeakGrowth.Limit`.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.MainTheorems`

**Lean:** `StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper`, in `Papers.FerreiraGomesUcer2025.SimplePower.Main`

```lean
StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper {d : ℕ} [Fact (0 < d)]
  (V : StationaryMFGChallenge.Field d)
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d)
  (hmon : StationaryMFGChallenge.Hamiltonian.HypothesisMonotone H DpH)
  (hpow : StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth H DpH)
  (hV :
    StationaryMFGChallenge.Periodic.MemLpPer
      (ENNReal.ofReal (StationaryMFGChallenge.Hamiltonian.betaBar' hpow.β)) V)
  (hVPer : StationaryMFGChallenge.Periodic.IsPeriodic V) :
  ∃ m u Du,
    StationaryMFGChallenge.Solutions.Strong.IsStrongSolution V H
        (StationaryMFGChallenge.Hamiltonian.JsimpleExt DpH) Du m u ∧
      StationaryMFGChallenge.SolutionRegularity hpow.α hpow.β m u Du
```

**Proof record:** [[FGU-Theorem-Simple-Power-Growth.proof]]

## Lean dependencies

- [[FGU-Exponents]]
- [[FGU-Monotonicity-Assumption]]
- [[FGU-Partial-Derivative]]
- [[FGU-Periodic-Function]]
- [[FGU-Power-Growth-Assumption]]
- [[FGU-Simple-Flux]]
- [[FGU-Solution-Regularity]]
- [[FGU-Strong-Solution]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
