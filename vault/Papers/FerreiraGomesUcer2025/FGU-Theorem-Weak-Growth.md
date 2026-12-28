---
type: "theorem"
title: "Weak solutions under weak growth"
summary: "Monotonicity and weak growth give a weak solution in the natural spaces."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper"]
challenge: "Challenges.Papers.FerreiraGomesUcer2025.MainTheorems"
task: "FGU-MAIN-WEAK"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

Let $d \ge 1$, and let $Q$ be the [[FGU-Unit-Cube|unit cube]] in $\mathbb{R}^d$. Let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $D_pH : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ satisfy the [[FGU-Monotonicity-Assumption|monotonicity assumption]], which includes (H1), and have [[FGU-Weak-Growth-Assumption|weak growth]] with constants $C, \alpha, \beta$ and some bound $f$. Let $\bar\beta, \bar\gamma, \bar\beta'$ be the [[FGU-Exponents|exponents]] of $\alpha$ and $\beta$. Let $V : \mathbb{R}^d \to \mathbb{R}$ be [[FGU-Periodic-Function|periodic]], with $V \in L^{\bar\beta'}(Q)$.

Then there are functions $m, u : \mathbb{R}^d \to \mathbb{R}$ and a [[FGU-Partial-Derivative|gradient field]] $Du$ such that $(m, u, Du)$ is a [[FGU-Weak-Solution|weak solution]] for $V$, $H$ and $D_pH$, and the triple has the [[FGU-Solution-Regularity|solution regularity]] with constants $\alpha, \beta$. That is:
- $m \in L^{\bar\beta}(Q)$ and $m \ge 0$ almost everywhere on $Q$;
- $Du$ is a [[FGU-Sobolev-Gradient|Sobolev gradient]] of $u$ with exponent $\bar\gamma$: $u \in L^{\bar\gamma}(Q)$, and for each $i$, the component $D_i u$ of $Du$ is in $L^{\bar\gamma}(Q)$ and is the [[FGU-Weak-Partial-Derivative|weak $i$-th partial derivative]] of $u$.

The definition of a weak solution includes that its integrand is integrable for every test pair, so this conclusion does too.

## Why it matters

It's the paper's third main theorem, for Hamiltonians with only minimal growth control.

## Proof idea

With so little growth control, the Hamiltonian itself is regularized by infimal convolution, in the variable $p$. The regularized problem falls under the earlier methods, and its solutions satisfy the weak inequality. Uniform estimates from the lower bound, and Minty's argument, pass to the limit. The proof gives a weak solution only. It is proved in `Papers.FerreiraGomesUcer2025.WeakGrowth` (task FGU-WG-LIMIT and its predecessors), following the paper's steps with the regularization $\varepsilon_n = 1/(n+1)$ in both the Hamiltonian and the operator.

## Fidelity

This is `thm:main-weak.power.growth`. The statement is the challenge submitted to the Palomar registry, adopted verbatim, and replaces the previous target here.

- **Integrability of the weak integrand is concluded.** [[FGU-Weak-Solution]] requires, for every test pair, that its integrand is integrable on $Q$ and has nonnegative integral, so the conclusion can't hold through Lean's convention that the integral of a non-integrable function is $0$. The first version of the submitted challenge concluded the inequality alone; the submission's commit `580ce02` restored integrability.
- **Other integrals.** [[FGU-Weak-Partial-Derivative]] no longer requires $u \in L^1(Q)$. The conclusion gives $u \in L^{\bar\gamma}(Q)$ with $\bar\gamma > 1$, which supplies it.
- **Test class.** [[FGU-Weak-Test-Pair]] bounds test densities below at every point, where the paper and the previous version use an essential bound. Its note argues that the same inequalities are tested.
- **Uniform majorant.** [[FGU-Weak-Growth-Assumption]] has one continuous bound $f$, uniform in $x$. The paper's wording is ambiguous on this, and that note records the point for the author.

- **Dimension.** The theorem assumes $d \ge 1$, as `[Fact (0 < d)]`. The previous version here ranged over all $d \in \mathbb{N}$, including $0$, so this one is weaker in that case. Nothing compensates: dimension zero is simply not covered. The earlier note recorded that the paper doesn't fix whether its natural numbers include zero; whether the paper intends $d = 0$ needs checking.
- **Conclusion in two parts.** The conclusion is a solution predicate and [[FGU-Solution-Regularity]]. The previous version put $m, u \in L^1$, $m \ge 0$ and the weak-gradient link inside the solution predicate, and repeated the stronger regularity in the conclusion. Together, the two parts give the same regularity as before. But the solution predicate alone no longer excludes spurious candidates, and must be read with the regularity.
- **Constants.** $C$, $\alpha$ and $\beta$ are no longer arguments of the theorem. They are fields of the growth assumption, and the theorem holds for every such assumption, so nothing changes.
- **(H1) once.** (H1) is assumed only through [[FGU-Monotonicity-Assumption]]. The previous growth assumptions repeated it. The hypotheses are the same.
- **Representatives and periodicity.** Periodic $V$ represents the paper's potential on the torus; the paper has no such hypothesis because its $V$ lives on the torus. Returned functions are cube representatives: restriction and periodization produce torus functions. The periodic weak-derivative tests enforce the matching-face condition, not just an interior cube derivative.
- **Norm.** The growth assumption uses the coordinate sup norm. It is equivalent to the Euclidean norm, with a possible increase of $C$; the numerical constant isn't preserved. The exponents and the class of Hamiltonians are unchanged. This is argued, not proved in Lean.
- **Measurability of the regularized Hamiltonian.** The proof defines $H^\varepsilon$ for every $x$ as an infimum over rational $q$, which is jointly Borel and periodic, and shows it equals the infimum over $\mathbb{R}^d$ where $H(x,\cdot,m)$ is continuous. The paper proves measurability through its semi-explicit formula for the minimizer (lines 1668–1686). The rational-infimum route was the owner's choice on 10 December 2026 (`docs/FGU_T3_ROADMAP.md`, decision 1); it changes how one step is proved, not the strategy or the statement.
- **Measurability.** The author's decision of 2 November in `docs/SPEC_CHANGES.md` reads Hamiltonian measurability as Borel. The Lebesgue-only case remains the separate task FGU-LEBESGUE-COROLLARY; see [[FGU-Regularity-H]].
- **Proof status.** All three of the paper's main theorems are proved in this project: [[FGU-Theorem-Congestion-Growth]] in `Papers.FerreiraGomesUcer2025.Congestion.Main`, [[FGU-Theorem-Simple-Power-Growth]] in `Papers.FerreiraGomesUcer2025.SimplePower.Main`, and this one in `Papers.FerreiraGomesUcer2025.WeakGrowth.Limit` (task FGU-WG-LIMIT), and all three are in the solution module `Papers.FerreiraGomesUcer2025.MainTheorems`.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.MainTheorems`

**Lean:** `StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper`, in `Papers.FerreiraGomesUcer2025.WeakGrowth.Limit`

```lean
StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper {d : ℕ}
  [Fact (0 < d)] {H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ}
  {DpH :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d}
  (V : StationaryMFGChallenge.Field d)
  (hmon : StationaryMFGChallenge.Hamiltonian.HypothesisMonotone H DpH)
  (hweak : StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth H DpH)
  (hV :
    StationaryMFGChallenge.Periodic.MemLpPer
      (ENNReal.ofReal (StationaryMFGChallenge.Hamiltonian.betaBar' hweak.β)) V)
  (hVPer : StationaryMFGChallenge.Periodic.IsPeriodic V) :
  ∃ m u Du,
    StationaryMFGChallenge.Solutions.Weak.IsWeakSolution V H DpH Du m u ∧
      StationaryMFGChallenge.SolutionRegularity hweak.α hweak.β m u Du
```

**Proof record:** [[FGU-Theorem-Weak-Growth.proof]]

## Lean dependencies

- [[FGU-Exponents]]
- [[FGU-Monotonicity-Assumption]]
- [[FGU-Partial-Derivative]]
- [[FGU-Periodic-Function]]
- [[FGU-Solution-Regularity]]
- [[FGU-Unit-Cube]]
- [[FGU-Weak-Growth-Assumption]]
- [[FGU-Weak-Solution]]
<!-- generated:end -->
