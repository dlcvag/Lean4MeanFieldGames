---
type: "theorem"
title: "Existence of a maximal MFG-solution (Corollary 1.9)"
summary: "Under semi-strict monotonicity and the triple-difference bound there is a regular MFG pair that is maximal among all of them."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Theorems.strong_exists"]
challenge: "Challenges.Papers.GomesUcer2026.MainTheorems"
task: "GU-MAIN-STRONG-EXISTS"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $d\ge1$, $T\in\mathbb{R}$, and let $H,D_pH$ and the [[GU-Unit-Cube|fields]] $m_0,u_T$ form a [[GU-Problem-Setting|setting of Problem 1]]. Assume [[GU-Semi-Strict-Monotonicity|semi-strict monotonicity]], [[GU-Power-Growth-Assumption|basic power growth]] with constants $C,\alpha,\beta$ and potential $V$, [[GU-Joint-High-Order-Free|Assumption 6]] for these growth data, and either the [[GU-Lagrangian-Lower-Bound|Lagrangian lower bound]] or that $m_0$ is [[GU-Positive-Initial-Density|strictly positive]].

Then there exist [[GU-Cylinder|space-time fields]] $m,u$ such that $(m,u)$ is a [[GU-Regular-MFG-Pair|regular MFG pair]] with exponents $\alpha,\beta$, and for every regular MFG pair $(m',u')$:
- $m'=m$ almost everywhere in $Q$;
- $u'\le u$ almost everywhere in $Q$;
- $u'=u$ almost everywhere on $\{m>0\}$;
- the [[GU-Initial-Traces-Agree|initial traces]] of $u'$ and $u$ agree on $\{m_0>0\}$.

## Why it matters

It is the final result of the paper: the existence of a canonical solution of the mean-field game.

## Proof idea

As in the paper: [[GU-Theorem-Weak-Exists]], [[GU-Theorem-Weak-Is-Strong]] and [[GU-Theorem-Maximal-U-Exists]] combined, with Assumption 6 giving Assumptions 3, 4 and 5 under power growth for a larger constant, which the paper allows by redefining $C$ (`MainResults`, `MainResultsEnlarge`). The proof follows the paper's, in the cylinder model $\mathbb R\times\mathbb T^d$ of the package `Papers.GomesUcer2026`, and a dictionary between the cube model of the challenge and the cylinder (the `Bridge*` files) carries the result over. Its departures from the printed argument, the gaps it repairs and the hypotheses the paper leaves tacit are listed in `docs/proposals/GU-SUMMARY.md`, sections 5 to 7.

## Fidelity

This is Corollary 1.9 (`strong.exists`), `main.tex`, l. 428–442.

- **Uniqueness.** The paper says "there exists a unique pair $(m,u)$" with the three properties. The Lean states existence of a pair satisfying the first two and the third (maximality, with $m'=m$), from which uniqueness up to null sets follows by applying it in both orders; uniqueness is not a separate conjunct.
- **The first two bullets** of the paper are folded into [[GU-Regular-MFG-Pair]] (an MFG-solution with the five bounds).
- **Hypotheses.** Assumptions 3, 4, 5 are not assumed separately; the paper derives them from 6, and the Lean does not need them stated.
- **Initial traces** by [[GU-Initial-Traces-Agree]] with the arguments in the order $(u',u)$.
- **Divergences** of the setting ([[GU-Problem-Setting]]), the cube model, the BV formalization ([[GU-BV-Function]]) and the MFG-solution ([[GU-MFG-Solution]]) apply. Dimension $d\ge1$ is through `[Fact (0 < d)]`.

**Point for the author.**
- Does "unique pair" mean unique up to null sets, and is this implied by the third bullet? (l. 429)
- Equality of initial traces on $\{m_0>0\}$ is for Lebesgue measure on $\mathbb{T}^d$? (l. 438)
- The exponent $1-1/C$ in Assumption 6 ([[GU-Joint-High-Order-Free]]).

**Measurability of $H$.** The challenge's `ProblemSetting` asks, as the paper does, only that $H$ be measurable in $(t,x)$ on $Q$: each section $(t,x)\mapsto H(t,x,p,m)$, $m\ge0$, is Lebesgue measurable, which with the continuity in $(p,m)$ makes $H$ a Carathéodory function. This covers both readings of the paper's "measurable" (see [[GU-Problem-Setting]]). The proof needs a jointly measurable $H$ only inside almost-everywhere statements, and takes it from the library's [[Caratheodory-Measurable-Version]]: $H$ agrees with a jointly Borel function at every $(p,m)$, $m\ge0$, for almost every $(t,x)$ (`Papers.GomesUcer2026.exists_measurable_version_H`). Until 30 November 2026 the challenge assumed joint Borel measurability, a restriction recorded as the finding `GU-BOREL-H`, which this change resolves.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesUcer2026.MainTheorems`

**Lean:** `TimeDependentMFGChallenge.Theorems.strong_exists`, in `Papers.GomesUcer2026.MainTheorems`

```lean
TimeDependentMFGChallenge.Theorems.strong_exists {d : ℕ} [Fact (0 < d)] (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : TimeDependentMFGChallenge.Hamiltonian.ProblemSetting T H DpH m₀ uT)
  (hmon : TimeDependentMFGChallenge.Hamiltonian.HypothesisSemiStrictMonotone T H DpH)
  (hpow : TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth T H DpH)
  (hjoint : TimeDependentMFGChallenge.Hamiltonian.HypothesisJointHighOrderFree T H hpow)
  (hlow :
    TimeDependentMFGChallenge.Hamiltonian.HypothesisLagrangianLowerBound T H ∨
      TimeDependentMFGChallenge.Hamiltonian.HypothesisPositiveInitialDensity m₀) :
  ∃ m u,
    TimeDependentMFGChallenge.IsRegularMFGPair T H DpH m₀ uT hpow.α hpow.β m u ∧
      ∀ (m' u' : TimeDependentMFGChallenge.STField d),
        TimeDependentMFGChallenge.IsRegularMFGPair T H DpH m₀ uT hpow.α hpow.β m' u' →
          (∀ᵐ (z :
              TimeDependentMFGChallenge.SpaceTime
                d) ∂TimeDependentMFGChallenge.Cylinder.cylMeasure T d,
              m' z = m z) ∧
            (∀ᵐ (z :
                TimeDependentMFGChallenge.SpaceTime
                  d) ∂TimeDependentMFGChallenge.Cylinder.cylMeasure T d,
                u' z ≤ u z) ∧
              (∀ᵐ (z :
                  TimeDependentMFGChallenge.SpaceTime
                    d) ∂TimeDependentMFGChallenge.Cylinder.cylMeasure T d,
                  0 < m z → u' z = u z) ∧
                TimeDependentMFGChallenge.InitialTracesAgree T m₀ u' u
```

**Proof record:** [[GU-Theorem-Strong-Exists.proof]]

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Initial-Traces-Agree]]
- [[GU-Joint-High-Order-Free]]
- [[GU-Lagrangian-Lower-Bound]]
- [[GU-Positive-Initial-Density]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Problem-Setting]]
- [[GU-Regular-MFG-Pair]]
- [[GU-Semi-Strict-Monotonicity]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
