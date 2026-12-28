---
type: "theorem"
title: "Maximal MFG-solutions (Theorem 1.8)"
summary: "For a density with a value function there is a maximal one dominating all subsolutions; under semi-strict monotonicity the density is unique."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Theorems.maximal_u_exists"]
challenge: "Challenges.Papers.GomesUcer2026.MainTheorems"
task: "GU-MAIN-MAXIMAL-U"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $d\ge1$, $T\in\mathbb{R}$, and let $H,D_pH$ and the [[GU-Unit-Cube|fields]] $m_0,u_T$ form a [[GU-Problem-Setting|setting of Problem 1]]. Assume [[GU-Monotonicity-Assumption|monotonicity]], [[GU-Power-Growth-Assumption|basic power growth]] with constants $C,\alpha,\beta$ and potential $V$, and a witness of [[GU-Highest-Order-Free|Assumption 5]] for these growth data. Write $Q$ for the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]], $\mathcal{U}(m)$ for the [[GU-Value-Class|value class]] and $\mathcal{S}(m)$ for the [[GU-Subsolution-Class|subsolution class]]. Then both of the following hold.

**(I)** If [[GU-No-Density-High-Order|Assumption 3]] and [[GU-No-Time-Space-High-Order|Assumption 4]] hold for the growth data, then for every [[GU-Density|density $m$ in $L^\beta$]] with $\mathcal{U}(m)$ nonempty there is $u^*\in\mathcal{U}(m)$ such that
- $u\le u^*$ almost everywhere in $Q$ for every $u\in\mathcal{S}(m)$;
- for every $u$: $u\in\mathcal{U}(m)$ if and only if $u\in\mathcal{S}(m)$, $u=u^*$ almost everywhere on $\{m>0\}$, and the [[GU-Initial-Traces-Agree|initial traces]] of $u$ and $u^*$ agree on $\{m_0>0\}$.

**(II)** If [[GU-Semi-Strict-Monotonicity|semi-strict monotonicity]] and [[GU-Joint-High-Order-Free|Assumption 6]] hold, then any two densities $m_1,m_2$ in $L^\beta$ with $\mathcal{U}(m_1)$ and $\mathcal{U}(m_2)$ nonempty are equal almost everywhere in $Q$.

## Why it matters

It is the structure theorem of the paper: the maximal value function, the characterization of all value functions, and uniqueness of the density. It is the input to [[GU-Theorem-Strong-Exists]].

## Proof idea

As in the paper: (I) a maximizing sequence of subsolutions, bounded above by an a priori bound the paper leaves implicit (`upper_bound_of_subsolution`), its supremum, and the cross estimates for $u$ give the maximal $u^*$ (`MaximalI*`, `MaximalCross*`, `MaximalLub`, `MaximalMax`); (II) uniqueness of $m$ from semi-strict monotonicity and the triple-difference bound (`Uniqueness*`), with the quantifier order of Assumption 6 repaired through a countable dense reduction, which uses a jointly Borel version of $H$ (`exists_measurable_version_H`). The proof follows the paper's, in the cylinder model $\mathbb R\times\mathbb T^d$ of the package `Papers.GomesUcer2026`, and a dictionary between the cube model of the challenge and the cylinder (the `Bridge*` files) carries the result over. Its departures from the printed argument, the gaps it repairs and the hypotheses the paper leaves tacit are listed in `docs/proposals/GU-SUMMARY.md`, sections 5 to 7.

## Fidelity

This is Theorem 1.8 (`maximal-u-exists`), `main.tex`, l. 403–419.

- **One theorem, two conjuncts.** (I) and (II) each carry their own extra hypotheses, as in the paper. Hypothesis 1 is stated once (`hmon`) and Assumption 1$^+$ is added in (II); the paper's (II) says "also hold", so this is faithful.
- **Uniqueness of $u^*$.** The paper says "a necessarily unique $u^*$". The Lean asserts existence and the two bullets; uniqueness up to null sets follows from them and is not a separate conjunct.
- **(II).** The paper says there is "at most one $m$"; the Lean says two such densities are equal almost everywhere, since $m$ is a function. Both $m_i$ must be densities in $L^\beta$ with nonempty classes.
- **Initial traces.** The second bullet uses [[GU-Initial-Traces-Agree]]; the quantification over all traces holds vacuously if no trace exists, which cannot happen for elements of $\mathcal{S}(m)$.
- **Divergences** of [[GU-Value-Class]] (defined through MFG-solutions only; empty unless $m\in L^\beta$, $m\ge0$) and of the setting, the cube model and the BV formalization apply.
- **Dimension.** $d\ge1$ through `[Fact (0 < d)]`.

**Point for the author.**
- Equality of initial traces "a.e. in $\{m_0>0\}$" (l. 412): is it for Lebesgue measure on $\mathbb{T}^d$?
- The two "equivalent conditions" of Definition 1.7 (see [[GU-Value-Class]]).
- Iterated a.e. quantifiers in Assumptions 4–6: the owner, an author of the paper, ruled on 16 December 2026 that either reading is acceptable and that the Lean keeps the iterated form (see [[GU-No-Time-Space-High-Order]]).

**Measurability of $H$.** The challenge's `ProblemSetting` asks, as the paper does, only that $H$ be measurable in $(t,x)$ on $Q$: each section $(t,x)\mapsto H(t,x,p,m)$, $m\ge0$, is Lebesgue measurable, which with the continuity in $(p,m)$ makes $H$ a Carathéodory function. This covers both readings of the paper's "measurable" (see [[GU-Problem-Setting]]). The proof needs a jointly measurable $H$ only inside almost-everywhere statements, and takes it from the library's [[Caratheodory-Measurable-Version]]: $H$ agrees with a jointly Borel function at every $(p,m)$, $m\ge0$, for almost every $(t,x)$ (`Papers.GomesUcer2026.exists_measurable_version_H`). Until 30 November 2026 the challenge assumed joint Borel measurability, a restriction recorded as the finding `GU-BOREL-H`, which this change resolves.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesUcer2026.MainTheorems`

**Lean:** `TimeDependentMFGChallenge.Theorems.maximal_u_exists`, in `Papers.GomesUcer2026.MainTheorems`

```lean
TimeDependentMFGChallenge.Theorems.maximal_u_exists {d : ℕ} [Fact (0 < d)] (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : TimeDependentMFGChallenge.Hamiltonian.ProblemSetting T H DpH m₀ uT)
  (hmon : TimeDependentMFGChallenge.Hamiltonian.HypothesisMonotone T H DpH)
  (hpow : TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth T H DpH)
  (hhigh : TimeDependentMFGChallenge.Hamiltonian.HypothesisHighestOrderFree T H hpow) :
  (TimeDependentMFGChallenge.Hamiltonian.HypothesisNoDensityHighOrder T H hpow →
      TimeDependentMFGChallenge.Hamiltonian.HypothesisNoTimeSpaceHighOrder T H hpow →
        ∀ (m : TimeDependentMFGChallenge.STField d),
          TimeDependentMFGChallenge.IsDensity T hpow.β m →
            (TimeDependentMFGChallenge.ValueClassU T H DpH m₀ uT hpow.α hpow.β m).Nonempty →
              ∃ ustar ∈ TimeDependentMFGChallenge.ValueClassU T H DpH m₀ uT hpow.α hpow.β m,
                (∀ u ∈ TimeDependentMFGChallenge.SubsolutionClassS T H uT hpow.α hpow.β m,
                    ∀ᵐ (z :
                      TimeDependentMFGChallenge.SpaceTime
                        d) ∂TimeDependentMFGChallenge.Cylinder.cylMeasure T d,
                      u z ≤ ustar z) ∧
                  ∀ (u : TimeDependentMFGChallenge.STField d),
                    u ∈ TimeDependentMFGChallenge.ValueClassU T H DpH m₀ uT hpow.α hpow.β m ↔
                      u ∈ TimeDependentMFGChallenge.SubsolutionClassS T H uT hpow.α hpow.β m ∧
                        (∀ᵐ (z :
                            TimeDependentMFGChallenge.SpaceTime
                              d) ∂TimeDependentMFGChallenge.Cylinder.cylMeasure T d,
                            0 < m z → u z = ustar z) ∧
                          TimeDependentMFGChallenge.InitialTracesAgree T m₀ u ustar) ∧
    (TimeDependentMFGChallenge.Hamiltonian.HypothesisSemiStrictMonotone T H DpH →
      TimeDependentMFGChallenge.Hamiltonian.HypothesisJointHighOrderFree T H hpow →
        ∀ (m₁ m₂ : TimeDependentMFGChallenge.STField d),
          TimeDependentMFGChallenge.IsDensity T hpow.β m₁ →
            TimeDependentMFGChallenge.IsDensity T hpow.β m₂ →
              (TimeDependentMFGChallenge.ValueClassU T H DpH m₀ uT hpow.α hpow.β m₁).Nonempty →
                (TimeDependentMFGChallenge.ValueClassU T H DpH m₀ uT hpow.α hpow.β m₂).Nonempty →
                  ∀ᵐ (z :
                    TimeDependentMFGChallenge.SpaceTime
                      d) ∂TimeDependentMFGChallenge.Cylinder.cylMeasure T d,
                    m₁ z = m₂ z)
```

**Proof record:** [[GU-Theorem-Maximal-U-Exists.proof]]

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Density]]
- [[GU-Highest-Order-Free]]
- [[GU-Initial-Traces-Agree]]
- [[GU-Joint-High-Order-Free]]
- [[GU-Monotonicity-Assumption]]
- [[GU-No-Density-High-Order]]
- [[GU-No-Time-Space-High-Order]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Problem-Setting]]
- [[GU-Semi-Strict-Monotonicity]]
- [[GU-Subsolution-Class]]
- [[GU-Unit-Cube]]
- [[GU-Value-Class]]
<!-- generated:end -->
