---
type: "theorem"
title: "Equivalence of VI-solutions and MFG-solutions (Theorem 1.6)"
summary: "A VI-solution with the five integrability bounds is an MFG-solution."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Theorems.weak_is_strong"]
challenge: "Challenges.Papers.GomesUcer2026.MainTheorems"
task: "GU-MAIN-WEAK-IS-STRONG"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $d\ge1$, $T\in\mathbb{R}$, and let $H,D_pH$ and the [[GU-Unit-Cube|fields]] $m_0,u_T$ form a [[GU-Problem-Setting|setting of Problem 1]]. Assume [[GU-Monotonicity-Assumption|monotonicity]], [[GU-Power-Growth-Assumption|basic power growth]] with constants $C,\alpha,\beta$ and potential $V$, and a witness $R$ of [[GU-Highest-Order-Free|Assumption 5]] for these growth data.

Let $m,u$ be [[GU-Cylinder|space-time fields]], $Du$ a gradient field, $\nu$ a finite signed measure, $u_0,u^{\rm tr}_T$ fields, such that $(m,u,Du,\nu,u_0,u^{\rm tr}_T)$ is a [[GU-VI-Solution|VI-solution]], $(m,Du,\nu)$ satisfy the [[GU-Solution-Regularity|integrability bounds]] with exponents $\alpha,\beta$, and $(Du,\nu)$ satisfy the [[GU-HJ-Upper-Integrability|Hamilton–Jacobi upper bound]] with exponent $\beta$.

Then the same tuple is an [[GU-MFG-Solution|MFG-solution]].

## Why it matters

It shows that the variational inequality constructed in [[GU-Theorem-Weak-Exists]] solves the original system, and it is the equivalence behind [[GU-Value-Class]].

## Proof idea

As in the paper: a VI-solution is tested against BV competitors, which are approximated by half mollification in time and mollification in space, with Assumption 5 controlling the error (Step 2, `Strong*`, `StrongStep2*`); the BV calculus of the cylinder (traces, Green's formula, gluing) then gives the Hamilton–Jacobi equation, the singular part $u_t^s\ge0$ (derived from the variational inequality, as in the paper) and the transport equation. The proof follows the paper's, in the cylinder model $\mathbb R\times\mathbb T^d$ of the package `Papers.GomesUcer2026`, and a dictionary between the cube model of the challenge and the cylinder (the `Bridge*` files) carries the result over. Its departures from the printed argument, the gaps it repairs and the hypotheses the paper leaves tacit are listed in `docs/proposals/GU-SUMMARY.md`, sections 5 to 7.

## Fidelity

This is Theorem 1.6 (`weak.is.strong`), `main.tex`, l. 373–377.

- **Same data.** The paper says "$(m,u)$ is a solution to Problem 1". The Lean concludes for the same derivative data $Du,\nu,u_0,u^{\rm tr}_T$, which are unique up to null sets, so nothing is lost.
- **Hypotheses.** The paper's hypothesis is a VI-solution satisfying (1.1)–(1.5); the Lean takes those as `hvi`, `hreg`, `hH`. No lower bound (7A, 7B) is assumed, as in the paper.
- **Divergences** of [[GU-Problem-Setting]], [[GU-BV-Function]], [[GU-VI-Solution]], [[GU-MFG-Solution]] and [[GU-Highest-Order-Free]] apply, in particular the extended-integral convention of the VI-solution, the iterated almost-everywhere quantifiers of Assumption 5, and the unresolved question on the exponent $1-1/C$.
- **Dimension.** $d\ge1$ is assumed through `[Fact (0 < d)]`.

**Point for the author.** The pair of conditions replacing the distributional Hamilton–Jacobi inequality ([[GU-MFG-Solution]]), and the exponent $1-1/C$ of Assumption 5 ([[GU-Highest-Order-Free]]).

**Measurability of $H$.** The challenge's `ProblemSetting` asks, as the paper does, only that $H$ be measurable in $(t,x)$ on $Q$: each section $(t,x)\mapsto H(t,x,p,m)$, $m\ge0$, is Lebesgue measurable, which with the continuity in $(p,m)$ makes $H$ a Carathéodory function. This covers both readings of the paper's "measurable" (see [[GU-Problem-Setting]]). The proof needs a jointly measurable $H$ only inside almost-everywhere statements, and takes it from the library's [[Caratheodory-Measurable-Version]]: $H$ agrees with a jointly Borel function at every $(p,m)$, $m\ge0$, for almost every $(t,x)$ (`Papers.GomesUcer2026.exists_measurable_version_H`). Until 30 November 2026 the challenge assumed joint Borel measurability, a restriction recorded as the finding `GU-BOREL-H`, which this change resolves.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesUcer2026.MainTheorems`

**Lean:** `TimeDependentMFGChallenge.Theorems.weak_is_strong`, in `Papers.GomesUcer2026.MainTheorems`

```lean
TimeDependentMFGChallenge.Theorems.weak_is_strong {d : ℕ} [Fact (0 < d)] (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : TimeDependentMFGChallenge.Hamiltonian.ProblemSetting T H DpH m₀ uT)
  (hmon : TimeDependentMFGChallenge.Hamiltonian.HypothesisMonotone T H DpH)
  (hpow : TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth T H DpH)
  (hhigh : TimeDependentMFGChallenge.Hamiltonian.HypothesisHighestOrderFree T H hpow)
  (m u : TimeDependentMFGChallenge.STField d) (Du : TimeDependentMFGChallenge.STGradient d)
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d))
  (u0 uEnd : TimeDependentMFGChallenge.Field d)
  (hvi : TimeDependentMFGChallenge.IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd)
  (hreg : TimeDependentMFGChallenge.SolutionRegularity T hpow.α hpow.β m Du ν)
  (hH : TimeDependentMFGChallenge.HJUpperIntegrability T hpow.β H Du ν) :
  TimeDependentMFGChallenge.IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd
```

**Proof record:** [[GU-Theorem-Weak-Is-Strong.proof]]

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-HJ-Upper-Integrability]]
- [[GU-Highest-Order-Free]]
- [[GU-MFG-Solution]]
- [[GU-Monotonicity-Assumption]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Problem-Setting]]
- [[GU-Solution-Regularity]]
- [[GU-Unit-Cube]]
- [[GU-VI-Solution]]
<!-- generated:end -->
