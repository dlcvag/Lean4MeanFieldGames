---
type: "theorem"
title: "Existence of VI-solutions (Theorem 1.5)"
summary: "Monotonicity, power growth and a lower bound give a VI-solution with the integrability bounds."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Theorems.weak_exists"]
challenge: "Challenges.Papers.GomesUcer2026.MainTheorems"
task: "GU-MAIN-WEAK-EXISTS"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $d\ge1$, $T\in\mathbb{R}$, and let $H$, $D_pH$ and the [[GU-Unit-Cube|fields]] $m_0$, $u_T$ form a [[GU-Problem-Setting|setting of Problem 1]]. Assume [[GU-Monotonicity-Assumption|monotonicity]], and [[GU-Power-Growth-Assumption|basic power growth]] with constants $C,\alpha,\beta$ and potential $V$. Assume either the [[GU-Lagrangian-Lower-Bound|Lagrangian lower bound]] or that $m_0$ is [[GU-Positive-Initial-Density|strictly positive]].

Then there exist [[GU-Cylinder|space-time fields]] $m,u$, a gradient field $Du$, a finite signed measure $\nu$ and fields $u_0,u^{\rm tr}_T$ such that
- $(m,u,Du,\nu,u_0,u^{\rm tr}_T)$ is a [[GU-VI-Solution|VI-solution]];
- $(m,Du,\nu)$ satisfy the [[GU-Solution-Regularity|integrability bounds]] with exponents $\alpha,\beta$;
- if the pair satisfies [[GU-No-Density-High-Order|Assumption 3]] for the same growth data, then $(Du,\nu)$ satisfy the [[GU-HJ-Upper-Integrability|Hamilton–Jacobi upper bound]] with exponent $\beta$.

## Why it matters

It is the existence theorem of the paper: the first step toward an MFG-solution, through [[GU-Theorem-Weak-Is-Strong]].

## Proof idea

As in the paper: the problem is regularized by the monotone term $\varepsilon(|Du|^{\gamma}+|u_t|^{\gamma})$, the regularized variational inequality is solved by Minty's argument (`RegExist*`, `Minty*`), uniform energy and cross estimates are derived (`Basic*`, `Cross*`, `Lower*`), and the limit $\varepsilon\to0$ is taken with Minty's argument for the monotone variational inequality (`Limit*`, `Fifth*`). The proof follows the paper's, in the cylinder model $\mathbb R\times\mathbb T^d$ of the package `Papers.GomesUcer2026`, and a dictionary between the cube model of the challenge and the cylinder (the `Bridge*` files) carries the result over. Its departures from the printed argument, the gaps it repairs and the hypotheses the paper leaves tacit are listed in `docs/proposals/GU-SUMMARY.md`, sections 5 to 7.

## Fidelity

This is Theorem 1.5 (`weak.exists`), `main.tex`, l. 352–367.

- **Growth data.** The Lean takes the growth data as a structure `hpow`, so the theorem holds for every admissible choice of constants; $\alpha,\beta$ are read as `hpow.α`, `hpow.β`.
- **Conclusion.** The paper's bounds (1.1)–(1.4) and, under Assumption 3, (1.5) are as in [[GU-Solution-Regularity]] and [[GU-HJ-Upper-Integrability]], with the divergences recorded there. The implication in the third bullet is inside the existential, but Assumption 3 does not depend on the witnesses, so it is equivalent to the paper's "moreover".
- **Divergences of the setting.** All of those of [[GU-Problem-Setting]] (periodicity outside $Q$, $D_pH$ the derivative at $m=0$, periodic data on $\mathbb{R}^d$), of [[GU-Cylinder]] (cube model of the torus, sup norm, bare functions), of [[GU-BV-Function]] (BV by witnesses, traces by Green's identity) and of [[GU-VI-Solution]] (extended integral).
- **Dimension.** The theorem assumes $d\ge1$ through `[Fact (0 < d)]`; the paper takes $d\in\mathbb{N}$.
- **Density.** $m\ge0$ almost everywhere is part of [[GU-VI-Solution]] and $m\in L^\beta$ of the bounds, so $m$ is a [[GU-Density|density in $L^\beta$]].
- **Hypotheses.** They are satisfiable; the paper gives examples (l. 444–448).

**Point for the author.** See the points in [[GU-Problem-Setting]], [[GU-BV-Function]], [[GU-VI-Solution]], [[GU-Solution-Regularity]] and [[GU-HJ-Upper-Integrability]] for the parts of this statement that depend on a reading of the paper.

**Measurability of $H$.** The challenge's `ProblemSetting` asks, as the paper does, only that $H$ be measurable in $(t,x)$ on $Q$: each section $(t,x)\mapsto H(t,x,p,m)$, $m\ge0$, is Lebesgue measurable, which with the continuity in $(p,m)$ makes $H$ a Carathéodory function. This covers both readings of the paper's "measurable" (see [[GU-Problem-Setting]]). The proof needs a jointly measurable $H$ only inside almost-everywhere statements, and takes it from the library's [[Caratheodory-Measurable-Version]]: $H$ agrees with a jointly Borel function at every $(p,m)$, $m\ge0$, for almost every $(t,x)$ (`Papers.GomesUcer2026.exists_measurable_version_H`). Until 30 November 2026 the challenge assumed joint Borel measurability, a restriction recorded as the finding `GU-BOREL-H`, which this change resolves.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesUcer2026.MainTheorems`

**Lean:** `TimeDependentMFGChallenge.Theorems.weak_exists`, in `Papers.GomesUcer2026.MainTheorems`

```lean
TimeDependentMFGChallenge.Theorems.weak_exists {d : ℕ} [Fact (0 < d)] (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : TimeDependentMFGChallenge.Hamiltonian.ProblemSetting T H DpH m₀ uT)
  (hmon : TimeDependentMFGChallenge.Hamiltonian.HypothesisMonotone T H DpH)
  (hpow : TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth T H DpH)
  (hlow :
    TimeDependentMFGChallenge.Hamiltonian.HypothesisLagrangianLowerBound T H ∨
      TimeDependentMFGChallenge.Hamiltonian.HypothesisPositiveInitialDensity m₀) :
  ∃ m u Du ν u0 uEnd,
    TimeDependentMFGChallenge.IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd ∧
      TimeDependentMFGChallenge.SolutionRegularity T hpow.α hpow.β m Du ν ∧
        (TimeDependentMFGChallenge.Hamiltonian.HypothesisNoDensityHighOrder T H hpow →
          TimeDependentMFGChallenge.HJUpperIntegrability T hpow.β H Du ν)
```

**Proof record:** [[GU-Theorem-Weak-Exists.proof]]

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-HJ-Upper-Integrability]]
- [[GU-Lagrangian-Lower-Bound]]
- [[GU-Monotonicity-Assumption]]
- [[GU-No-Density-High-Order]]
- [[GU-Positive-Initial-Density]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Problem-Setting]]
- [[GU-Solution-Regularity]]
- [[GU-Unit-Cube]]
- [[GU-VI-Solution]]
<!-- generated:end -->
