---
type: "theorem"
title: "MFG-solutions and VI-solutions are the same, with the integrability bounds"
summary: "Under Assumptions 1, 2 and 5 and the five bounds, the two solution concepts agree, and so do the two readings of the class U(m)."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Supplementary.isMFGSolution_iff_isVISolution", "TimeDependentMFGChallenge.Supplementary.mem_valueClassU_iff"]
challenge: "Challenges.Papers.GomesUcer2026.Supplementary"
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $d\ge1$ and let $H,D_pH,m_0,u_T$ form a [[GU-Problem-Setting|setting of Problem 1]]. Assume [[GU-Monotonicity-Assumption|monotonicity]], [[GU-Power-Growth-Assumption|basic power growth]] with exponents $\alpha,\beta$, and [[GU-Highest-Order-Free|Assumption 5]] for these growth data. Let $m,u$ be [[GU-Cylinder|space-time fields]].

1. Let $Du$ be a [[GU-Unit-Cube|gradient field]], $\nu$ a finite signed measure and $u_0,u^{\rm tr}_T$ fields, such that $(m,Du,\nu)$ satisfies the [[GU-Solution-Regularity|integrability bounds]] and $(Du,\nu)$ the [[GU-HJ-Upper-Integrability|Hamilton–Jacobi upper bound]]. Then $(m,u,Du,\nu,u_0,u^{\rm tr}_T)$ is an [[GU-MFG-Solution|MFG-solution]] if and only if it is a [[GU-VI-Solution|VI-solution]].

2. The function $u$ is in the [[GU-Value-Class|class $\mathcal U(m)$]] if and only if there are $Du,\nu,u_0,u^{\rm tr}_T$ with these bounds such that $(m,u,Du,\nu,u_0,u^{\rm tr}_T)$ is a VI-solution.

## Why it matters

Definition 1.7 describes $\mathcal U(m)$ by "the following two equivalent conditions". [[GU-Value-Class]] uses the first, and this shows that the second gives the same class.

## Proof idea

A VI-solution is an MFG-solution by [[GU-Theorem-Weak-Is-Strong]]. The converse is the paper's Lemma `strong.is.weak`: monotonicity at $(Du,m)$ and $(D\upsilon,\mu)$, integrated with the transport equation tested by $\upsilon-u_T$ and with the inequality `def:singular-and-terminal`, and then the signs of $u_t^{\rm s}$ and of $u_T-u(T,\cdot)$. It is proved on the cylinder $\mathbb{R}\times\mathbb{T}^d$ and carried to the cube model.

## Fidelity

This is the equivalence asserted in Definition 1.7 (`def:Um`, `main.tex`, l. 380–386), which refers to Theorem 1.6 and Lemma `strong.is.weak`.

- **Assumptions.** The line before the definition says that the assumptions of Theorem 1.6 are in force, and those are the assumptions here.
- **The lemma alone.** The paper states `strong.is.weak` under Assumption 1 only, for every MFG-solution. Here that direction is used with Assumption 2 and the integrability bounds, which is all that Definition 1.7 needs. The lemma in the paper's generality isn't stated.
- **Dimension.** $d\ge1$ is assumed, as in [[GU-Theorem-Weak-Is-Strong]], on which the proof rests. If the paper's $d$ may be $0$, that case isn't covered.
- **Same data.** Both conditions are for the same $Du$, $\nu$ and traces, which $u$ determines up to null sets.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesUcer2026.Supplementary`

**Lean:** `TimeDependentMFGChallenge.Supplementary.isMFGSolution_iff_isVISolution`, in `Papers.GomesUcer2026.Supplementary`

```lean
TimeDependentMFGChallenge.Supplementary.isMFGSolution_iff_isVISolution {d : ℕ} [Fact (0 < d)]
  (T : ℝ) (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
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
  (hreg : TimeDependentMFGChallenge.SolutionRegularity T hpow.α hpow.β m Du ν)
  (hH : TimeDependentMFGChallenge.HJUpperIntegrability T hpow.β H Du ν) :
  TimeDependentMFGChallenge.IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd ↔
    TimeDependentMFGChallenge.IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd
```

**Proof record:** [[GU-MFG-Iff-VI.proof]]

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
- [[GU-Value-Class]]
<!-- generated:end -->
