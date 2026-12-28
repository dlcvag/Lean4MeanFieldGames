---
type: "theorem"
title: "The distributional Hamilton–Jacobi inequality and the pair of conditions"
summary: "The inequality holds in the sense of distributions exactly when the singular part is nonnegative and the density satisfies it."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Supplementary.hjDistributional_iff", "TimeDependentMFGChallenge.Supplementary.hjDistributional_of_isMFGSolution"]
challenge: "Challenges.Papers.GomesUcer2026.Supplementary"
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

1. Let $T>0$, let $(u,Du,\nu,u_0,u^{\rm tr}_T)$ be a [[GU-BV-Function|bounded-variation datum]] on the [[GU-Cylinder|cylinder]] $Q$, let $H$ be any function and $m$ a space-time [[GU-Unit-Cube|field]] such that $H(\cdot,Du,m)$ is integrable on $Q$. Then $-u_t+H(t,x,Du,m)\le0$ holds [[GU-Distributional-HJ|in the sense of distributions]] if and only if [[GU-Time-Derivative-Parts|$u_t^{\rm s}\ge0$]] and $-u_t^{\rm ac}+H(t,x,Du,m)\le0$ almost everywhere on $Q$.

2. Let $H,D_pH,m_0,u_T$ form a [[GU-Problem-Setting|setting of Problem 1]] with [[GU-Power-Growth-Assumption|basic power growth]]. If $(m,u,Du,\nu,u_0,u^{\rm tr}_T)$ is an [[GU-MFG-Solution|MFG-solution]], then $H(\cdot,Du,m)$ is integrable on $Q$, and $-u_t+H(t,x,Du,m)\le0$ holds in the sense of distributions.

## Why it matters

[[GU-MFG-Solution]] states the pair of conditions. This shows that it says what Definition 1.1 says, and that the integrability the paper leaves tacit holds for every MFG-solution under Assumption 2, the growth assumption of all its theorems.

## Proof idea

For part 1, let $\sigma=u_t-H(\cdot,Du,m)\,dxdt$. The distributional inequality says that $\sigma$ is nonnegative against nonnegative tests with compact support in time. A cutoff in time and dominated convergence extend this to all nonnegative $C^1$ tests, and then $\sigma\ge0$ as a measure. By the Lebesgue decomposition, $\sigma\ge0$ exactly when the singular part of $u_t$ is nonnegative and $u_t^{\rm ac}\ge H(\cdot,Du,m)$ almost everywhere.

For part 2, the solution gives $H(\cdot,Du,m)=u_t^{\rm ac}$ almost everywhere on $\{m>0\}$. On $\{m=0\}$ it gives $H(\cdot,Du,m)\le u_t^{\rm ac}$, and Assumption 2 gives $H(\cdot,Du,m)\ge-CV$. So $|H(\cdot,Du,m)|\le CV+|u_t^{\rm ac}|$, which is integrable.

## Fidelity

This is the sentence after `def:hjb-strong` in Definition 1.1 (`main.tex`, l. 258–264): "By the Lebesgue decomposition of the measure $du_t$, this distributional inequality is equivalent to the pair of conditions".

- **Integrability.** The paper's claim presupposes that $H(\cdot,Du,m)$ is integrable, at least locally. Part 1 assumes it, and part 2 proves it for every MFG-solution under Assumption 2. Without a growth assumption it can fail, which is the finding `GU-MFG-SOLUTION-H-INTEGRABILITY`.
- **The terms of an MFG-solution.** Together, the two parts say that, under Assumption 2, [[GU-MFG-Solution]] and Definition 1.1 with the distributional inequality describe the same tuples. The other conditions are common to both.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesUcer2026.Supplementary`

**Lean:** `TimeDependentMFGChallenge.Supplementary.hjDistributional_iff`, in `Papers.GomesUcer2026.Supplementary`

```lean
TimeDependentMFGChallenge.Supplementary.hjDistributional_iff {d : ℕ} {T : ℝ} (hT : 0 < T)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (m u : TimeDependentMFGChallenge.STField d) (Du : TimeDependentMFGChallenge.STGradient d)
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d))
  (u0 uEnd : TimeDependentMFGChallenge.Field d)
  (hu : TimeDependentMFGChallenge.Cylinder.IsBVCylinder T u Du ν u0 uEnd)
  (hH :
    MeasureTheory.Integrable (fun z => H z (Du z) (m z))
      (TimeDependentMFGChallenge.Cylinder.cylMeasure T d)) :
  TimeDependentMFGChallenge.HJDistributional T H m Du ν ↔
    TimeDependentMFGChallenge.Cylinder.SingularPartNonneg ν ∧
      ∀ᵐ (z :
        TimeDependentMFGChallenge.SpaceTime d) ∂TimeDependentMFGChallenge.Cylinder.cylMeasure T d,
        -TimeDependentMFGChallenge.Cylinder.timeDerivAC ν z + H z (Du z) (m z) ≤ 0
```

**Proof record:** [[GU-Distributional-HJ-Equivalence.proof]]

## Lean dependencies

- [[GU-BV-Function]]
- [[GU-Cylinder]]
- [[GU-Distributional-HJ]]
- [[GU-MFG-Solution]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Problem-Setting]]
- [[GU-Time-Derivative-Parts]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
