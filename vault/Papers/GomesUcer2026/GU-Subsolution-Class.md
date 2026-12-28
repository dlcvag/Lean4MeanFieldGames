---
type: "definition"
title: "The class of admissible subsolutions for a density"
summary: "Functions u satisfying the bounds, the Hamilton–Jacobi inequality and the terminal inequality."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.SubsolutionClassS"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

For $T,H,u_T$, exponents $\alpha,\beta$ and a [[GU-Cylinder|space-time field]] $m$, the class $\mathcal{S}(m)$ is the set of space-time fields $u$ for which there exist $Du,\nu,u_0,u^{\rm tr}_T$ with
- $(u,Du,\nu,u_0,u^{\rm tr}_T)$ a [[GU-BV-Function|bounded-variation datum]];
- $(m,Du,\nu)$ satisfying the [[GU-Solution-Regularity|integrability bounds]] and $(Du,\nu)$ the [[GU-HJ-Upper-Integrability|Hamilton–Jacobi upper bound]];
- $u_t^{\rm s}\ge0$ and $-u_t^{\rm ac}+H(z,Du,m)\le0$ for almost every $z\in Q$ ([[GU-Time-Derivative-Parts]]);
- $u^{\rm tr}_T\le u_T$ almost everywhere on the [[GU-Unit-Cube|cube]].

The paper defines $\mathcal{S}(m)$ only for a nonnegative density $m\in L^\beta(Q)$, with $\alpha,\beta>1$ and data as in [[GU-Problem-Setting]]. The Lean set is defined for every field $m$ and all real exponents, and outside that setting it is not the paper's class. For a density that is negative on a set of positive measure it depends on the values of $H$ at negative densities, which the paper never specifies, and the exponent conventions of [[GU-Solution-Regularity]] apply. No statement uses it there: every statement that uses it assumes [[GU-Problem-Setting]], takes $\alpha$ and $\beta$ from [[GU-Power-Growth-Assumption|basic power growth]], and supplies $m$ as a [[GU-Density|density]], so $m\ge0$.

## Why it matters

It is the class that the maximal value function dominates in [[GU-Theorem-Maximal-U-Exists]].

## Fidelity

This is $\mathcal{S}(m)$ of Definition 1.7, `main.tex`, l. 391–397: the bounds, the inequality part of (`def:hjb-strong`) and the terminal inequality. The Lean takes the inequality part as the pair $u_t^{\rm s}\ge0$ and $-u_t^{\rm ac}+H\le0$ a.e., as for [[GU-MFG-Solution]]. No transport equation, no initial condition and no energy inequality are required. The terminal inequality is for the trace. The set consists of functions, not classes; the data are existentially quantified.

**Point for the author.** None specific to this note beyond the one on the distributional inequality in [[GU-MFG-Solution]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.SubsolutionClassS`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.SubsolutionClassS {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (uT : TimeDependentMFGChallenge.Field d) (α β : ℝ) (m : TimeDependentMFGChallenge.STField d) :
  Set (TimeDependentMFGChallenge.STField d)
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
