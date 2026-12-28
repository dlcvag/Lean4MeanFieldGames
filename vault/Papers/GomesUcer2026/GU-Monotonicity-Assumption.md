---
type: "definition"
title: "Assumption 1: Lasry–Lions monotonicity"
summary: "The map (m,p) to (-H, m D_pH) is monotone, for all nonnegative densities."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisMonotone", "TimeDependentMFGChallenge.Hamiltonian.HypothesisMonotone.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ be as in [[GU-Problem-Setting]], and $Q$ the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]]. The pair satisfies **monotonicity** if, for almost every $(t,x) \in Q$, all $p_1,p_2\in\mathbb{R}^d$ and all $m_1,m_2\ge 0$,
$$
\bigl(-H(t,x,p_1,m_1)+H(t,x,p_2,m_2)\bigr)(m_1-m_2) + \bigl(m_1 D_pH(t,x,p_1,m_1) - m_2 D_pH(t,x,p_2,m_2)\bigr)\cdot(p_1-p_2) \;\ge\; 0 .
$$

## Why it matters

It is the variational structure behind the existence proof, and a hypothesis of all four main theorems ([[GU-Theorem-Weak-Exists]], [[GU-Theorem-Weak-Is-Strong]], [[GU-Theorem-Maximal-U-Exists]]), in its strict form [[GU-Semi-Strict-Monotonicity]] for [[GU-Theorem-Strong-Exists]].

## Fidelity

This is Assumption 1 (`onH.monotone`, inequality `hmon`), `main.tex`, l. 539–549, verbatim, with the dot product written in Lean as `⬝`. The term $m\,D_pH$ is the scalar multiple `m₁ • DpH …`. There is no division and no power, and no integral, so no Lean convention changes its meaning. It includes $m_i = 0$, which the stationary paper excludes.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisMonotone`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisMonotone {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d) :
  Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
