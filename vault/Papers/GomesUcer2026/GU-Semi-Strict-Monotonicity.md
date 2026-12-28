---
type: "definition"
title: "Assumption 1+: semi-strict monotonicity"
summary: "Monotonicity, with strict inequality whenever the two densities differ."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisSemiStrictMonotone", "TimeDependentMFGChallenge.Hamiltonian.HypothesisSemiStrictMonotone.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

The pair $H$, $D_pH$ satisfies **semi-strict monotonicity** if it satisfies [[GU-Monotonicity-Assumption|monotonicity]], and moreover, for almost every $(t,x)$ in the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]], all $p_1,p_2$ and all $m_1,m_2\ge0$ with $m_1\ne m_2$,
$$
\bigl(-H(t,x,p_1,m_1)+H(t,x,p_2,m_2)\bigr)(m_1-m_2) + \bigl(m_1 D_pH(t,x,p_1,m_1) - m_2 D_pH(t,x,p_2,m_2)\bigr)\cdot(p_1-p_2) \;>\; 0 .
$$

## Why it matters

It gives uniqueness of the density in [[GU-Theorem-Maximal-U-Exists]] (II), and is the monotonicity hypothesis of [[GU-Theorem-Strong-Exists]].

## Fidelity

This is Assumption 1$^+$ (`onH.strict-monotone`), `main.tex`, l. 599–601: "in addition to Assumption 1, the inequality in `hmon` is strict whenever $m_1\ne m_2$". The Lean extends the structure of [[GU-Monotonicity-Assumption]] with the strict inequality, with the momenta $p_1,p_2$ arbitrary. The paper's word "strict" is read as the expression being $>0$; with $m_1\neq m_2$ the momenta may coincide.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisSemiStrictMonotone`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisSemiStrictMonotone {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d) :
  Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Monotonicity-Assumption]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
