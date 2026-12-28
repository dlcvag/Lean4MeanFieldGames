---
type: "definition"
title: "Assumption 7A: Lagrangian lower bound"
summary: "H(t,x,0,0) is essentially bounded above."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisLagrangianLowerBound", "TimeDependentMFGChallenge.Hamiltonian.HypothesisLagrangianLowerBound.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

The Hamiltonian $H$ satisfies the **Lagrangian lower bound** if there is a real $M$ such that $H(z,0,0)\le M$ for almost every $z$ in the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]].

## Why it matters

It is one of the two alternatives (with [[GU-Positive-Initial-Density]]) that [[GU-Theorem-Weak-Exists]] and [[GU-Theorem-Strong-Exists]] require, to obtain global a priori estimates.

## Fidelity

This is Assumption 7A (`onH.Lagrangianlowerbound`), `main.tex`, l. 845–848: $\operatorname{ess\,sup}_{(t,x)\in Q}H(t,x,0,0)<\infty$. The Lean says there is a bound $M$ holding almost everywhere, which is the same. The paper's remark (l. 854) that this bounds the Lagrangian below is a consequence and not stated.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisLagrangianLowerBound`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisLagrangianLowerBound {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ) : Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
