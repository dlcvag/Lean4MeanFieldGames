---
type: "definition"
title: "Assumption 7B: strictly positive initial density"
summary: "The initial density is positive at every point."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisPositiveInitialDensity", "TimeDependentMFGChallenge.Hamiltonian.HypothesisPositiveInitialDensity.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

A [[GU-Unit-Cube|field]] $m_0:\mathbb{R}^d\to\mathbb{R}$ is **strictly positive** if $m_0(x)>0$ for every $x\in\mathbb{R}^d$.

## Why it matters

It is the alternative to [[GU-Lagrangian-Lower-Bound]] in [[GU-Theorem-Weak-Exists]] and [[GU-Theorem-Strong-Exists]].

## Fidelity

This is Assumption 7B (`onm0.lowerbound`), `main.tex`, l. 860–864: $m_0(x)>0$ for every $x\in\mathbb{T}^d$. The Lean asks it at every $x\in\mathbb{R}^d$, which for a periodic $m_0$ (required in [[GU-Problem-Setting]]) is the same condition on the torus; the statement is used only together with periodicity.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisPositiveInitialDensity`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisPositiveInitialDensity {d : ℕ}
  (m₀ : TimeDependentMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[GU-Unit-Cube]]
<!-- generated:end -->
