---
type: "definition"
title: "Regular MFG pair"
summary: "An MFG-solution that satisfies all five integrability bounds, for some derivative data of u."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.IsRegularMFGPair"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T,H,D_pH,m_0,u_T$ be as in [[GU-Problem-Setting]] (so $m_0$ and $u_T$ are [[GU-Unit-Cube|fields]]) and $\alpha,\beta\in\mathbb{R}$. A pair of [[GU-Cylinder|space-time fields]] $(m,u)$ is a **regular MFG pair** if there exist $Du$, $\nu$, $u_0$, $u^{\rm tr}_T$ such that
- $(m,u,Du,\nu,u_0,u^{\rm tr}_T)$ is an [[GU-MFG-Solution|MFG-solution]];
- $(m,Du,\nu)$ satisfy the [[GU-Solution-Regularity|integrability bounds]] with exponents $\alpha,\beta$;
- $(Du,\nu)$ satisfy the [[GU-HJ-Upper-Integrability|Hamilton–Jacobi upper bound]] with exponent $\beta$.

The paper uses regular pairs only for data as in [[GU-Problem-Setting]], where $T>0$, $u_T$ is $C^1$ and $D_pH$ is the derivative of $H$ in $p$, and with $\alpha,\beta>1$. The Lean predicate takes any data and any real exponents, and outside that setting it is not the paper's notion: $D_pH$ need not be related to $H$, so the transport equation may not be the paper's, and the exponent conventions of [[GU-Solution-Regularity]] apply. No statement uses it there: every statement that uses it assumes [[GU-Problem-Setting]] and takes $\alpha$ and $\beta$ from [[GU-Power-Growth-Assumption|basic power growth]].

## Why it matters

It is the class of pairs over which maximality is stated in [[GU-Theorem-Strong-Exists]].

## Fidelity

This is the phrase "a solution to Problem 1 in the sense of Definition 1.1 which satisfies (1.1)–(1.5)" of Corollary 1.9, `main.tex`, l. 431–433 and 434. The Lean quantifies the derivative data existentially, since for a given $u$ they are unique up to null sets ([[GU-BV-Function]]). Representatives: $m$, $u$ are functions.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.IsRegularMFGPair`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.IsRegularMFGPair {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d) (α β : ℝ)
  (m u : TimeDependentMFGChallenge.STField d) : Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
