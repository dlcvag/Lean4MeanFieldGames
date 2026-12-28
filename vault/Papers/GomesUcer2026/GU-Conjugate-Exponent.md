---
type: "definition"
title: "Conjugate exponent"
summary: "The conjugate beta' = beta/(beta-1) of the density exponent."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.betaConj"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

For a real number $\beta$, the **conjugate exponent** is $\beta' = \dfrac{\beta}{\beta-1}$. For $\beta = 1$ the quotient is $0$, by Lean's convention that division by $0$ is $0$.

## Why it matters

It is the integrability exponent of the potential $V$ in [[GU-Power-Growth-Assumption]], and of the negative part of $u_t$ in [[GU-Solution-Regularity]] and of the Hamilton–Jacobi defect in [[GU-HJ-Upper-Integrability]].

## Fidelity

This is $\beta' := \beta/(\beta-1)$ at `main.tex`, l. 618. It is used only with $\beta > 1$ (a field of [[GU-Power-Growth-Assumption]]), where $\beta' \in (1,\infty)$ is the usual conjugate. The theorems restrict to $\beta>1$ through `hpow`, so the value at $\beta \le 1$ never matters in them; in the stand-alone definitions [[GU-Solution-Regularity]] and [[GU-HJ-Upper-Integrability]], which take $\beta$ as an arbitrary real, it is only used with $\beta > 1$.

**Point for the author.** None.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.betaConj`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.betaConj (β : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
