---
type: "definition"
title: "Test function on the cylinder"
summary: "A C^1 function of time and space, periodic in space, with its time derivative and spatial gradient."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Cylinder.TestFunction", "TimeDependentMFGChallenge.Cylinder.TestFunction.mk", "TimeDependentMFGChallenge.Cylinder.TestFunction.toFun", "TimeDependentMFGChallenge.Cylinder.TestFunction.timeDeriv", "TimeDependentMFGChallenge.Cylinder.TestFunction.spaceGradient"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

A **test function** is a function $\varphi : \mathbb{R}\times\mathbb{R}^d \to \mathbb{R}$ of class $C^1$ on all of $\mathbb{R}\times\mathbb{R}^d$ that is [[GU-Cylinder|periodic in space]]. It is data (a structure), whose value at $z$ is $\varphi(z)$. It need not vanish at $t=0$ or $t=T$.

Its **time derivative** is $\varphi_t(z) = D\varphi(z)(1,0)$, and its **spatial gradient** is $(D\varphi)_i(z) = D\varphi(z)(0,e_i)$, for $i=1,\dots,d$, with $D\varphi$ the Fréchet derivative and $e_i$ the standard basis of the [[GU-Unit-Cube|coordinate space]] $\mathbb{R}^d$.

## Why it matters

Test functions define the weak spatial gradient and Green's identity in [[GU-BV-Function]], the transport equation in [[GU-MFG-Solution]], and the value-function test functions in [[GU-VI-Test-Pair]].

## Fidelity

The paper's class is $C^1(\bar Q)$ (`main.tex`, l. 271, 338). The Lean class is the restrictions to $[0,T]\times\mathbb{R}^d$ of $C^1$ functions on all of $\mathbb{R}\times\mathbb{R}^d$ that are periodic in space. This differs from $C^1(\bar Q)$ in that $C^1$ up to the boundary is replaced by being the restriction of a $C^1$ function across it. This is the usual meaning, but it is a choice. The same class serves for the weak gradient and Green's identity, where the stationary challenge used smooth tests; the two are equivalent by density, but the paper says $C^1$.

Because the tests are $C^1$ and periodic, they are bounded with bounded derivatives on the closed cylinder, so integrals of an integrable function against them converge. The classical derivatives are exact, not almost everywhere, and the convention that a derivative is $0$ where a function is not differentiable never enters, since $\varphi$ is $C^1$.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Cylinder.TestFunction`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Cylinder.TestFunction (d : ℕ) : Type
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
