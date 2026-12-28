---
type: "definition"
title: "Test functions on the cylinder"
summary: "C^1 tests on space-time, tests C^1 in time vanishing near t = 0, and Lipschitz tests vanishing at t = T."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.TestC1", "GomesRicciardiChallenge.TestC1.mk", "GomesRicciardiChallenge.TestC1.toFun", "GomesRicciardiChallenge.TestC1.timeDeriv", "GomesRicciardiChallenge.TestC1.spaceDeriv", "GomesRicciardiChallenge.TestTimeC1", "GomesRicciardiChallenge.TestTimeC1.mk", "GomesRicciardiChallenge.TestTimeC1.toFun", "GomesRicciardiChallenge.TestTimeC1.dt", "GomesRicciardiChallenge.TestLip", "GomesRicciardiChallenge.TestLip.mk", "GomesRicciardiChallenge.TestLip.toFun", "GomesRicciardiChallenge.TestLip.timeDeriv", "GomesRicciardiChallenge.TestLip.spaceGrad"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

Three classes of test functions on [[GR-Box-And-Cylinder|space-time]] are used.
- A **$C^1$ test** is a function $\varphi$ of class $C^1$ on all of $\mathbb{R}\times\mathbb{R}^N$. Its time derivative is $\varphi_t(z)=D\varphi(z)(1,0)$ and its partial derivatives in space are $\partial_{x_i}\varphi(z)=D\varphi(z)(0,e_i)$. It need not vanish anywhere.
- A **test $C^1$ in time** is a continuous function $\varphi$ with a continuous function $\varphi_t$ such that $\varphi_t(t,x)$ is the derivative of $s\mapsto\varphi(s,x)$ at $t$, for every $t$ and $x$, and such that, for some $\delta>0$, $\varphi(t,x)=0$ for all $t\le\delta$ and all $x$.
- Given $a,b$ and $T$, a **Lipschitz test** is a function $\xi$ that is Lipschitz on the closed cylinder $[0,T]\times\overline{\Omega}$ and vanishes at $t=T$ on $\overline{\Omega}$. Its time derivative and spatial gradient are those of its Fréchet derivative $D\xi$, which is taken to be $0$ where $\xi$ is not differentiable.

## Why it matters

The $C^1$ tests define the [[GR-Anisotropic-BV|BV class]] by its Green identities. The tests $C^1$ in time are those of the Hamilton–Jacobi inequality, and the Lipschitz tests those of the transport equation, in a [[GR-Weak-Solution|weak solution]].

## Fidelity

- **$C^1$ tests.** The paper's $C^1(\overline{Q}_T)$ is read as the restrictions of $C^1$ functions on $\mathbb{R}\times\mathbb{R}^N$, the usual meaning.
- **Tests $C^1$ in time.** The paper's class is $C^{1,0}_c((0,T]\times\overline{\Omega})$ (l. 789–791). Because $\overline{\Omega}$ is compact, compact support in $(0,T]\times\overline{\Omega}$ is vanishing for $t\le\delta$; values for $t>T$ never enter an integral. Nonnegativity is imposed where the class is used.
- **Lipschitz tests.** The paper's class is $W^{1,\infty}(Q_T)$ with $\xi(T,\cdot)=0$ (l. 489–492). A Lipschitz function on the closed cylinder is differentiable almost everywhere by Rademacher's theorem, so the convention that $D\xi=0$ where $\xi$ is not differentiable changes no integral over the cylinder. The owner decided on 24 November 2026 to keep the $W^{1,\infty}$ class as printed (`docs/GR_GU_QUESTIONS.md`, question 6); the proofs show that $C^1$ tests would give the same transport equation.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.TestC1`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.TestC1 (N : ℕ) : Type
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->
