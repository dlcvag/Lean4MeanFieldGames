---
type: "definition"
title: "Initial traces agree on the support of the initial density"
summary: "The initial traces of two functions coincide almost everywhere on the set where m_0 is positive."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.InitialTracesAgree"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

For $T$, $m_0$ and [[GU-Cylinder|space-time fields]] $u,w$: the initial traces of $u$ and $w$ **agree on $\{m_0>0\}$** if for all fields $u_0,w_0$ such that $u_0$ is an initial trace of $u$ and $w_0$ is an initial trace of $w$ ([[GU-BV-Function]]),
$$
u_0(x)=w_0(x)\quad\text{for almost every }x\in[0,1)^d\text{ with }m_0(x)>0 ,
$$
almost everywhere for the [[GU-Unit-Cube|cube measure]]. When $T>0$ and both $u$ and $w$ have initial traces, which are then unique up to null sets, this says that the two traces agree a.e. on $\{m_0>0\}$; for $T=0$ it has no such meaning (Fidelity).

## Why it matters

It expresses $u(0,\cdot)=u^*(0,\cdot)$ a.e. on $\{m_0>0\}$ in [[GU-Theorem-Maximal-U-Exists]] and [[GU-Theorem-Strong-Exists]].

## Fidelity

This is "$u(0,\cdot)=w(0,\cdot)$ a.e. in the set $\{m_0>0\}$" of `main.tex`, l. 412 and 438. The Lean quantifies over all traces of $u$ and of $w$, which are unique up to null sets when $T>0$; if $u$ or $w$ has no trace, the statement holds vacuously. The definition takes any real $T$, while the paper fixes $T>0$: at $T=0$ every constant is an initial trace of $u=0$ ([[GU-BV-Function]]), so even $u=w=0$ fails the condition when $\{m_0>0\}$ has positive measure. In its uses, $T>0$ by [[GU-Problem-Setting]] and the functions are in classes whose elements are bounded-variation, so traces exist.

**Point for the author.** Is "a.e. in $\{m_0>0\}$" (l. 412, 438) with respect to Lebesgue measure on $\mathbb{T}^d$?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.InitialTracesAgree`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.InitialTracesAgree {d : ℕ} (T : ℝ)
  (m₀ : TimeDependentMFGChallenge.Field d) (u w : TimeDependentMFGChallenge.STField d) : Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
