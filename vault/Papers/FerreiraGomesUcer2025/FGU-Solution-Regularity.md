---
type: "definition"
title: "Regularity of a solution"
summary: "A nonnegative density in its Lebesgue space, and a potential with a Sobolev gradient."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.SolutionRegularity", "StationaryMFGChallenge.SolutionRegularity.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $\alpha > 1$ and $\beta > 0$, the range of the growth constants in the paper, with [[FGU-Exponents|exponents]] $\bar\beta$ and $\bar\gamma$, both greater than $1$. Let $m, u : \mathbb{R}^d \to \mathbb{R}$ be [[FGU-Unit-Cube|fields]], let $Du$ be a [[FGU-Partial-Derivative|gradient field]], and write $Q$ for the [[FGU-Unit-Cube|unit cube]]. The triple $(m, u, Du)$ has the **solution regularity with constants $\alpha, \beta$** if:
- $m \in L^{\bar\beta}(Q)$;
- $m(x) \ge 0$ for almost every $x$ in $Q$;
- $Du$ is a [[FGU-Sobolev-Gradient|Sobolev gradient]] of $u$ with exponent $\bar\gamma$: $u \in L^{\bar\gamma}(Q)$, and each component of $Du$ is in $L^{\bar\gamma}(Q)$ and is the [[FGU-Weak-Partial-Derivative|weak partial derivative]] of $u$ in its direction.

For such $\alpha$ and $\beta$ this says that $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ with $m \ge 0$ and weak gradient $Du$.

The Lean predicate takes any real $\alpha$ and $\beta$, but outside this range it is not a Sobolev condition. The exponents can then be at most $1$, or $0$ by division by $0$, and the gradient clause is no longer a Sobolev condition (see [[FGU-Sobolev-Gradient]]). For example, $\alpha = 1/4$ and $\beta = 1$ give $\bar\gamma = 1/2$. No statement uses it there: the theorems supply $\alpha > 1$ and $\beta > 0$ from their growth assumption.

## Why it matters

It's the second half of the conclusion of all three theorems: $(m,u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ with $m \ge 0$. It also carries the regularity that the solution predicates no longer contain, and without which their integrals mean nothing.

## Fidelity

This collects the function spaces in the paper's three theorems, $m \in L^{\bar\beta}$, $u \in W^{1,\bar\gamma}$ and $m \ge 0$, and the candidate conditions of `def:strong` and `def:weak`. The paper states these inside its theorems and definitions, and has no separate definition, so the comparison needs checking by a person.

- **New here.** The previous version had no such predicate. Its theorems listed these five clauses in their conclusions, and its solution predicates also contained $m, u \in L^1(Q)$, $m \ge 0$ and the weak-gradient link. The solution predicates now contain none of these: see [[FGU-Strong-Solution]] and [[FGU-Weak-Solution]].
- **It is what makes the solution predicates meaningful.** When $\alpha > 1$ and $\beta > 0$, both exponents exceed $1$, and $Q$ has finite measure, so $m, u$ and the components of $Du$ are in $L^1(Q)$. That gives the integrability of $u$ that [[FGU-Weak-Partial-Derivative]] no longer requires, and the integrability of $m$ that [[FGU-Strong-Transport-Condition]] no longer requires. It doesn't by itself give the integrability of the integrand in [[FGU-Weak-Solution]], which also needs the hypotheses on $H$ and $V$.
- **Exponents.** They enter as `ENNReal.ofReal (betaBar β)` and `ENNReal.ofReal (gammaBar α β)`. For other $\alpha$ and $\beta$ these can be at most $1$, or $0$, and then the predicate is weaker than a Sobolev condition. The theorems supply $\alpha > 1$ and $\beta > 0$ from their growth assumption.
- **Representatives.** All conditions depend only on almost-everywhere classes on $Q$. The functions aren't asserted to be periodic: restrict them to the cube and periodize to get torus functions.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.SolutionRegularity`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.SolutionRegularity {d : ℕ} (α β : ℝ) (m u : StationaryMFGChallenge.Field d)
  (Du : StationaryMFGChallenge.Gradient d) : Prop
```

## Lean dependencies

- [[FGU-Exponents]]
- [[FGU-Partial-Derivative]]
- [[FGU-Sobolev-Gradient]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
