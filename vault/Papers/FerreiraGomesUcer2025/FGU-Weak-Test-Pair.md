---
type: "definition"
title: "Test pairs for weak solutions"
summary: "A bounded density bounded below by a positive constant, with a Lipschitz-class potential and its weak gradient."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Solutions.Weak.IsWeakSolutionTestPair", "StationaryMFGChallenge.Solutions.Weak.IsWeakSolutionTestPair.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

A **test pair** is $(\mu, \upsilon)$ with $\mu, \upsilon : \mathbb{R}^d \to \mathbb{R}$ [[FGU-Unit-Cube|fields]], together with a [[FGU-Partial-Derivative|gradient field]] $D\upsilon$, such that:
- there is $c > 0$ with $\mu(x) \ge c$ for every $x \in \mathbb{R}^d$;
- $\mu \in L^\infty(Q)$, where $Q$ is the [[FGU-Unit-Cube|unit cube]];
- $D\upsilon$ is a [[FGU-Sobolev-Gradient|Sobolev gradient]] of $\upsilon$ with exponent $\infty$: $\upsilon \in L^\infty(Q)$, and each component of $D\upsilon$ is in $L^\infty(Q)$ and is the [[FGU-Weak-Partial-Derivative|weak partial derivative]] of $\upsilon$ in its direction.

## Why it matters

These test the inequality that defines a weak solution.

## Fidelity

The paper's class in `def:weak` is $L^\infty(\mathbb{T}^d) \times W^{1,\infty}(\mathbb{T}^d)$ with $\operatorname{ess\,inf} \mu > 0$.

**Different from the paper and from the previous version: the lower bound holds everywhere.** Here $\mu(x) \ge c$ at every point of $\mathbb{R}^d$, including points outside the cube. The paper's bound is essential, and the previous version here had it almost everywhere on $Q$, a change made on 4 November (`docs/SPEC_CHANGES.md`) to answer an audit. With the everywhere bound, admissibility isn't invariant under changes on null sets: changing $\mu = 1$ to $0$ at one point makes it inadmissible. So this class is strictly smaller than the paper's as a set of functions.

**What compensates.** Every density with positive essential infimum on $Q$ agrees almost everywhere on $Q$ with one that is bounded below everywhere: change it on a null set of $Q$ and outside $Q$. The other two conditions, and the integral in [[FGU-Weak-Solution]], depend only on almost-everywhere classes on $Q$. So the classes of test pairs up to almost-everywhere equality are the same, and the weak-solution inequality tests the same things. This is a mathematical argument, not proved in Lean here. The everywhere bound has one use: $\mu(x) > 0$ at every $x$, so $H$ and $D_pH$ are only ever evaluated at positive mass in the weak inequality.

The test potential's regularity is now stated through [[FGU-Sobolev-Gradient]] at $p = \infty$, which lists the same clauses as the previous version. $L^\infty(Q) \subseteq L^1(Q)$ because the cube has finite measure, so the weak derivative means what it should. For example, $\mu = 1$, $\upsilon = 0$, $D\upsilon = 0$ is admissible.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Solutions.Weak.IsWeakSolutionTestPair`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Solutions.Weak.IsWeakSolutionTestPair {d : ℕ}
  (Dυ : StationaryMFGChallenge.Gradient d) (μ υ : StationaryMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[FGU-Partial-Derivative]]
- [[FGU-Sobolev-Gradient]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
