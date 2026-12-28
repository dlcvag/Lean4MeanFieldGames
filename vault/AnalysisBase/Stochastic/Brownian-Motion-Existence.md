---
type: "theorem"
title: "Existence of Brownian motion"
summary: "Some probability space carries a real Brownian motion with every path continuous; for every n and x, one carries an n-dimensional Brownian motion started at x; and one carries a filtration for which a jointly measurable, continuous real pre-Brownian motion is a pre-Brownian motion."
tags: ["analysis", "stochastic", "brownian-motion", "kolmogorov", "oksendal"]
aliases: ["Brownian motion exists", "Existence of the Wiener process", "Oksendal Section 2.2 existence"]
lean: ["AnalysisBase.Stochastic.exists_isBrownianReal", "AnalysisBase.Stochastic.exists_isBrownianMotion", "AnalysisBase.Stochastic.exists_isFilteredPreBrownianReal"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianExistence"
task: "OKSENDAL-BROWNIAN-MOTION-EXISTENCE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

1. There are a probability space $(\Omega,\mathcal F,P)$ and a real process $B=(B_t)_{t\ge0}$ on it such that each $B_t$ is measurable, every path $t\mapsto B_t(\omega)$ is continuous, and $B$ is a real Brownian motion started at $0$, in the sense of Mathlib's definition: for all times $t_1,\dots,t_k\ge0$ the vector $(B_{t_1},\dots,B_{t_k})$ is centred Gaussian with covariance matrix $(\min(t_i,t_j))_{i,j}$, and almost every path is continuous.
2. For every $n\in\mathbb N$ and every $x\in\mathbb R^n$ there are a probability space and an $n$-dimensional Brownian motion $B$ started at $x$ on it ([[Brownian-Motion]]), with each $B_t$ measurable and every path $t\mapsto B_t(\omega)$ continuous.
3. There are a probability space $(\Omega,\mathcal F,P)$, a filtration $(\mathcal F_t)_{t\ge0}$ and a real pre-Brownian motion $B$ for $(\mathcal F_t)$ ([[Filtered-Brownian-Motion]]) such that $(t,\omega)\mapsto B_t(\omega)$ is measurable on $[0,\infty)\times\Omega$ and every path is continuous.

## Why it matters

Every theorem of the chapter on the Itô integral, the Itô formula and Itô processes assumes a Brownian motion, so until one is shown to exist they could all be vacuous. Part 3 says that the hypotheses those theorems put on $B$ (a pre-Brownian motion for a filtration, jointly measurable, with continuous paths, as in [[Ito-Integral-Continuous-Version]] and [[Ito-Process-Brownian-Square]]) can all be met at once. The owner's ruling of 17 December 2026 (ST5) asks for this proof before the chapter goes into the book of results.

## Proof idea

Øksendal's route, Kolmogorov's extension theorem and then his continuity theorem, used only on countable sets of times, where both are available.

1. *Laws at countably many times.* For a countable set $S$ of times, Mathlib's finite-dimensional laws of Brownian motion, restricted to the finite subsets of $S$, form a projective family, and TauCeti's Kolmogorov extension theorem on a countable index type gives a probability measure on $\mathbb R^S$ under which the coordinate process has those laws (`exists_isProjectiveLimit_brownianFamilyOn`, `isPreBrownianOn_coordProcessOn`). Projective limits are unique (Mathlib's `IsProjectiveLimit.unique`), so the law at the times of $D\subseteq S$ of any process with these laws on $S$ is the measure built for $D$ (`IsPreBrownianOn.isProjectiveLimit_map`).
2. *Continuity at the dyadic times $D=\{k2^{-n}\}$.* The increment between consecutive dyadic points of level $n$ is centred Gaussian with variance $2^{-n}$, so its fourth moment is $c\,4^{-n}$ with $c=E[G^4]$ for a standard Gaussian $G$ (the proof needs only $c<\infty$; in fact $c=3$), and by Markov's inequality the probability that one of the $N2^n$ increments of level $n$ in $[0,N]$ exceeds $(9/10)^n$ is at most $cN(5000/6561)^n$, which is summable in $n$ (`ae_abs_dyadic_increment_le`). By the Borel–Cantelli lemma, almost surely, on each $[0,N]$ the increments of level $n$ are at most $(9/10)^n$ for all large $n$. This is Kolmogorov's continuity argument with the exponents $\alpha=4$, $\beta=1$ of (2.2.13)–(2.2.14).
3. *Extension from the dyadic times.* A function on $D$ with such increments extends to a continuous function on $[0,\infty)$, the limit along the dyadic floors $\lfloor 2^nt\rfloor/2^n$ (a chaining argument; `continuous_dyadicExtension`).
4. *The Brownian motion.* On $\Omega=\mathbb R^D$ with the measure of step 1, let $B_t(\omega)$ be that extension on the event of step 2 and $0$ off it (`dyadicContinuation`). Every path is continuous, and each $B_t$, a pointwise limit of coordinates, is measurable. For the law of $(B_t)_{t\in I}$, $I$ finite, build the measure of step 1 on $S=D\cup I$ instead. There the same construction applied to the coordinates at $D$ has the same law as $B$, by uniqueness, and equals the coordinate at $t\in I$ almost surely: the coordinates at the dyadic floors $d\le t$ of $t$ converge to it in probability, by Chebyshev's inequality, since $E(X_t-X_{d})^2=t-d\le 2^{-n}$ (`IsPreBrownianOn.dyadicContinuation_ae_eq`). So $(B_t)_{t\in I}$ has the law of Brownian motion. No lemma on limits of Gaussian variables is needed.
5. *Corollaries.* Part 2 takes $n$ independent copies under the product measure and adds $x$. Part 3 takes the filtration generated by $B$ ([[Brownian-Motion-Natural-Filtration]]); joint measurability follows from the continuity of the paths and the measurability of each $B_t$.

## Fidelity

Øksendal (6th edition), Section 2.2, printed pp. 12–15: Kolmogorov's extension theorem (Theorem 2.1.5) gives "a probability space $(\Omega,\mathcal F,P^x)$ and a stochastic process $\{B_t\}_{t\ge0}$ on $\Omega$" with the laws (2.2.2), called a Brownian motion starting at $x$ (Definition 2.2.1); Kolmogorov's continuity theorem (Theorem 2.2.3) with $E^x[|B_t-B_s|^4]=n(n+2)|t-s|^2$ (2.2.14) gives a continuous version, which the book uses from there on. The book states the existence inside this discussion, not as a numbered theorem. Differences, all deliberate:

- The construction doesn't use the two Kolmogorov theorems in their general form, which were proved after it ([[Kolmogorov-Extension-Theorem]], [[Kolmogorov-Continuity-Theorem]]): the extension theorem is used for countable sets of times only, from TauCeti through `Interface/`, and the continuity argument is carried out for Brownian motion on the dyadic times, which is all the construction needs.
- The work list prescribed the Lévy–Ciesielski construction (a Haar–Schauder series over independent Gaussians), following `docs/STOCHASTIC_PLAN.md`. This route was chosen instead because Mathlib's finite-dimensional laws then serve unchanged, with no covariance identity for the Schauder functions and no gluing of copies on $[0,1]$; it is also the book's own route. The change awaits the owner's confirmation (`handoffs/OKSENDAL.md`).
- Part 1 is the case $n=1$, $x=0$, with Mathlib's `IsBrownianReal`; part 2 uses the coordinate form of [[Brownian-Motion]], whose equivalence with the laws (2.2.2) is [[Brownian-Motion-Finite-Dimensional-Laws]].
- Every path is continuous, which is more than the book's almost every path, and each $B_t$ is measurable, the book's tacit convention for random variables.
- The space $\Omega$ is a type of Lean's lowest universe, `Type`.
- Part 3 uses the filtration generated by $B$ without null sets; [[Brownian-Motion-Augmented-Filtration]] covers the completed filtration of Definition 3.1.2.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianExistence`

**Lean:** `AnalysisBase.Stochastic.exists_isBrownianReal`, in `AnalysisBase.Stochastic.BrownianExistence`

```lean
AnalysisBase.Stochastic.exists_isBrownianReal :
  ∃ Ω x P B,
    MeasureTheory.IsProbabilityMeasure P ∧
      (∀ (t : NNReal), MeasureTheory.StronglyMeasurable (B t)) ∧
        (∀ (ω : Ω), Continuous fun t => B t ω) ∧ ProbabilityTheory.IsBrownianReal B P
```

**Proof record:** [[Brownian-Motion-Existence.proof]]

## Lean dependencies

- [[Brownian-Motion]]
- [[Filtered-Brownian-Motion]]
<!-- generated:end -->
