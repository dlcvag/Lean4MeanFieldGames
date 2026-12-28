---
type: "theorem"
title: "The Scorza–Dragoni theorem"
summary: "A Carathéodory function is jointly continuous on a compact subset of a finite-measure Borel domain after discarding arbitrarily small measure."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.scorza_dragoni"]
challenge: "Challenges.AnalysisBase.Lp.CaratheodoryFunctions"
sources: ["Ekeland", "evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n,m\in\mathbb N$, let $\Omega\subseteq\mathbb R^n$ be a Borel set of finite
Lebesgue measure, and let $f:\mathbb R^n\times\mathbb R^m\to\mathbb R$.
Suppose that $x\mapsto f(x,y)$ is Borel measurable on $\mathbb R^n$ for every
$y\in\mathbb R^m$ and that $y\mapsto f(x,y)$ is continuous on $\mathbb R^m$
for every $x\in\mathbb R^n$. Then, for every real $\varepsilon>0$, there is a
compact set $K\subseteq\Omega$ such that
$$
\lvert\Omega\setminus K\rvert<\varepsilon
$$
and the restriction of $f$ to $K\times\mathbb R^m$ is jointly continuous for
the subspace topology. Here $|A|$ denotes the Lebesgue measure of $A$.

## Why it matters

This gives a single large compact set on which continuity holds jointly in the
base point and all parameter values. It supports approximation arguments for
nonlinear integrands whose dependence on the base point is only measurable.

## Proof idea

Regard $x\mapsto f(x,\cdot)$ as a measurable map into the space of continuous
functions on $\mathbb R^m$, with the compact-open topology. Evaluation at each
parameter detects measurability of this map. A private Lusin theorem for
second-countable target spaces gives a compact $K\subseteq\Omega$ with small
discarded measure on which the map is continuous. Continuity of evaluation then
gives joint continuity on $K\times\mathbb R^m$.

## Fidelity

Source: Ekeland–Temam, *Convex Analysis and Variational Problems*, Chapter VIII,
§1.3, the unnumbered Scorza–Dragoni theorem, printed p. 235 (PDF p. 250), using
Definition 1.2 on printed p. 234 and the standing setting on printed p. 231.
The source gives an equivalence: an extended-real-valued function on
$\Omega\times B$, with $\Omega$ open and $B$ a Borel subset of Euclidean space,
is Carathéodory if and only if, for every compact $K_0\subseteq\Omega$ and every
$\varepsilon>0$, there is a compact $K_\varepsilon\subseteq K_0$ with
$|K_0\setminus K_\varepsilon|\le\varepsilon$ on which the function is jointly
continuous in both variables.

Lean proves the continuity conclusion only, for real values and parameter space
$\mathbb R^m$. It allows any finite-measure Borel $\Omega$, without openness or
boundedness, and controls the loss from all of $\Omega$ by a strict inequality.
The function and both section hypotheses hold on all of $\mathbb R^n$, including
outside $\Omega$. Lean assumes Borel measurability of the first-variable
sections and continuity of every second-variable section; the source assumes
Lebesgue measurability and continuity only at almost every base point. In
particular, the formal `MeasurableSet Ω` uses the canonical Borel
$\sigma$-algebra, so the statement does not cover every Lebesgue-measurable set.
The finite-measure hypothesis and positive real $\varepsilon$ make
`volume Ω ≠ ⊤` and the bound by `ENNReal.ofReal ε` the usual measure inequalities.

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
§1.2, Theorem 1.14 (Lusin's theorem), printed pp. 21–22 (PDF pp. 37–38), is a
related source for the Lusin argument, not a statement of Scorza–Dragoni. The
printed theorem allows a Borel regular measure on Euclidean space and
measurability with respect to that measure, with a Euclidean target. The private
Lusin result used here specializes to Lebesgue measure and Borel-measurable
sets and maps, but generalizes the target to a second-countable topological
space whose open sets are measurable. The signature uses no project-defined
constants.

## References

- [@Ekeland, Scorza-Dragoni theorem, p. 235] variant: the book states the equivalence between the Carathéodory property and joint continuity on K_epsilon x B outside a small loss from each compact K in an open Euclidean base; values are extended real, B is Borel, sections are Lebesgue measurable and parameter sections are continuous a.e. Ours is the consequence obtained by first choosing a compact subset of a finite-measure Borel Omega by inner regularity, then applying the forward direction on that compact set. It uses real f on all R^n x R^m, Borel sections and continuity at every base point, and gives a compact K subset Omega with strict measure loss less than epsilon. Anchor: "Scorza-Dragoni theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryFunctions`

**Lean:** `AnalysisBase.Lp.scorza_dragoni`, in `AnalysisBase.Lp.CaratheodoryFunctions`

```lean
AnalysisBase.Lp.scorza_dragoni {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
  (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  (hmeas : ∀ (y : EuclideanSpace ℝ (Fin m)), Measurable fun x => f (x, y))
  (hcont : ∀ (x : EuclideanSpace ℝ (Fin n)), Continuous fun y => f (x, y)) {ε : ℝ} (hε : 0 < ε) :
  ∃ K ⊆ Ω,
    IsCompact K ∧ MeasureTheory.volume (Ω \ K) < ENNReal.ofReal ε ∧ ContinuousOn f (K ×ˢ Set.univ)
```

**Proof record:** [[Scorza-Dragoni.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
