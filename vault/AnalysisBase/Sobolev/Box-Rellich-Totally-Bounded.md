---
type: "theorem"
title: "Rellich total boundedness for $C^1$ functions on a box"
summary: "The classes of globally C1 functions with unit-bounded function and coordinate derivative Lp norms on a box form a totally bounded set in Lp."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_rellich_totallyBounded"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxRellich"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\in\mathbb N$, let $a,b\in\mathbb R^n$, and let $1\le p\le\infty$. Put
$$
Q=\prod_{i=1}^n[a_i,b_i],
$$
and equip $Q$ with restricted Lebesgue measure. No ordering of $a$ and $b$ is assumed;
$n=0$ is included, with the empty-product and empty-sum conventions. For a function
$u:\mathbb R^n\to\mathbb R$ whose restriction belongs to $L^p(Q)$, write $[u]$ for its
almost-everywhere equivalence class on $Q$.

The set
$$
\left\{[u]\in L^p(Q):\ u\in C^1(\mathbb R^n;\mathbb R),\quad
\Vert u\Vert_{L^p(Q)}+
\sum_{i=1}^n\Vert\partial_i u\Vert_{L^p(Q)}\le 1\right\}
$$
is totally bounded in the $L^p(Q)$ norm: for every $\varepsilon>0$, it is covered by
finitely many open $L^p(Q)$ balls of radius $\varepsilon$.

## Why it matters

This gives compactness in $L^p$ from control of first derivatives on a box at every
exponent from $1$ through $\infty$. Its sequential consequence is
[[Box-Rellich-Subsequence]], which supplies strong convergence for bounded families of
classical approximations in existence arguments.

## Proof idea

If a side has nonpositive length, the restricted measure is zero and $L^p(Q)$ is a
singleton. Otherwise, for finite $p$, extend each function by even reflection across the
faces into a larger box and multiply by a fixed smooth cutoff equal to one on $Q$.
Reflection and the product rule bound the extensions and their coordinate derivatives
in $L^p$. Apply the fundamental theorem of calculus piecewise along coordinate lines
split at the reflection interfaces. [[Minkowski-Integral-Inequality]] then gives uniform
translation continuity. The common compact support controls the tails, so
[[Kolmogorov-Riesz]] gives total boundedness of the extended classes. Restriction to
$Q$ is nonexpansive.

At $p=\infty$, continuity gives the essential-supremum bounds for $u$ and its partial
derivatives at every point of $Q$. The sum of the partial derivative bounds controls
the operator norm of $Du$ for the sup norm on $\mathbb R^n$. The mean value theorem on
the convex box makes the restrictions $1$-Lipschitz. By Arzelà–Ascoli, the family of
functions on $Q$ bounded by one and with Lipschitz constant at most one is compact in
the uniform norm. Precomposing with the coordinatewise projection onto $Q$ gives
bounded continuous functions on $\mathbb R^n$ with the same values on $Q$. Their map
to $L^\infty(Q)$ is continuous, so the image is compact and contains the target set.

## Fidelity

The finite-exponent source is Evans, *Partial Differential Equations*, second edition
(2010), Section 5.7, Theorem 1, printed p. 286. It gives the compact embedding of
$W^{1,p}$ into subcritical $L^q$ for $1\le p<n$. The remark on p. 289 covers the
same-exponent embedding for $1\le p\le\infty$.

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Theorem 9.16, printed p. 285, states the compact embedding at $p=\infty$
in its $p>N$ case. That case gives compactness in the uniform norm on the closure
by Corollary 9.14 and Arzelà–Ascoli. The mean value theorem provides the corresponding
Lipschitz bound for globally $C^1$ functions on the box.

The numbered source theorems treat all of $W^{1,p}$ on bounded open domains with
$C^1$ boundary. The formal result concerns restrictions of globally $C^1$ real-valued
functions and uses $L^p$ as the target throughout. In dimensions at least two, the box
has corners, so reflection and convexity supply the arguments described above. In
positive dimension with positive side lengths, the open and closed boxes agree up to
a null boundary. The coordinate-sum bound uses Brezis's $W^{1,p}$ norm from printed
p. 263. The conclusion gives relative compactness of the unit-bounded set by total
boundedness in the complete space $L^p(Q)$.

Lean represents coordinates by `Fin n → ℝ`, the box by `Set.Icc a b`, and the measure
by `volume.restrict`. The exponent is an extended nonnegative real satisfying
`1 ≤ p`, including `⊤`. `MemLp` explicitly supplies membership, and `MemLp.toLp` supplies
the class. `ContDiff ℝ 1 u` is global, so `fderiv ℝ u x (Pi.single i 1)` is the genuine
coordinate derivative. Continuity on the compact box makes all displayed norms
finite. There are no project-defined objects in the signature requiring definition
links. Unlike the source domain assumptions, Lean also permits unordered or
degenerate corners and $n=0$. In dimension zero the box is a single point of mass one,
and the derivative sum is empty; it is not the zero-measure case.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxRellich`

**Lean:** `AnalysisBase.Sobolev.box_c1_rellich_totallyBounded`, in `AnalysisBase.Sobolev.BoxRellich`

```lean
AnalysisBase.Sobolev.box_c1_rellich_totallyBounded {n : ℕ} (a b : Fin n → ℝ) {p : ENNReal}
  [Fact (1 ≤ p)] :
  TotallyBounded
    {f |
      ∃ u,
        ∃ (hu : MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.Icc a b))),
          ContDiff ℝ 1 u ∧
            MeasureTheory.eLpNorm u p (MeasureTheory.volume.restrict (Set.Icc a b)) +
                  ∑ i,
                    MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) p
                      (MeasureTheory.volume.restrict (Set.Icc a b)) ≤
                1 ∧
              MeasureTheory.MemLp.toLp u hu = f}
```

**Proof record:** [[Box-Rellich-Totally-Bounded.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
