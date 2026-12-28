---
type: "theorem"
title: "L-infinity slice-increment bound for C1 functions on a box"
summary: "At p = ∞ the difference between two coordinate slices is bounded by their separation times the box L-infinity norm of the corresponding partial derivative."
tags: ["analysis", "sobolev-spaces", "trace-inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_slice_holder_top"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxTrace"
task: "BOX-SLICE-HOLDER-TOP"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $n\ge0$ be an integer, let $a,b\in\mathbb{R}^{n+1}$ satisfy $a_j\le b_j$ for
every $j\in\{0,\ldots,n\}$, and set $Q=\prod_{j=0}^{n}[a_j,b_j]$.
Fix $i\in\{0,\ldots,n\}$, and suppose $u:\mathbb{R}^{n+1}\to\mathbb{R}$ is $C^1$ in a
neighborhood of each point of $Q$. Let $Q_i=\prod_{j\ne i}[a_j,b_j]$, and let
$\iota_i(r,y)$ insert $r$ as coordinate $i$ of $y\in\mathbb{R}^n$, keeping the remaining
coordinates in their original order. Write $\partial_i u(x)=Du(x)e_i$, where $e_i$ is the
$i$th coordinate vector. For any $s,t\in[a_i,b_i]$,
$$
\bigl\|y\mapsto u(\iota_i(s,y))-u(\iota_i(t,y))\bigr\|_{L^\infty(Q_i)}
\le |s-t|\,\|\partial_i u\|_{L^\infty(Q)}.
$$
The essential suprema use the unnormalized Lebesgue product measure on the indicated
coordinate space. No side is required to have positive length, and $s,t$ need not be
ordered. When $n=0$, $Q_i$ is the zero-dimensional singleton with measure one.

## Why it matters

This is the $p=\infty$ endpoint of [[Box-C1-Slice-Holder]], whose factor
$|s-t|^{1-1/p}$ becomes $|s-t|$: coordinate slices are Lipschitz in the slice
parameter with values in $L^\infty$.

## Proof idea

If a side of $Q_i$ has zero length, $Q_i$ has measure zero and the left side is $0$.
If $s=t$, the difference is $0$. Otherwise every side of $Q$ is positive. A function
continuous on a nondegenerate closed box is then bounded at every point of the box,
faces and corners included, by its essential supremum, because every relative
neighbourhood of a box point meets the interior in an open set of positive measure.
Applied to $\partial_i u$, this bounds $|\partial_i u|$ on each coordinate segment by
$\|\partial_i u\|_{L^\infty(Q)}$, and the mean value theorem gives the pointwise bound
uniformly in $y$. Take the essential supremum over $Q_i$.

## Fidelity

This is a local estimate. Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011), Theorem 8.8, proof of (6), printed p. 213, gives the
scalar increment bound for $1<p\le\infty$, whose $p=\infty$ case is the one-dimensional
form of this estimate. The box form with constant one is proved locally and is not a
verbatim theorem of Brezis or of Evans, *Partial Differential Equations*, second edition
(2010), Section 5.5.

An a.e. bound in the bulk does not restrict to a fixed face by itself, since a face has
measure zero. The pointwise bound used here comes from the continuity of
$\partial_i u$ on the closed box. The formalization concerns real-valued functions with
ambient $C^1$ regularity at every point of a closed coordinate box, and constructs no
Sobolev representative or trace map.

The coordinate space, insertion and derivative are Mathlib's `Fin (n + 1) → ℝ`,
`Fin.insertNth` and `fderiv ℝ u x (Pi.single i 1)`. The norms are `eLpNorm … ⊤`,
the essential supremum in `ℝ≥0∞`. Compactness and regularity make them finite. Only
Mathlib definitions occur in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxTrace`

**Lean:** `AnalysisBase.Sobolev.box_c1_slice_holder_top`, in `AnalysisBase.Sobolev.BoxTrace`

```lean
AnalysisBase.Sobolev.box_c1_slice_holder_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
  (i : Fin (n + 1)) {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
  {s t : ℝ} (hs : s ∈ Set.Icc (a i) (b i)) (ht : t ∈ Set.Icc (a i) (b i)) :
  MeasureTheory.eLpNorm (fun y => u (i.insertNth s y) - u (i.insertNth t y)) ⊤
      (MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
    ENNReal.ofReal |s - t| *
      MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) ⊤
        (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-C1-Slice-Holder-Top.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
