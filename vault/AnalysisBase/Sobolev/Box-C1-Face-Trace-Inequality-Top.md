---
type: "theorem"
title: "L-infinity coordinate-face trace inequality for C1 functions on a box"
summary: "At p = ∞ the essential supremum on any coordinate slice is controlled by the box L-infinity norms of the function and its normal partial derivative."
tags: ["analysis", "sobolev-spaces", "trace-inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_face_trace_le_top"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxTrace"
task: "BOX-FACE-TRACE-TOP"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $n\ge0$ be an integer, let $a,b\in\mathbb{R}^{n+1}$ satisfy $a_j\le b_j$ for
every $j\in\{0,\ldots,n\}$, and set $Q=\prod_{j=0}^{n}[a_j,b_j]$.
Fix $i\in\{0,\ldots,n\}$ with $a_i < b_i$.
Suppose $u:\mathbb{R}^{n+1}\to\mathbb{R}$ is $C^1$ in a neighborhood of each point of $Q$.
Write
$$
Q_i=\prod_{j\ne i}[a_j,b_j],\qquad \ell_i=b_i-a_i,
\qquad \partial_i u(x)=Du(x)e_i,
$$
where $e_i$ is the $i$th coordinate vector. For $y\in\mathbb{R}^n$, let
$\iota_i(c,y)\in\mathbb{R}^{n+1}$ insert $c$ as coordinate $i$, keeping the remaining
coordinates in their original order. For every $c\in[a_i,b_i]$,
$$
\bigl\|y\mapsto u(\iota_i(c,y))\bigr\|_{L^\infty(Q_i)}
\le \|u\|_{L^\infty(Q)} + \ell_i\,\|\partial_i u\|_{L^\infty(Q)}.
$$
The essential suprema use the unnormalized Lebesgue product measure on the indicated
coordinate space. Sides other than $i$ may have zero length. When $n=0$, $Q_i$ is the
zero-dimensional singleton with measure one. Both faces $c=a_i,b_i$ and every interior
slice are included.

## Why it matters

This is the $p=\infty$ endpoint of [[Box-C1-Face-Trace-Inequality]]: its constants
$\ell_i^{-1/p}$ and $\ell_i^{1-1/p}$ become $1$ and $\ell_i$, so the statement is the
finite-exponent one with $p=\infty$.

## Proof idea

If a side of $Q_i$ has zero length, $Q_i$ has measure zero and the left side is $0$.
Otherwise every side of $Q$ is positive. A function continuous on a nondegenerate closed
box is bounded at every point of the box, faces and corners included, by its essential
supremum, because every relative neighbourhood of a box point meets the interior in an
open set of positive measure. So $|u(\iota_i(c,y))|\le\|u\|_{L^\infty(Q)}$ for every
$y\in Q_i$; take the essential supremum over $Q_i$ and add the nonnegative derivative term.

## Fidelity

The finite-exponent argument is Evans, *Partial Differential Equations*, second edition
(2010), Section 5.5, Theorem 1, step 1 of the proof, printed p. 272. At $p=\infty$ no
averaging is needed: the proof gives the stronger bound
$\|u(\iota_i(c,\cdot))\|_{L^\infty(Q_i)}\le\|u\|_{L^\infty(Q)}$, and the stated form
keeps the constants of the finite-exponent theorem so that the two statements agree.
An a.e. bound in the bulk does not restrict to a fixed face by itself, since a face has
measure zero; the pointwise bound comes from the continuity of $u$ on the closed box.

This is a local coordinate-box estimate for real-valued $C^1$ functions. It does not
construct a trace map on $W^{1,\infty}$: the finite-$p$ density argument for traces does
not give density in the $W^{1,\infty}$ norm.

The ambient space is Mathlib's `Fin (n + 1) → ℝ`; insertion is `Fin.insertNth`, and the
derivative is `fderiv ℝ u x (Pi.single i 1)`. The regularity hypothesis is ambient
`ContDiffAt ℝ 1` at every box point. The norms are `eLpNorm … ⊤`, the essential
supremum in `ℝ≥0∞`. Only Mathlib definitions occur in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxTrace`

**Lean:** `AnalysisBase.Sobolev.box_c1_face_trace_le_top`, in `AnalysisBase.Sobolev.BoxTrace`

```lean
AnalysisBase.Sobolev.box_c1_face_trace_le_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
  (i : Fin (n + 1)) (hi : a i < b i) {u : (Fin (n + 1) → ℝ) → ℝ}
  (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i)) :
  MeasureTheory.eLpNorm (fun y => u (i.insertNth c y)) ⊤
      (MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
    MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Icc a b)) +
      ENNReal.ofReal (b i - a i) *
        MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) ⊤
          (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-C1-Face-Trace-Inequality-Top.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
