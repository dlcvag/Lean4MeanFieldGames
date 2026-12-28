---
type: "theorem"
title: "Coordinate-face trace inequality for C1 functions on a box"
summary: "For every exponent in [1, ∞], the Lp norm on any coordinate slice is controlled by the box Lp norms of the function and its normal partial derivative."
tags: ["analysis", "sobolev-spaces", "trace-inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_face_trace_le"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxTrace"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $n\ge0$ be an integer, let $a,b\in\mathbb{R}^{n+1}$ satisfy $a_j\le b_j$ for
every $j\in\{0,\ldots,n\}$, and set $Q=\prod_{j=0}^{n}[a_j,b_j]$.
Fix $i\in\{0,\ldots,n\}$ with $a_i < b_i$, and let $1\le p\le\infty$.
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
\bigl\|y\mapsto u(\iota_i(c,y))\bigr\|_{L^p(Q_i)}
\le \ell_i^{-1/p}\|u\|_{L^p(Q)}
   +\ell_i^{1-1/p}\|\partial_i u\|_{L^p(Q)}.
$$
For $p=\infty$ the powers $\ell_i^{-1/p}$ and $\ell_i^{1-1/p}$ are read with $1/p=0$, so the
estimate is
$\|y\mapsto u(\iota_i(c,y))\|_{L^\infty(Q_i)}\le\|u\|_{L^\infty(Q)}+\ell_i\|\partial_i u\|_{L^\infty(Q)}$.
All seminorms use the unnormalized Lebesgue product measure on the indicated coordinate
space. Sides other than $i$ may have zero length. When $n=0$, $Q_i$ is the
zero-dimensional singleton with measure one. The estimate includes both faces
$c=a_i,b_i$ and every interior slice.

## Why it matters

It controls the restriction of a smooth function to a coordinate face using volume data.
The constants show how this control depends on the box's thickness in the selected
direction. Together with [[Box-C1-Slice-Holder]], it supplies smooth estimates for
developing traces on boxes.

## Proof idea

Apply the fundamental theorem of calculus along coordinate $i$, then average the
comparison value over $[a_i,b_i]$. This bounds the slice pointwise by
$\ell_i^{-1}\int_{a_i}^{b_i}|u(\iota_i(r,y))|\,dr
+\int_{a_i}^{b_i}|\partial_i u(\iota_i(r,y))|\,dr$.
The $L^p$ triangle inequality, the one-dimensional integral power bound and Tonelli's
theorem give the two terms with the stated powers of $\ell_i$.

For $p=\infty$ the same two-term bound holds with the exponents $1/p=0$, and the proof is
pointwise. If a transverse side has zero length, $Q_i$ is null and the left side is $0$.
Otherwise $u$ is continuous and every nonempty relatively open subset of $Q$ has positive
measure, so $|u(\iota_i(c,y))|\le\sup_Q|u|=\|u\|_{L^\infty(Q)}$, which is at most the
right side. The formal statement splits on $p=\infty$ and uses the endpoint theorem
`box_c1_face_trace_le_top` of [[Box-C1-Face-Trace-Inequality-Top]], which the formal statement
for $p=\infty$ equals once $\ell_i^{-1/p}=1$ and $\ell_i^{1-1/p}=\ell_i$ are substituted.

## Fidelity

The source argument is Evans, *Partial Differential Equations*, second edition (2010),
Section 5.5, Theorem 1, step 1 of the proof, printed p. 272. This uses a cutoff to
obtain a local flat-boundary estimate with an unspecified constant. A related estimate
is Brezis (2011), Chapter 9, Comment 7, Lemma 9.9, printed p. 315, for compactly
supported $C^1$ functions restricted to the boundary of a half-space.

This is a local coordinate-box estimate for real-valued $C^1$ functions. It does not
state Evans's trace-operator theorem on a bounded $C^1$ domain, extend the restriction map
to Sobolev classes, or integrate over the whole boundary. The slice measure is
Lebesgue measure in the remaining coordinates. The constants are explicit powers
of the selected side length, and only its directional derivative occurs, in place
of a full-gradient bound with an unspecified domain constant. No optimality claim
is part of the theorem. Unlike the half-space lemma, it requires no compact support.
Interior slices, $p=1$, $n=0$, and degenerate transverse sides are included.

The ambient space is Mathlib's coordinate space `Fin (n + 1) → ℝ`; insertion is
`Fin.insertNth`, and the derivative is `fderiv ℝ u x (Pi.single i 1)`.
The regularity hypothesis is ambient `ContDiffAt ℝ 1` at every box point, including
boundary points. It makes this derivative genuine and continuous on the box.
The formal seminorms are `eLpNorm` values in the extended nonnegative reals, with
exponent `p : ℝ≥0∞`, `1 ≤ p` (the value `p = ⊤` is allowed; there `p.toReal⁻¹ = 0`); compactness and regularity make all the displayed
seminorms finite. Only Mathlib definitions occur in the signature.

Endpoint. Both sources state the trace estimate for $1\le p<\infty$ (Evans, p. 271 standing
assumption; Brezis, Lemma 9.9 for $1\le p<\infty$), so $p=\infty$ is the project's extension.
It was previously left out without a reason (the 25 November Antigravity audit objected, rightly,
since the estimate holds there and `plan.md` sections 7 and 14 require it). Following ruling R12
of `pending_decisions.md`, the Lean statement now covers $1\le p\le\infty$: the hypothesis
`hp_top : p ≠ ⊤` is dropped, the finite case is `box_c1_face_trace_le_of_ne_top` and the endpoint
is [[Box-C1-Face-Trace-Inequality-Top]]. That note remains the separate statement of the endpoint
and is now a special case of this one. Resolution of the objection: its only reason was the
unexplained exclusion of $p=\infty$; everything else in the audit (binders, constants,
vacuity, junk values) was accepted.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxTrace`

**Lean:** `AnalysisBase.Sobolev.box_c1_face_trace_le`, in `AnalysisBase.Sobolev.BoxTrace`

```lean
AnalysisBase.Sobolev.box_c1_face_trace_le {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
  (i : Fin (n + 1)) (hi : a i < b i) {p : ENNReal} (hp : 1 ≤ p) {u : (Fin (n + 1) → ℝ) → ℝ}
  (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i)) :
  MeasureTheory.eLpNorm (fun y => u (i.insertNth c y)) p
      (MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
    ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹ *
        MeasureTheory.eLpNorm u p (MeasureTheory.volume.restrict (Set.Icc a b)) +
      ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹) *
        MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) p
          (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-C1-Face-Trace-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
