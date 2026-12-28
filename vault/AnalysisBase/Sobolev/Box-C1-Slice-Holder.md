---
type: "theorem"
title: "Lp slice-increment bound for C1 functions on a box"
summary: "For every exponent in [1, ∞], the difference between two coordinate slices is bounded by their separation to the power 1 - 1/p times the box Lp norm of the corresponding partial derivative."
tags: ["analysis", "sobolev-spaces", "trace-inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_slice_holder"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxTrace"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $n\ge0$ be an integer, let $a,b\in\mathbb{R}^{n+1}$ satisfy $a_j\le b_j$ for
every $j\in\{0,\ldots,n\}$, and set $Q=\prod_{j=0}^{n}[a_j,b_j]$.
Fix $i\in\{0,\ldots,n\}$ and $1\le p\le\infty$, and suppose
$u:\mathbb{R}^{n+1}\to\mathbb{R}$ is $C^1$ in a neighborhood of each point of $Q$.
Let $Q_i=\prod_{j\ne i}[a_j,b_j]$, and let $\iota_i(r,y)$ insert $r$ as coordinate
$i$ of $y\in\mathbb{R}^n$, keeping the remaining coordinates in their original order.
Write $\partial_i u(x)=Du(x)e_i$, where $e_i$ is the $i$th coordinate vector.
For any $s,t\in[a_i,b_i]$,
$$
\bigl\|y\mapsto u(\iota_i(s,y))-u(\iota_i(t,y))\bigr\|_{L^p(Q_i)}
\le |s-t|^{1-1/p}\|\partial_i u\|_{L^p(Q)}.
$$
All seminorms use the unnormalized Lebesgue product measure on the indicated
coordinate space. No side is required to have positive length, and $s,t$ need not
be ordered. When $n=0$, $Q_i$ is the zero-dimensional singleton with measure one.
For $p=1$, the separation factor is $1$, including when $s=t$, with the convention
$0^0=1$. For $p=\infty$ the exponent $1-1/p$ is $1$, so the estimate is the Lipschitz bound
$\|y\mapsto u(\iota_i(s,y))-u(\iota_i(t,y))\|_{L^\infty(Q_i)}\le|s-t|\,\|\partial_i u\|_{L^\infty(Q)}$.

## Why it matters

For $p>1$, the estimate gives Hölder control of coordinate slices with values in $L^p$,
with exponent $1-1/p$. It complements [[Box-C1-Face-Trace-Inequality]] by controlling
variation between slices. At $p=1$, this particular bound has no positive Hölder
exponent and does not itself give a modulus tending to zero.

## Proof idea

Along each coordinate line, the fundamental theorem of calculus bounds the difference
by the integral of $|\partial_i u|$ between $s$ and $t$. Apply the integral power
estimate on that interval, then integrate over the remaining coordinates and use
Tonelli's theorem. Enlarging the derivative integral to all of $Q$ gives the result.

For $p=\infty$ the argument is pointwise. If a transverse side has zero length, $Q_i$ is null
and the left side is $0$. Otherwise $\partial_i u$ is continuous on $Q$ and every nonempty
relatively open subset of $Q$ has positive measure, so $\sup_Q|\partial_i u|$ equals
$\|\partial_i u\|_{L^\infty(Q)}$, and the mean value theorem along coordinate $i$ gives
$|u(\iota_i(s,y))-u(\iota_i(t,y))|\le|s-t|\sup_Q|\partial_i u|$ for every $y\in Q_i$. The
formal statement splits on $p=\infty$ and uses `box_c1_slice_holder_top`, the endpoint theorem
of [[Box-C1-Slice-Holder-Top]].

## Fidelity

This is a local Hölder–Tonelli estimate adapted from the fibrewise arguments of
Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Theorem 8.2 and Remark 5, printed p. 204, which give a continuous Sobolev
representative and its integral identity. Lemmas 8.1–8.2, printed pp. 204–205, supply
background on zero weak derivatives and continuous primitives. Theorem 8.8, proof
of (6), printed p. 213, gives the scalar Hölder increment bound for $1<p\le\infty$.
Related trace arguments are in Evans, *Partial Differential Equations*,
second edition (2010), Section 5.5, Theorem 1, step 1, printed p. 272, and
Theorem 2, step 2, printed p. 274. The displayed box estimate with constant one is
proved locally; it is not a verbatim theorem from either source.

Evans's Theorem 2 argument treats zero-trace Sobolev functions in a half-space and
gives a bound for almost every height using the full gradient and an unspecified
constant. Here neither a zero-trace hypothesis nor a boundary measure is used:
the estimate holds at every pair of allowed heights with only the selected partial
derivative and product Lebesgue measure.

The formalization concerns real-valued functions with ambient $C^1$ regularity at every
point of a closed coordinate box. It neither constructs representatives of Sobolev
classes nor extends a trace map. It uses only the selected directional derivative,
$1\le p\le\infty$, and arbitrary unordered slice coordinates. The Hölder
interpretation applies to $p>1$; the declaration itself also covers $p=1$ and all
degenerate-box cases described in the Statement.

The coordinate space, insertion and derivative are Mathlib's `Fin (n + 1) → ℝ`,
`Fin.insertNth` and `fderiv ℝ u x (Pi.single i 1)`. Ambient `ContDiffAt ℝ 1` at
each box point ensures that the partial derivative is genuine and continuous there.
The formal norms are extended-valued `eLpNorm` seminorms, with `p : ℝ≥0∞`,
`1 ≤ p` (the value `p = ⊤` is allowed; there `p.toReal⁻¹ = 0`), and exponent `1 - p.toReal⁻¹`. Compactness and regularity
make the displayed seminorms finite. Only Mathlib definitions occur in the signature.

Endpoint. The cited Brezis Theorem 8.8 (6) (printed p. 213) includes $p=\infty$ for the scalar
increment, so the endpoint is covered by the source in one dimension and extended here to the
box slices. The statement previously excluded $p=\infty$ without a reason (the 25 November
Antigravity audit objected, rightly, since the estimate holds there and `plan.md` sections 7
and 14 require it). Following ruling R12 of `pending_decisions.md`, the Lean statement now
covers $1\le p\le\infty$: `hp_top : p ≠ ⊤` is dropped, the finite case is
`box_c1_slice_holder_of_ne_top`, and the endpoint is [[Box-C1-Slice-Holder-Top]], which remains
as the separate statement of the endpoint and is now a special case of this note. The audit's
only reason was the unexplained exclusion; its other points (binders, constant, vacuity, junk
values) were accepted.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxTrace`

**Lean:** `AnalysisBase.Sobolev.box_c1_slice_holder`, in `AnalysisBase.Sobolev.BoxTrace`

```lean
AnalysisBase.Sobolev.box_c1_slice_holder {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
  (i : Fin (n + 1)) {p : ENNReal} (hp : 1 ≤ p) {u : (Fin (n + 1) → ℝ) → ℝ}
  (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) {s t : ℝ} (hs : s ∈ Set.Icc (a i) (b i))
  (ht : t ∈ Set.Icc (a i) (b i)) :
  MeasureTheory.eLpNorm (fun y => u (i.insertNth s y) - u (i.insertNth t y)) p
      (MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
    ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹) *
      MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) p
        (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-C1-Slice-Holder.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
