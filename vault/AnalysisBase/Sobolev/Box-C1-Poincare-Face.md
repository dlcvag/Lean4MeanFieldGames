---
type: "theorem"
title: "Poincaré inequality for $C^1$ functions vanishing on a box face"
summary: "For every exponent in [1, ∞], a function vanishing on one lower coordinate face is controlled in Lp by its partial derivative in that coordinate."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_poincare_face"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxPoincare"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $n\ge0$ be an integer, let $a,b\in\mathbb R^{n+1}$ satisfy $a_j\le b_j$ for
every $j$, and put $Q=\prod_{j=1}^{n+1}[a_j,b_j]$. Let $1\le p\le\infty$ and
let $u:\mathbb R^{n+1}\to\mathbb R$ be of class $C^1$ on an open neighbourhood
of $Q$. Fix $i\in\{1,\ldots,n+1\}$ and assume that $u(x)=0$ for every $x\in Q$
with $x_i=a_i$. Then
$$
\Vert u\Vert_{L^p(Q)}
\le (b_i-a_i)\,\Vert\partial_i u\Vert_{L^p(Q)}.
$$
Here $\partial_i u(x)=Du(x)e_i$, where $e_i$ is the $i$-th coordinate vector,
and the norms use ambient Lebesgue measure restricted to $Q$. Zero side lengths
are allowed; if any side length is zero, both norms are zero. For $p=\infty$ the estimate
reads $\Vert u\Vert_{L^\infty(Q)}\le(b_i-a_i)\Vert\partial_i u\Vert_{L^\infty(Q)}$, with the
same constant.

## Why it matters

A value fixed on one face suffices to control the function throughout the box.
This supplies a Poincaré estimate using just one coordinate derivative, without
requiring zero values on the other faces.

## Proof idea

Fix the coordinates other than $i$ and apply [[Interval-C1-Poincare]] to the
resulting one-dimensional function on $[a_i,b_i]$. Its left endpoint lies on
the prescribed zero face, and its derivative is $\partial_i u$. Raise the
inequality to the $p$-th power, integrate over the remaining coordinates using
Tonelli's theorem, and take the $p$-th root.

For $p=\infty$ the argument is pointwise. If a side has zero length, $Q$ is null and both norms
vanish. Otherwise $\partial_i u$ is continuous on $Q$ and nonempty relatively open subsets of
$Q$ have positive measure, so $\sup_Q|\partial_i u|=\Vert\partial_i u\Vert_{L^\infty(Q)}$. For
$x\in Q$ the fundamental theorem of calculus from the zero face to $x$ gives
$|u(x)|\le(x_i-a_i)\sup_Q|\partial_i u|\le(b_i-a_i)\Vert\partial_i u\Vert_{L^\infty(Q)}$. The
formal statement splits on $p=\infty$ and uses `box_c1_poincare_face_top`, the endpoint theorem
of [[Box-C1-Poincare-Face-Top]].

## Fidelity

The source argument is Brezis (2011), Chapter 8, §8.3, Proposition 8.13 and its
proof, printed p. 218 (PDF p. 233). That proposition concerns $W^{1,p}_0(I)$ on
a bounded open interval and controls its full Sobolev norm. The box estimate is
a consequence of the one-endpoint argument in that proof, applied on coordinate
lines and integrated over the complementary coordinates; it is not itself a
theorem stated there. Only an $L^p$ norm is controlled here, with explicit factor
$b_i-a_i$, and only the lower $i$-th face must vanish. The opposite face and the
other faces have no boundary condition. Brezis states the proposition for $1\le p<\infty$; the endpoint $p=\infty$ is the project's
extension (see the last paragraph), and the same one-endpoint argument gives it with the
constant $b_i-a_i$.

Lean uses real-valued functions on `Fin (n + 1) → ℝ`, of class $C^1$ near every
point of the closed box, rather than arbitrary Sobolev functions. The ambient
regularity makes `fderiv ℝ u x (Pi.single i 1)` the genuine coordinate derivative,
including on the faces. The face is parametrized by `i.insertNth (a i)` over the
box with coordinate $i$ omitted; this says exactly that $u$ vanishes pointwise
on the lower face, without a trace or boundary-measure convention.

The norms use ambient restricted Lebesgue measure, not surface measure, and are
finite extended `eLpNorm` values. For positive side lengths, closing the box
does not change its integrals. Zero side lengths are also admitted, giving
$0\le0$ because the box then has ambient measure zero. No norm on the gradient
is used. Only Mathlib definitions occur in the signature.

Endpoint. The statement previously excluded $p=\infty$ without a reason (the 25 November
Antigravity audit objected, rightly, since the inequality holds there with the same constant and
`plan.md` sections 7 and 14 require it). Following ruling R12 of `pending_decisions.md`, the Lean
statement now covers $1\le p\le\infty$: `hp_top : p ≠ ⊤` is dropped, the finite case is
`box_c1_poincare_face_of_ne_top`, and the endpoint is [[Box-C1-Poincare-Face-Top]], which remains
as the separate statement of the endpoint and is now a special case of this note. The audit's
only reason was the unexplained exclusion; its other points (binders, constant, vacuity, junk
values) were accepted.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxPoincare`

**Lean:** `AnalysisBase.Sobolev.box_c1_poincare_face`, in `AnalysisBase.Sobolev.BoxPoincare`

```lean
AnalysisBase.Sobolev.box_c1_poincare_face {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
  {p : ENNReal} (hp : 1 ≤ p) {u : (Fin (n + 1) → ℝ) → ℝ}
  (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1))
  (hu_face : ∀ x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0) :
  MeasureTheory.eLpNorm u p (MeasureTheory.volume.restrict (Set.Icc a b)) ≤
    ENNReal.ofReal (b i - a i) *
      MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) p
        (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-C1-Poincare-Face.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
