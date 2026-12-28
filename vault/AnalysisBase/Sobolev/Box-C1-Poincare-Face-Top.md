---
type: "theorem"
title: "L-infinity Poincaré inequality for $C^1$ functions vanishing on a box face"
summary: "At p = ∞ a function vanishing on one lower coordinate face is bounded in L-infinity by the side length times its partial derivative in that coordinate."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_poincare_face_top"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxPoincare"
task: "BOX-POINCARE-FACE-TOP"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $n\ge0$ be an integer, let $a,b\in\mathbb R^{n+1}$ satisfy $a_j\le b_j$ for
every $j$, and put $Q=\prod_{j=1}^{n+1}[a_j,b_j]$. Let
$u:\mathbb R^{n+1}\to\mathbb R$ be of class $C^1$ on an open neighbourhood of $Q$.
Fix $i\in\{1,\ldots,n+1\}$ and assume that $u(x)=0$ for every $x\in Q$ with
$x_i=a_i$. Then
$$
\Vert u\Vert_{L^\infty(Q)}
\le (b_i-a_i)\,\Vert\partial_i u\Vert_{L^\infty(Q)}.
$$
Here $\partial_i u(x)=Du(x)e_i$, where $e_i$ is the $i$-th coordinate vector,
and the essential suprema use ambient Lebesgue measure restricted to $Q$. Zero side
lengths are allowed; if any side length is zero, both norms are zero.

## Why it matters

This is the $p=\infty$ endpoint of [[Box-C1-Poincare-Face]], with the same constant
$b_i-a_i$.

## Proof idea

If a side of $Q$ has zero length, $Q$ has measure zero and the left side is $0$.
Otherwise a function continuous on the nondegenerate closed box is bounded at every
point of the box by its essential supremum, so $|\partial_i u|\le\|\partial_i u\|_{L^\infty(Q)}$
everywhere on $Q$. For $x\in Q$, the mean value theorem on the segment from the face
point with $x_i$ replaced by $a_i$ to $x$ gives
$|u(x)|\le (x_i-a_i)\|\partial_i u\|_{L^\infty(Q)}\le(b_i-a_i)\|\partial_i u\|_{L^\infty(Q)}$.
Take the essential supremum over $Q$.

## Fidelity

Brezis (2011), Chapter 8, §8.3, Proposition 8.13, printed p. 218, concerns
$W^{1,p}_0(I)$ on a bounded interval with $1\le p<\infty$. This endpoint is a local
consequence of the fundamental theorem of calculus along coordinate lines, not a
theorem stated there. Only the lower $i$-th face must vanish; the other faces have no
boundary condition.

Lean uses real-valued functions on `Fin (n + 1) → ℝ`, of class $C^1$ near every point
of the closed box. The face is parametrized by `i.insertNth (a i)` over the box with
coordinate $i$ omitted, so $u$ vanishes pointwise on the lower face. The derivative is
`fderiv ℝ u x (Pi.single i 1)`, and the norms are `eLpNorm … ⊤`, the essential
supremum in `ℝ≥0∞`, for ambient restricted Lebesgue measure. Only Mathlib definitions
occur in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxPoincare`

**Lean:** `AnalysisBase.Sobolev.box_c1_poincare_face_top`, in `AnalysisBase.Sobolev.BoxPoincare`

```lean
AnalysisBase.Sobolev.box_c1_poincare_face_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
  {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1))
  (hu_face : ∀ x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0) :
  MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Icc a b)) ≤
    ENNReal.ofReal (b i - a i) *
      MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) ⊤
        (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-C1-Poincare-Face-Top.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
