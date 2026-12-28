---
type: "theorem"
title: "L-infinity Poincaré–Wirtinger inequality for $C^1$ functions on a box"
summary: "At p = ∞ subtracting the box mean controls the L-infinity norm by the sum of the coordinate derivative norms, with the same constant as for finite p."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_poincare_wirtinger_top"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxPoincare"
task: "BOX-POINCARE-WIRTINGER-TOP"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude", "codex"]
---

## Statement

Let $n\ge0$ be an integer, let $a,b\in\mathbb R^n$ satisfy $a_j\le b_j$ for every
$j$, and put $Q=\prod_{j=1}^n[a_j,b_j]$. Let $u:\mathbb R^n\to\mathbb R$ be of class
$C^1$ on an open neighbourhood of $Q$. Write $V=\prod_{j=1}^n(b_j-a_j)$ for its
Lebesgue volume, and let $\bar u=V^{-1}\int_Q u(y)\,dy$ if $V>0$ and $\bar u=0$ if
$V=0$. Then
$$
\Vert u-\bar u\Vert_{L^\infty(Q)}
\le 2^n\left(\sum_{j=1}^n(b_j-a_j)\right)
\sum_{i=1}^n\Vert\partial_i u\Vert_{L^\infty(Q)}.
$$
Here $\partial_i u(x)=Du(x)e_i$, and the essential suprema use ambient Lebesgue
measure restricted to $Q$. If $n\ge1$ and a side length is zero, all these norms are
zero. For $n=0$, the box is a singleton with volume one, both sums are empty, and
$u=\bar u$, so the inequality also holds.

## Why it matters

This is the $p=\infty$ endpoint of [[Box-C1-Poincare-Wirtinger]], with the same
constant.

## Proof idea

If $V=0$ the left side is $0$, and if $n=0$ then $u=\bar u$ on $Q$. Otherwise each
$\partial_i u$ is continuous on the nondegenerate closed box, so
$|\partial_i u|\le\|\partial_i u\|_{L^\infty(Q)}$ at every point of $Q$. For
$x,y\in Q$, change one coordinate at a time along segments inside $Q$; the mean value
theorem gives
$|u(x)-u(y)|\le\sum_i(b_i-a_i)\|\partial_i u\|_{L^\infty(Q)}
\le\left(\sum_j(b_j-a_j)\right)\sum_i\|\partial_i u\|_{L^\infty(Q)}$.
The staircase points $z_k$ use the coordinates of $x$ before $k$ and those of $y$
from $k$ onward. Each point stays in $Q$, and consecutive points differ in one
coordinate. Lean applies `BoxEndpoint.enorm_insertNth_sub_le` to each segment
and Mathlib's finite triangle inequality to sum the increments.

For the averaging step, normalize restricted volume to a probability measure.
Write $u(x)-\bar u$ as the integral of $u(x)-u(y)$ and bound its norm by the
integral of the constant oscillation bound. This gives the same estimate for
$|u(x)-\bar u|$. Weaken the constant using $1\le2^n$ and take the essential
supremum over $Q$ with `BoxEndpoint.eLpNorm_top_restrict_le_of_forall`.

## Fidelity

No source prints this result; it is a project lemma. Evans (2010), Chapter 5,
§5.8.1, Theorem 1, printed p. 290, gives Poincaré's inequality for
$u\in W^{1,p}(U)$, $1\le p\le\infty$, on a bounded connected open set $U$ with
$C^1$ boundary, with an unspecified constant $C(n,p,U)$. A box with $n\ge2$ has
corners, so it doesn't meet that assumption, and this is a separately proved box
analogue at $p=\infty$, as [[Box-C1-Poincare-Wirtinger]] is for finite $p$. The
constant $2^n\sum_j(b_j-a_j)$ is that of the finite-$p$ statement, kept so that the
two read alike; at $p=\infty$ the factor $2^n$ isn't needed, and no optimality is
claimed.

The formalized functions are real-valued on `Fin n → ℝ`, of class $C^1$ near every
point of the closed box. The partial derivatives are
`fderiv ℝ u x (Pi.single i 1)`, the norms are `eLpNorm … ⊤`, the essential supremum
in `ℝ≥0∞`, for restricted Lebesgue measure, and the mean is Mathlib's set average
`⨍ y in Icc a b, u y`, which is $0$ at volume zero. The statement is that of
[[Box-C1-Poincare-Wirtinger]] at `p = ⊤`. Only Mathlib definitions occur in the
signature. The implementation is in `AnalysisBase.Sobolev.BoxPoincareEndpoint`,
imported by the challenge's solution module `AnalysisBase.Sobolev.BoxPoincare`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxPoincare`

**Lean:** `AnalysisBase.Sobolev.box_c1_poincare_wirtinger_top`, in `AnalysisBase.Sobolev.BoxPoincareEndpoint`

```lean
AnalysisBase.Sobolev.box_c1_poincare_wirtinger_top {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b)
  {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) :
  MeasureTheory.eLpNorm (fun x => u x - ⨍ (y : Fin n → ℝ) in Set.Icc a b, u y) ⊤
      (MeasureTheory.volume.restrict (Set.Icc a b)) ≤
    (2 ^ n * ∑ j, ENNReal.ofReal (b j - a j)) *
      ∑ i,
        MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) ⊤
          (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-C1-Poincare-Wirtinger-Top.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
