---
type: "theorem"
title: "Poincaré–Wirtinger inequality for $C^1$ functions on a box"
summary: "Subtracting the box mean controls the Lp norm by the sum of the coordinate derivative norms with an explicit dimension and side-length constant."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_poincare_wirtinger"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxPoincare"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\ge0$ be an integer, let $a,b\in\mathbb R^n$ satisfy $a_j\le b_j$ for
every $j$, and put $Q=\prod_{j=1}^n[a_j,b_j]$. Let $1\le p<\infty$ and
let $u:\mathbb R^n\to\mathbb R$ be of class $C^1$ on an open neighbourhood of $Q$.
Write $V=\prod_{j=1}^n(b_j-a_j)$ for its Lebesgue volume and define its mean by
$$
\bar u=
\begin{cases}
\displaystyle V^{-1}\int_Q u(y)\,dy,& V>0,\\
0,& V=0.
\end{cases}
$$
Then
$$
\Vert u-\bar u\Vert_{L^p(Q)}
\le 2^n\left(\sum_{j=1}^n(b_j-a_j)\right)
\sum_{i=1}^n\Vert\partial_i u\Vert_{L^p(Q)}.
$$
Here $\partial_i u(x)=Du(x)e_i$ and all norms use ambient Lebesgue measure
restricted to $Q$. If $n\ge1$ and a side length is zero, all these norms are
zero. For $n=0$, the box is a singleton with volume one, both sums are empty,
and $u=\bar u$, so the inequality also holds.

## Why it matters

Subtracting the mean removes the additive constant without a boundary condition.
The estimate gives explicit control of oscillation on a box by coordinate
derivatives, as needed in coercivity and compactness arguments.

## Proof idea

First bound a function minus its interval mean by the integral of its absolute
derivative, using the fundamental theorem of calculus. For a positive-volume
box, induct on the dimension: split $u-\bar u$ into its deviation from a
one-coordinate average and the deviation of that average from the full mean.
Use $(A+B)^p\le2^{p-1}(A^p+B^p)$, Jensen's inequality, and Fubini's theorem.
This gives a power-integral estimate with factor $(2^n)^{p-1}$ and weights
$(b_i-a_i)^p$. Bound each weight by the sum of side lengths and each derivative
norm by their sum, use $n\le2^n$, and take the $p$-th root to obtain the stated
nonoptimal constant. Zero-volume boxes and dimension zero are handled separately.

## Fidelity

Evans (2010), Chapter 5, §5.8.1, Theorem 1, printed p. 290 (PDF p. 305), gives
Poincaré's inequality for $u\in W^{1,p}(U)$, $1\le p\le\infty$ (the endpoint $p=\infty$ is included in the book), on a bounded,
connected open set $U$ with $C^1$ boundary. Its constant is an unspecified
$C(n,p,U)$, and the right-hand side uses the $L^p$ norm of the Euclidean gradient.
The present result is a separately proved box analogue: nondegenerate boxes
have corners in dimension at least two, so their interiors do not meet that
theorem's stated $C^1$ boundary assumption. It is not a direct specialization
of that source theorem.
No source prints this result for boxes; it is a project lemma, proved by the
induction on coordinates above.

The endpoint $p=\infty$, which the book includes, is the separate note
[[Box-C1-Poincare-Wirtinger-Top]], with the same constant. So `hp_top : p ≠ ⊤`
splits the result into two statements and leaves no exponent out.

The formalized functions are real-valued, defined on all of `Fin n → ℝ`, and
$C^1$ in the ambient space near the closed box, rather than arbitrary Sobolev
classes on an open domain. The right-hand side uses the sum of the individual
coordinate derivative norms and the explicit constant
$2^n\sum_j(b_j-a_j)$; no optimality is claimed. The coordinate space has
Mathlib's product norm, but no vector norm of the gradient enters the statement.

The norms are extended `eLpNorm` values for restricted Lebesgue measure, finite
by continuity on the compact box. The partial derivatives are
`fderiv ℝ u x (Pi.single i 1)`, genuine derivatives under the ambient regularity
hypothesis. The mean is Mathlib's set average `⨍ y in Icc a b, u y`: it agrees
with the normalized integral at positive volume and equals zero at volume zero.
The source does not include zero-volume boxes or dimension zero; Lean includes
both, with the conventions stated above. For positive-dimensional boxes with
positive side lengths, closing the box does not change the integrals. Only
Mathlib definitions occur in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxPoincare`

**Lean:** `AnalysisBase.Sobolev.box_c1_poincare_wirtinger`, in `AnalysisBase.Sobolev.BoxPoincare`

```lean
AnalysisBase.Sobolev.box_c1_poincare_wirtinger {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b) {p : ENNReal}
  (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) :
  MeasureTheory.eLpNorm (fun x => u x - ⨍ (y : Fin n → ℝ) in Set.Icc a b, u y) p
      (MeasureTheory.volume.restrict (Set.Icc a b)) ≤
    (2 ^ n * ∑ j, ENNReal.ofReal (b j - a j)) *
      ∑ i,
        MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single i 1)) p
          (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Box-C1-Poincare-Wirtinger.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
