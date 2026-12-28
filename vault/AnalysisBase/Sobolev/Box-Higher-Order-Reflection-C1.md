---
type: "theorem"
title: "Higher-order C¹ reflection across a box face"
summary: "The reflection with coefficients −3 and 4 is C¹ near the closed doubled box and bounds the value and each coordinate derivative in Lp by a factor of 18."
tags: ["analysis", "sobolev-spaces", "extension"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_higher_order_reflection_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxReflection"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\in\mathbb N$, let $i\in\{1,\ldots,n\}$, let $a,b\in\mathbb R^n$, and let
$1\le p\le\infty$. Set
$$
Q=\prod_{k=1}^n[a_k,b_k],\qquad
a'_k=\begin{cases}2a_i-b_i&k=i,\\a_k&k\ne i,\end{cases}
\qquad Q'=\prod_{k=1}^n[a'_k,b_k].
$$
No ordering of $a$ and $b$ is assumed; these products are allowed to be empty.
Suppose $u:\mathbb R^n\to\mathbb R$ is $C^1$ in an ambient neighborhood of each
point of $Q$. Define
$$
R_1(x)_k=\begin{cases}2a_i-x_i&k=i,\\x_k&k\ne i,\end{cases}
\qquad
R_2(x)_k=\begin{cases}(3a_i-x_i)/2&k=i,\\x_k&k\ne i,\end{cases}
$$
and
$$
w(x)=\begin{cases}-3u(R_1(x))+4u(R_2(x))&x_i< a_i,\\u(x)&x_i\ge a_i.\end{cases}
$$
Then $w$ is $C^1$ in an ambient neighborhood of every point of the closed box
$Q'$. For the scalar $L^p$ seminorms with respect to restricted Lebesgue measure
(the essential supremum when $p=\infty$), and coordinate derivatives
$\partial_j f(x)=Df(x)e_j$, one has
$$
\|w\|_{L^p(Q')}\le18\|u\|_{L^p(Q)},\qquad
\|\partial_j w\|_{L^p(Q')}\le18\|\partial_j u\|_{L^p(Q)}
\quad(j=1,\ldots,n),
$$
and
$$
\|w\|_{L^p(Q')}+\sum_{j=1}^n\|\partial_j w\|_{L^p(Q')}
\le18\left(\|u\|_{L^p(Q)}+\sum_{j=1}^n\|\partial_j u\|_{L^p(Q)}\right).
$$

## Why it matters

This extension preserves classical first derivatives across a flat boundary
without a boundary condition on $u$. Its uniform estimates provide a local
building block for Sobolev extension arguments.

## Proof idea

On the reflecting hyperplane, $-3+4=1$ matches values and tangential derivatives,
while $(-3)(-1)+4(-1/2)=1$ matches the normal derivative. The two branches thus
glue with $C^1$ regularity, including near the boundary of the closed doubled box.
Folding by $R_1$ pushes doubled-box measure to twice original-box measure;
folding by $R_2$ gives at most three times that measure. The triangle inequality
and coefficient bounds give the uniform constant $3\cdot2+4\cdot3=18$ for the
value and each derivative. Summing proves the final estimate.

## Fidelity

Evans, *Partial Differential Equations*, second edition (2010), §5.4, Theorem 1
(Extension theorem), printed p. 268, proof steps 1–4 on pp. 268–270, supplies the
local construction. The higher-order reflection formula is equation (3) in
Step 2 on p. 269; the $C^1$ gluing is Step 3 on pp. 269–270, and the local norm
estimate is equation (7) in Step 4 on p. 270.

Evans's local construction reflects between the two half-balls of an open ball,
temporarily assuming $u\in C^1(\overline U)$. The formalization treats a single
arbitrary coordinate box in
$\mathrm{Fin}\,n\to\mathbb R$ and a lower face $x_i=a_i$, translating the
source's flat-boundary reflection. It assumes a globally defined function that
is $C^1$ in ambient neighborhoods of the original closed box and proves the same
ambient regularity near the closed doubled box. It does not carry out the full
theorem's curved-boundary, partition-of-unity, or general Sobolev-function
extension steps. The full theorem assumes a bounded open $U$ with $C^1$ boundary
and a bounded open $V$ with $U\Subset V$, and constructs a bounded linear
extension into $W^{1,p}(\mathbb R^n)$ supported in $V$. Neither that global
operator nor its support conclusion is asserted here.

The estimates give separate scalar coordinate bounds and their sum, with
explicit constant $18$ for every $1\le p\le\infty$. Evans gives an unspecified
constant in his $W^{1,p}$ norm: for finite $p$ that is the $\ell^p$ combination
of the value and coordinate derivative $L^p$ norms, and for $p=\infty$ it is
their sum (definition on printed p. 259). Only $C^1$ regularity is claimed despite
the name "higher-order reflection." There is no assumption $a\le b$: if it fails, both
boxes are empty and the claims reduce to empty-domain statements and zero
seminorms. Degenerate boxes are also admitted. The ambient regularity ensures
that the derivatives in the nonempty-domain estimates are actual derivatives.
All definitions in the signature are from Mathlib; no project definition is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxReflection`

**Lean:** `AnalysisBase.Sobolev.box_higher_order_reflection_c1`, in `AnalysisBase.Sobolev.BoxReflection`

```lean
AnalysisBase.Sobolev.box_higher_order_reflection_c1 {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
  {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) {p : ENNReal} (hp : 1 ≤ p) :
  have a' := Function.update a i (2 * a i - b i);
  have w := fun x =>
    if x i < a i then
      -3 * u (Function.update x i (2 * a i - x i)) +
        4 * u (Function.update x i ((3 * a i - x i) / 2))
    else u x;
  (∀ x ∈ Set.Icc a' b, ContDiffAt ℝ 1 w x) ∧
    MeasureTheory.eLpNorm w p (MeasureTheory.volume.restrict (Set.Icc a' b)) ≤
        18 * MeasureTheory.eLpNorm u p (MeasureTheory.volume.restrict (Set.Icc a b)) ∧
      (∀ (j : Fin n),
          MeasureTheory.eLpNorm (fun x => (fderiv ℝ w x) (Pi.single j 1)) p
              (MeasureTheory.volume.restrict (Set.Icc a' b)) ≤
            18 *
              MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single j 1)) p
                (MeasureTheory.volume.restrict (Set.Icc a b))) ∧
        MeasureTheory.eLpNorm w p (MeasureTheory.volume.restrict (Set.Icc a' b)) +
            ∑ j,
              MeasureTheory.eLpNorm (fun x => (fderiv ℝ w x) (Pi.single j 1)) p
                (MeasureTheory.volume.restrict (Set.Icc a' b)) ≤
          18 *
            (MeasureTheory.eLpNorm u p (MeasureTheory.volume.restrict (Set.Icc a b)) +
              ∑ j,
                MeasureTheory.eLpNorm (fun x => (fderiv ℝ u x) (Pi.single j 1)) p
                  (MeasureTheory.volume.restrict (Set.Icc a b)))
```

**Proof record:** [[Box-Higher-Order-Reflection-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
