---
type: "theorem"
title: "The measure of the structure theorem is the finite BV gradient on open sets of finite mass"
summary: "If a Radon measure and a unit density satisfy the integration by parts formula, then on an open set of finite mass where the function is integrable, the vector measure with that density is the BV gradient of the function and its total variation is the mass."
tags: ["analysis", "bounded-variation", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bvLoc_hasBVGradient"]
challenge: "Challenges.AnalysisBase.BoundedVariation.StructureTheorem"
task: ""
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$, $E=\mathbb R^d$ with the Euclidean norm and Lebesgue measure, $U\subseteq E$ any set, and $f:E\to\mathbb R$. The divergence $\operatorname{div}$ is that of [[Bounded-Variation]]. Let $\mu$ be a Borel measure on $E$ and $\sigma:E\to E$ a map that is $\mu$-almost everywhere equal to a strongly measurable map, with $|\sigma(x)|=1$ for $\mu$-a.e. $x$. Assume the integration by parts formula
$$\int_Uf\,\operatorname{div}\varphi\,dx=-\int_E\varphi\cdot\sigma\,d\mu$$
for every $C^1$ map $\varphi:E\to E$ with compact support and $\operatorname{spt}\varphi\subseteq U$ (the pair of [[BV-Loc-Structure-Theorem]] satisfies it). Let $V\subseteq U$ be open with $\mu(V)<\infty$, and assume $f$ is Lebesgue integrable on $V$. Let $D$ be the finite $E$-valued vector measure $D(A)=\int_{A\cap V}\sigma\,d\mu$, the vector measure with density $\sigma$ with respect to $\mu$ restricted to $V$. Then

* $D$ represents the weak gradient of $f$ on $V$ in the sense of [[BV-Derivative]]: $f\in L^1(V)$, $|D|(E)<\infty$, $|D|(E\setminus V)=0$, and for every scalar test $\varphi$ on $V$ (a $C^1$ function $E\to\mathbb R$ with compact support contained in $V$) and each coordinate $i$, $\varphi$ is $|D|$-integrable, $f\,\partial_i\varphi$ is integrable on $V$, and
$$\int_Vf\,\partial_i\varphi\,dx=-\Bigl(\int_E\varphi\,dD\Bigr)_i;$$
* the total variation of $D$ satisfies $|D|(E)=\mu(V)$.

For instance, if $f$ is in $BV_{\rm loc}(U)$ and $V$ is open and bounded with $\overline V\subseteq U$, then $\mu(V)\le\mu(\overline V)<\infty$ (since $\overline V$ is compact in $U$) and $f$ is integrable on $V$, so the conclusion applies.

## Why it matters

It joins the locally finite theory of [[BV-Loc-Structure-Theorem]] to the finite theory already in the library: [[BV-Derivative]], [[BV-Derivative-Uniqueness-And-Mass]] and [[BV-Membership-Of-Finite-Derivative]] concern a finite vector measure $D$ on a bounded set, and this theorem shows that the restriction of $\sigma\mu$ to $V$ is that $D$, with mass $\mu(V)$. With the formula $\mu(V)=V_V(f)$ of the structure theorem and the uniqueness of the finite gradient, it recovers the identification of the mass of $D$ with the variation.

## Proof idea

The measure $\nu=\mu\llcorner V$ is finite, and $\sigma$ is $\nu$-integrable (bounded by $1$ a.e.). The variation of a vector measure with density $\sigma$ is the measure with density $|\sigma|$ (Mathlib's `Measure.variation_withDensityᵥ`), and $|\sigma|=1$ a.e., so $|D|=\nu$. This gives $|D|(E)=\mu(V)<\infty$ and $|D|(E\setminus V)=0$, and each bounded compactly supported scalar test is $|D|$-integrable. For a scalar test $\varphi$ in $V$ and a coordinate $i$, apply the hypothesis to the field $\Phi=\varphi\,e_i$, which is $C^1$ with compact support in $V\subseteq U$. Its divergence is $\partial_i\varphi$ (only one term of the sum is nonzero) and $\Phi\cdot\sigma=\varphi\sigma_i$. The integral of $f\partial_i\varphi$ over $U$ equals that over $V$, since $\varphi$ vanishes outside $V$. The coordinate of the vector-measure integral is $(\int\varphi\,dD)_i=\int\varphi\,\sigma_i\,d\nu$, from the integral against a density.

## Fidelity

This theorem is not in the book. Evans–Gariepy, revised edition, say after Theorem 5.1 (printed p. 195) only that "the weak first partial derivatives of a BV function are Radon measures", and define the notation $[Df]=\|Df\|\sigma$ (printed p. 196, Notation (i)); the finite theory of this library, [[BV-Derivative]], with a *finite* $E$-valued Borel vector measure and tests on an open set, has no counterpart there. The statement is the bridge between the two, in the form needed.

* The sign convention agrees with the book: the book's formula $\int_Uf\operatorname{div}\phi\,dx=-\int_U\phi\cdot\sigma\,d\|Df\|$ with $\phi=\varphi e_i$ gives $\int f\partial_i\varphi=-\int\varphi\,d[Df]_i$, which is the formula in the definition of the weak gradient.
* $U$ is not assumed open and $f$ is not assumed to be $BV_{\rm loc}$: the hypothesis is the integration by parts formula, and the open set $V\subseteq U$ with $\mu(V)<\infty$ and $f\in L^1(V)$ carry what is needed. The integral on the right of the hypothesis is over $E$, as in [[BV-Loc-Structure-Theorem]]; it is a Bochner integral and equals the integral over $U$ when $\mu(E\setminus U)=0$, which is not assumed.
* The vector measure is $D(A)=\int_{A\cap V}\sigma\,d\mu$, the restriction of the book's $[Df]=\sigma\|Df\|$ to $V$. The mass $|D|(E)=\mu(V)=\|Df\|(V)$ is the book's mass of $[Df]$ on $V$.
* The statement concerns the weak gradient and its mass. The equality of that mass with the variation $V_V(f)$ is [[BV-Loc-Structure-Theorem]] together with the uniqueness of the finite gradient in [[BV-Derivative-Uniqueness-And-Mass]]; it is not restated here.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.StructureTheorem`

**Lean:** `AnalysisBase.BoundedVariation.bvLoc_hasBVGradient`, in `AnalysisBase.BoundedVariation.StructureTheorem`

```lean
AnalysisBase.BoundedVariation.bvLoc_hasBVGradient {d : ℕ}
  {U : Set (AnalysisBase.BoundedVariation.E d)} {f : AnalysisBase.BoundedVariation.E d → ℝ}
  {μ : MeasureTheory.Measure (AnalysisBase.BoundedVariation.E d)}
  {σ : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  (hσm : MeasureTheory.AEStronglyMeasurable σ μ)
  (hσ : ∀ᵐ (x : AnalysisBase.BoundedVariation.E d) ∂μ, ‖σ x‖ = 1)
  (hrep :
    ∀ (φ : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ U →
            ∫ (x : AnalysisBase.BoundedVariation.E d) in U,
                f x * AnalysisBase.BoundedVariation.div φ x =
              -∫ (x : AnalysisBase.BoundedVariation.E d), inner ℝ (φ x) (σ x) ∂μ)
  {V : Set (AnalysisBase.BoundedVariation.E d)} (hV : IsOpen V) (hVU : V ⊆ U) (hμV : μ V < ⊤)
  (hfV : MeasureTheory.Integrable f (MeasureTheory.volume.restrict V)) :
  AnalysisBase.BoundedVariation.HasBVGradient V f ((μ.restrict V).withDensityᵥ σ) ∧
    ((μ.restrict V).withDensityᵥ σ).variation Set.univ = μ V
```

**Proof record:** [[BV-Loc-Gradient-Agreement.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
