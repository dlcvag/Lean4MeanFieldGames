---
type: "theorem"
title: "Almost everywhere differentiability of Sobolev functions for $p>n$"
summary: "A function locally in $W^{1,p}$ with $p>n$ has a continuous version that is differentiable almost everywhere, with derivative given by the weak gradient."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_continuous_ae_eq_hasFDerivAt_of_locally_w1p", "AnalysisBase.Sobolev.w1p_ae_hasFDerivAt_preciseRepresentative"]
challenge: "Challenges.AnalysisBase.Sobolev.DifferentiabilitySobolev"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n\ge0$ and $n< p\le\infty$. Let $f:\mathbb R^n\to\mathbb R$ be locally in $W^{1,p}$ with weak
gradient $g:\mathbb R^n\to\mathbb R^n$: every point has an open neighbourhood $U$ and some
$w\in W^{1,p}(U)$ whose value equals $f$ and whose weak gradient equals $g$ almost everywhere on
$U$. Here $W^{1,p}(U)$ is the Sobolev space of [[Sobolev-Spaces-Open-Sets]].
Then there is a continuous $f':\mathbb R^n\to\mathbb R$ with $f'=f$ almost everywhere such
that $f'$ is Fréchet differentiable at almost every $x$, with $Df'(x)(h)=\langle h,g(x)\rangle$.

On an open set: if $u\in W^{1,p}(\Omega)$, $n< p\le\infty$, the precise representative of $u$ (its
continuous version) is Fréchet differentiable at almost every $x\in\Omega$ with derivative
$\langle\cdot,\nabla u(x)\rangle$ (w1p_ae_hasFDerivAt_preciseRepresentative).

## Why it matters

It is the pointwise differentiability of Sobolev functions above the critical exponent, used in
change-of-variables and area arguments, and the case complementary to
[[Lp-Differentiability-Sobolev]].

## Proof idea

The continuous version is the precise representative. It is continuous on $\Omega$ for $p>n$ by the
local Morrey estimate for $W^{1,p}$. At a point $x$ that is a Lebesgue point of the weak gradient in
$L^q$ for some finite $q$ with $n<q\le p$ ($L^q$-Lebesgue points of $\mathbb R^n$-valued functions, as
in [[Lebesgue-Points-Lp]]) one considers $v(y)=f(y)-f(x)-\langle y-x,g(x)\rangle$, an element of
$W^{1,q}$ of a ball around $x$ with gradient $g-g(x)$ (subtracting an affine function). The local
Morrey estimate bounds $|v(y)-v(x)|$ by $C|x-y|^{1-n/q}$ times the $L^q$ norm of $\nabla v$ on
$B(x,2|x-y|)$, which is $o(|x-y|^{n/q})$ at a Lebesgue point; since $v(x)=0$ this is $o(|x-y|)$.
For $p=\infty$ the exponent is lowered to a finite $q>n$ on a ball. The local statement follows from
the one on open sets by a countable cover.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition, §6.2,
Theorem 6.5, printed p. 265. The book states that $f\in W^{1,p}_{\rm loc}(\mathbb R^n)$, $n<p\le\infty$,
is itself differentiable a.e., with derivative equal to its weak derivative a.e. Differences:

- The book's statement is about $f$, and is true only for the continuous version of $f$, since
  changing $f$ on a countable dense set destroys differentiability everywhere. The Lean statement
  says this explicitly: $f$ has a continuous version with the stated property.

- $W^{1,p}_{\rm loc}$ is given by its pointwise local form, implied by and implying the book's
  definition (as in [[Lp-Differentiability-Sobolev]]).
- "The derivative equals the weak derivative" is stated as `HasFDerivAt f' (innerSL ℝ (g x)) x`,
  because $\langle\cdot,v\rangle$ is the functional of the vector $v$; this is the Riesz
  identification used by the library carrier `W1p`.
- The continuous version is the precise representative of $f$; the claim
  $f'=f$ a.e. is stated. Differentiability is `HasFDerivAt`, not the junk value of `fderiv`.
- $n$ may be $0$ in Lean; the statement is trivial then. $p=\infty$ is included, as in the book.
- The proof is the book's: Morrey's estimate at Lebesgue points of the gradient.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.DifferentiabilitySobolev`

**Lean:** `AnalysisBase.Sobolev.exists_continuous_ae_eq_hasFDerivAt_of_locally_w1p`, in `AnalysisBase.Sobolev.Differentiability`

```lean
AnalysisBase.Sobolev.exists_continuous_ae_eq_hasFDerivAt_of_locally_w1p {n : ℕ} {p : ENNReal}
  [Fact (1 ≤ p)] (hp : ↑n < p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hloc :
    ∀ (x : EuclideanSpace ℝ (Fin n)),
      ∃ U,
        x ∈ U ∧
          ∃ w,
            ↑↑(TauCeti.W1p.value w) =ᵐ[MeasureTheory.volume.restrict ↑U] f ∧
              ↑↑(TauCeti.W1p.gradient w) =ᵐ[MeasureTheory.volume.restrict ↑U] g) :
  ∃ f',
    Continuous f' ∧
      f' =ᵐ[MeasureTheory.volume] f ∧
        ∀ᵐ (x : EuclideanSpace ℝ (Fin n)), HasFDerivAt f' ((innerSL ℝ) (g x)) x
```

**Proof record:** [[Sobolev-Differentiability-Large-Exponent.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
