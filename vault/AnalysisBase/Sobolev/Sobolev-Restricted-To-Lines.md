---
type: "theorem"
title: "Sobolev functions restricted to coordinate lines"
summary: "A prescribed locally Lp weak coordinate derivative is equivalent to an absolutely continuous representative along almost every parallel line."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.sobolev_restricted_to_lines"]
challenge: "Challenges.AnalysisBase.Sobolev.SobolevLines"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $n\in\mathbb{N}$, choose $i\in\{0,\ldots,n-1\}$, and let $e_i$ be the corresponding
coordinate unit vector of $\mathbb{R}^n$. Let $1\le p\le\infty$ and let
$u,g:\mathbb{R}^n\to\mathbb{R}$ belong to $L^p_{\mathrm{loc}}(\mathbb{R}^n)$: both
functions belong to $L^p(K)$ for every compact $K\subseteq\mathbb{R}^n$, with respect to
restricted Lebesgue measure. Then
$$
\int_{\mathbb{R}^n}u(x)\,\partial_i\varphi(x)\,dx
=-\int_{\mathbb{R}^n}g(x)\varphi(x)\,dx
\qquad\text{for every }\varphi\in C_c^1(\mathbb{R}^n)
$$
if and only if there exists $v:\mathbb{R}^n\to\mathbb{R}$ such that $u=v$
Lebesgue-almost everywhere and, for Lebesgue-almost every base point $x\in\mathbb{R}^n$,
the function $t\mapsto v(x+t e_i)$ is absolutely continuous on $[a,b]$ for every
$a,b\in\mathbb{R}$ with $a\le b$, and the classical derivative of $s\mapsto v(x+s e_i)$
exists at $s=t$ and equals $g(x+t e_i)$ for Lebesgue-almost every $t\in\mathbb{R}$.

Here $C_c^1$ denotes the continuously differentiable functions with compact support, and
$\partial_i\varphi(x)=D\varphi(x)[e_i]$. The representative $v$ is chosen for this fixed
coordinate $i$.

## Why it matters

The result permits one-dimensional calculus along almost every coordinate line when only
the corresponding weak partial derivative is known. It is the directional counterpart of
[[Sobolev-One-Variable-Absolutely-Continuous]], useful for estimating differences of Sobolev
functions along coordinate directions.

## Proof idea

Split the coordinates into the line parameter $t$ and the transverse coordinates $y$ using
a measure-preserving chart. In these coordinates form the primitive
$P(t,y)=\int_0^t g(s,y)\,ds$. Separated smooth test functions show that $u-P$ is almost
everywhere independent of $t$; a fixed smooth weighted average in $t$ supplies the function
$c(y)$. The representative $v(t,y)=c(y)+P(t,y)$ has the required properties by Fubini and
the fundamental theorem of calculus for locally integrable functions. Translate the line
parameter to obtain the assertion for almost every base point. Conversely, integrate the
one-dimensional integration-by-parts identity over the transverse coordinates using Fubini.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015),
Section 4.9.2, Theorem 4.21, printed p. 189 (PDF p. 205; proof continues on printed p. 190),
is the source. It assumes full $W^{1,p}_{\mathrm{loc}}(\mathbb{R}^n)$ membership in the
forward direction and obtains the line properties in every coordinate direction for the
same precise representative $u^*$. Its converse assumes one representative with those
properties in every coordinate direction and concludes full Sobolev membership.

Lean instead fixes one coordinate $i$ and one candidate weak partial derivative $g$, with
$u$ and $g$ locally $L^p$. It characterizes just that weak partial derivative, without
assuming derivatives in other directions. Its representative may depend on $i$ and is not
identified with $u^*$. Thus this is a directional formulation, not the full common precise
representative assertion of the source. Equality of the classical line derivative with the
prescribed $g$ is explicit in Lean and is established in the source proof.

The source uses almost every transverse point in $\mathbb{R}^{n-1}$; Lean uses almost every
base point in $\mathbb{R}^n$. Both line properties are invariant under translation of the
base point along the line, so Fubini relates these parameterizations. The Statement preserves
Lean's base-point quantifier, with a single exceptional set outside which all compact intervals
and the almost-everywhere derivative assertion are covered. Coordinates are indexed from zero
by `Fin n`, whose chosen element entails $n\ge1$.

The Euclidean model is `EuclideanSpace ℝ (Fin n)`, all measures are Lebesgue, and local $L^p$
membership is `MemLp` on every compact set. The whole-space setting and
$C_c^1$ tests agree with the source. `AbsolutelyContinuousOnInterval` expresses interval
absolute continuity and `HasDerivAt` includes derivative existence. The signature uses no
project definitions. Local integrability follows from $p\ge1$, so both compactly supported
test pairings are integrable; `fderiv` is applied to a $C^1$ test function and is an actual
derivative. There is no reliance on default zero integrals or derivatives.

The source states Theorem 4.21 for $1\le p<\infty$, and its proof mollifies and uses convergence in $W^{1,p}_{\mathrm{loc}}$, which fails at $p=\infty$. The endpoint $p=\infty$ is ours: the Lean statement has no hypothesis $p\ne\infty$, and the exponent now lies in $[1,\infty]$. It follows from the case $p=1$, where the source applies, because the statement uses only local integrability and $L^\infty_{\mathrm{loc}}\subset L^1_{\mathrm{loc}}$ (the conclusion mentions neither $p$ nor any $L^p$ norm), and the Lean proof never uses a bound on $p$ beyond $p\ge1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevLines`

**Lean:** `AnalysisBase.Sobolev.sobolev_restricted_to_lines`, in `AnalysisBase.Sobolev.SobolevLines`

```lean
AnalysisBase.Sobolev.sobolev_restricted_to_lines {n : ℕ} {p : ENNReal} (hp : 1 ≤ p) (i : Fin n)
  {u g : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu :
    ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → MeasureTheory.MemLp u p (MeasureTheory.volume.restrict K))
  (hg :
    ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → MeasureTheory.MemLp g p (MeasureTheory.volume.restrict K)) :
  (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          ∫ (x : EuclideanSpace ℝ (Fin n)), u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
            -∫ (x : EuclideanSpace ℝ (Fin n)), g x * φ x) ↔
    ∃ v,
      u =ᵐ[MeasureTheory.volume] v ∧
        ∀ᵐ (x : EuclideanSpace ℝ (Fin n)),
          (∀ (a b : ℝ),
              a ≤ b →
                AbsolutelyContinuousOnInterval (fun t => v (x + t • EuclideanSpace.single i 1)) a
                  b) ∧
            ∀ᵐ (t : ℝ),
              HasDerivAt (fun s => v (x + s • EuclideanSpace.single i 1))
                (g (x + t • EuclideanSpace.single i 1)) t
```

**Proof record:** [[Sobolev-Restricted-To-Lines.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
