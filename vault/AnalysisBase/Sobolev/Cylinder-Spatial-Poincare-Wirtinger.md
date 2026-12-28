---
type: "theorem"
title: "Spatial Poincaré–Wirtinger inequality on the cylinder"
summary: "For 1 ≤ p ≤ ∞, subtracting each spatial slice's mean bounds its cylinder Lp oscillation by d times the sum of the spatial derivative Lp norms."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_spatial_poincare_wirtinger"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderPoincare"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$, and $1\le p\le\infty$. Equip
$\mathbb T^d=(\mathbb R/\mathbb Z)^d$ with [[Torus-Measure|Haar probability measure]]
$\mu_d$, and use the [[Cylinder-Measure|cylinder measure]]
$$
\mu_{d,T}=(\mathcal L^1\!\restriction(0,T))\otimes\mu_d.
$$
Let $f,g_i:\mathbb R\times\mathbb T^d\to\mathbb R$, for $i=1,\ldots,d$, belong
to $L^p(\mu_{d,T})$. Suppose that each $g_i$ is the $i$th
[[Cylinder-Weak-Derivatives|weak spatial derivative]] of $f$ on this cylinder.
For the spatial mean
$$
m(t)=\int_{\mathbb T^d}f(t,y)\,d\mu_d(y),
$$
which is defined by an integrable slice for almost every $t\in(0,T)$, one has
$$
\bigl\|f(t,x)-m(t)\bigr\|_{L^p(\mu_{d,T})}
\le d\sum_{i=1}^d\|g_i\|_{L^p(\mu_{d,T})}.
$$
No time derivative is assumed. The statement includes $d=0$, with an empty spatial
sum, and $T\le0$, when the cylinder measure is zero.

## Why it matters

This controls spatial oscillation independently of time regularity. It is the spatial
part of [[Cylinder-Poincare-Wirtinger]], where a weak time derivative also controls the
variation of the slice mean.

## Proof idea

Test the cylinder weak derivative relation with separated time and space tests.
A countability argument gives the torus weak derivative relation for almost every time
slice, simultaneously for all smooth periodic tests. Apply the torus power-integral
Poincaré inequality on these slices, integrate in time by Tonelli, and take $p$th roots.
Bounding the coordinate derivative norms by their sum gives the displayed constant $d$.

For $p=\infty$ there is no power integral. The essential bounds of $f$ and $g_i$ on the
cylinder give, for almost every $t$, bounded slices with the slice weak derivatives, hence
elements of $W^{1,\infty}(\mathbb T^d)$ through the torus weak-gradient assembly. The torus
estimate at $p=\infty$ goes through the continuous Lipschitz representative of a
$W^{1,\infty}$ function, not through density, which fails there: the representative differs
from its mean by at most the Lipschitz constant times the diameter $d$ of the unit cell, and
the Lipschitz constant is at most $\sum_i\|g_i(t,\cdot)\|_{L^\infty}$. The slice bounds are at
most the cylinder essential bounds. They pass to the product through a strongly measurable
representative of $f-m$, since $\{|f-m|\le B\}$ need not be measurable.

## Fidelity

This is a periodic, slice-wise adaptation of Evans (2010), §5.8.1, Theorem 1
(Poincaré's inequality), printed p. 290, and Brezis (2011), Comments on Chapter 9,
3(A), printed pp. 312–313, following §9.8. Evans assumes a bounded, connected open
Euclidean domain with $C^1$ boundary; Brezis gives the related connected-domain
mean-subtraction estimate in his bounded-domain discussion. Both use an unspecified
constant and a full-gradient norm, not this cylinder estimate or its constant $d$.
Brezis states $p=\infty$ for connected $C^1$ domains, with no proof. The endpoint $p=\infty$
of this periodic cylinder estimate, with the same constant $d$, is proved here by the
Lipschitz-representative argument above; the printed statements are only for the
connected-domain estimate with an unspecified constant, and the endpoint of the cylinder
formula is ours.

The domain here is the unit periodic torus in space, with Haar probability measure,
times the open interval in time, with unnormalized Lebesgue measure. The conclusion is
integrated over time and subtracts a separate spatial mean on each slice, rather than
one mean over the cylinder. It uses a sum of coordinate derivative norms and an explicit
nonoptimal constant $d$. Only spatial weak derivatives are required. They use the
project's integrable-representative, periodic $C^1$ test convention, with no restriction
at the time faces, as specified in [[Cylinder-Weak-Derivatives]].

The formal exponent lies in the extended nonnegative reals, with $1\le p$ and
$p=\infty$ included, and norms are Mathlib's extended `eLpNorm` values. Membership in $L^p$
on the finite cylinder ensures integrability and integrable spatial slices almost
everywhere. Lean's total integral may assign zero to a nonintegrable exceptional slice;
this does not affect the cylinder norm. No positivity of $T$ or $d$ is added: the
zero-measure case $T\le0$ is trivial, and for $d=0$ the torus is a point and the centered
spatial value vanishes. No time trace or boundary value is asserted.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderPoincare`

**Lean:** `AnalysisBase.Sobolev.cylinder_spatial_poincare_wirtinger`, in `AnalysisBase.Sobolev.CylinderPoincare`

```lean
AnalysisBase.Sobolev.cylinder_spatial_poincare_wirtinger {d : ℕ} {T : ℝ} {p : ENNReal} (hp : 1 ≤ p)
  {f : ℝ × UnitAddTorus (Fin d) → ℝ} {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
  (hf : MeasureTheory.MemLp f p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hg :
    ∀ (i : Fin d), MeasureTheory.MemLp (g i) p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hweak : ∀ (i : Fin d), AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i f (g i)) :
  MeasureTheory.eLpNorm
      (fun z => f z - ∫ (y : UnitAddTorus (Fin d)), f (z.1, y) ∂AnalysisBase.Domains.torusMeasure d)
      p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) ≤
    ↑d * ∑ i, MeasureTheory.eLpNorm (g i) p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)
```

**Proof record:** [[Cylinder-Spatial-Poincare-Wirtinger.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Weak-Derivatives]]
- [[Torus-Measure]]
<!-- generated:end -->
