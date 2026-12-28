---
type: "theorem"
title: "L-infinity Poincaré inequality for $C^1$ functions on an interval"
summary: "At p = ∞ a function vanishing at the left endpoint is bounded in L-infinity by the interval length times its derivative."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.interval_c1_poincare_top"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxPoincare"
task: "INTERVAL-POINCARE-TOP"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude", "codex"]
---

## Statement

Let $a,b\in\mathbb R$ with $a\le b$, and let $u:\mathbb R\to\mathbb R$ be of class
$C^1$ on an open neighbourhood of $[a,b]$. If $u(a)=0$, then
$$
\Vert u\Vert_{L^\infty([a,b])}
\le (b-a)\,\Vert u'\Vert_{L^\infty([a,b])}.
$$
The essential suprema use Lebesgue measure restricted to $[a,b]$, and $u'$ is the
ordinary derivative. The case $a=b$ is included, with both norms equal to zero.

## Why it matters

This is the $p=\infty$ endpoint of [[Interval-C1-Poincare]], with the same constant
$b-a$.

## Proof idea

If $a=b$, restricted Lebesgue measure is zero. Otherwise, the fundamental theorem
of calculus and $u(a)=0$ give, for every $x\in[a,b]$,
$$
|u(x)|\le\int_a^b |u'(t)|\,dt=\|u'\|_{L^1([a,b])}.
$$
The derivative is continuous and hence integrable on the compact interval.
The finite-measure comparison of $L^1$ and $L^\infty$ gives
$$
\|u'\|_{L^1([a,b])}\le(b-a)\|u'\|_{L^\infty([a,b])}.
$$
Taking the essential supremum of the first bound proves the result. In Lean,
`norm_sub_le_setIntegral_norm_deriv` supplies the calculus estimate, and
`eLpNorm_le_of_ae_bound_setIntegral_norm`, specialized to `p = ⊤`, combines the
constant bound with Mathlib's exponent comparison. No limiting argument in $p$
is needed.

## Fidelity

This is a project endpoint corollary of the proof of Brezis (2011), Chapter 8,
§8.3, Proposition 8.13, printed p. 218. The printed proposition concerns
$W^{1,p}_0(I)$ on a bounded interval for $1\le p<\infty$; it does not state this
$C^1$ endpoint theorem. The formal proof follows its initial integral estimate
$|u(x)|\le\|u'\|_{L^1}$ and then uses
$\|u'\|_{L^1}\le(b-a)\|u'\|_{L^\infty}$. Only the left endpoint must vanish;
vanishing at the right endpoint is not used. The additional norm comparison is
Mathlib's finite-measure exponent comparison, valid also at $p=\infty$.

Lean uses real-valued functions on $\mathbb R$, with `ContDiffAt ℝ 1 u x` at every
$x\in[a,b]$, and `deriv u`. The norms are `eLpNorm … ⊤`, the essential supremum in
`ℝ≥0∞`, for Lebesgue measure restricted to the closed interval, and
`ENNReal.ofReal (b - a)` is the interval length. The statement is that of
[[Interval-C1-Poincare]] at `p = ⊤`. Only Mathlib definitions occur in the
signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxPoincare`

**Lean:** `AnalysisBase.Sobolev.interval_c1_poincare_top`, in `AnalysisBase.Sobolev.BoxPoincare`

```lean
AnalysisBase.Sobolev.interval_c1_poincare_top {a b : ℝ} (hle : a ≤ b) {u : ℝ → ℝ}
  (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) (hua : u a = 0) :
  MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Icc a b)) ≤
    ENNReal.ofReal (b - a) *
      MeasureTheory.eLpNorm (deriv u) ⊤ (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Interval-C1-Poincare-Top.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
