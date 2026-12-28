---
type: "theorem"
title: "Poincaré inequality for $C^1$ functions on an interval"
summary: "A function vanishing at the left endpoint has Lp norm bounded by the interval length times the Lp norm of its derivative."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.interval_c1_poincare"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxPoincare"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $a,b\in\mathbb R$ with $a\le b$, let $1\le p<\infty$, and let
$u:\mathbb R\to\mathbb R$ be of class $C^1$ on an open neighbourhood of $[a,b]$.
If $u(a)=0$, then
$$
\Vert u\Vert_{L^p([a,b])}
\le (b-a)\,\Vert u'\Vert_{L^p([a,b])}.
$$
The norms use Lebesgue measure restricted to $[a,b]$, and $u'$ is the ordinary
derivative. The case $a=b$ is included, with both norms equal to zero.

## Why it matters

This is the one-dimensional estimate behind [[Box-C1-Poincare-Face]]. It controls a
function by its derivative once a boundary value fixes its additive constant.

## Proof idea

The fundamental theorem of calculus and $u(a)=0$ give
$|u(x)|\le\int_a^b|u'(t)|\,dt$ for every $x\in[a,b]$. Taking the $L^p$ norm of
this constant bound and applying Hölder's inequality gives the factor $b-a$.
Continuity on the compact interval supplies the required integrability.

## Fidelity

Brezis (2011), Chapter 8, §8.3, Proposition 8.13, printed p. 218 (PDF p. 233),
controls the full $W^{1,p}$ norm by the derivative norm for $W^{1,p}_0(I)$ on a
bounded open interval. Here $1\le p<\infty$, as in the definition of that space in
§8.3, printed p. 217. The source imposes zero values at both endpoints; the argument
on p. 218 uses only the left endpoint and yields the displayed $L^p$ bound with
the explicit constant $b-a$. Thus this is a one-endpoint consequence of that
argument, not a literal specialization of the proposition's conclusion and
boundary hypotheses. No full $W^{1,p}$ norm estimate is asserted here.
No source prints this one-endpoint estimate as a statement: it is a project lemma, in the sense of
the owner's decision of 22 November 2026 (section 7 of `plan.md`), read off the proof of
Proposition 8.13, and carries the tag `project-lemma`.

The endpoint $p=\infty$ is the separate note [[Interval-C1-Poincare-Top]], with the
same constant $b-a$. So `hp_top : p ≠ ⊤` splits the result into two statements and
leaves no exponent out.

The formalized functions are real-valued and defined on all of $\mathbb R$, with
ambient $C^1$ regularity near the closed interval, rather than arbitrary Sobolev
classes on its interior. Lean expresses this by `ContDiffAt ℝ 1 u x` at every
$x\in[a,b]$ and uses `deriv u`. It uses restricted Lebesgue measure on the closed
interval; for $a<b$ the endpoints do not change the integrals. It also allows
$a=b$, where the estimate is $0\le0$. Norms are Mathlib's extended `eLpNorm`
values, finite here by compactness and continuity; `ENNReal.ofReal (b - a)` is
the nonnegative interval length. Only Mathlib definitions occur in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxPoincare`

**Lean:** `AnalysisBase.Sobolev.interval_c1_poincare`, in `AnalysisBase.Sobolev.BoxPoincare`

```lean
AnalysisBase.Sobolev.interval_c1_poincare {a b : ℝ} (hle : a ≤ b) {p : ENNReal} (hp : 1 ≤ p)
  (hp_top : p ≠ ⊤) {u : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) (hua : u a = 0) :
  MeasureTheory.eLpNorm u p (MeasureTheory.volume.restrict (Set.Icc a b)) ≤
    ENNReal.ofReal (b - a) *
      MeasureTheory.eLpNorm (deriv u) p (MeasureTheory.volume.restrict (Set.Icc a b))
```

**Proof record:** [[Interval-C1-Poincare.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
