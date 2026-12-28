---
type: "theorem"
title: "Endpoint bound for C1 functions on an interval"
summary: "An endpoint value is bounded by the integrals of the function and its derivative, with explicit interval-length factors."
tags: ["analysis", "sobolev-spaces", "trace-inequalities", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.interval_c1_endpoint_bound"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxTrace"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $a,b,p\in\mathbb{R}$ satisfy $a < b$ and $1\le p$, and let
$u:\mathbb{R}\to\mathbb{R}$ be continuously differentiable within $[a,b]$.
Then
$$
\lvert u(a)\rvert^p\le 2^{p-1}\left(
  (b-a)^{-1}\int_{[a,b]}|u(t)|^p\,dt
  +(b-a)^{p-1}\int_{[a,b]}|u'(t)|^p\,dt
\right).
$$
Both integrals use Lebesgue measure. Here $u'$ is the ordinary derivative on $(a,b)$;
its values at the two endpoints do not affect the integral. No ambient differentiability
at the endpoints is required, and the real exponent $p$ is finite.

## Why it matters

This bounds endpoint evaluation in terms of first-order integral data. It is a
one-dimensional model for the coordinate-face estimate in [[Box-C1-Face-Trace-Inequality]].

## Proof idea

The fundamental theorem of calculus gives
$|u(a)|\le |u(t)|+\int_{[a,b]}|u'|$ for every $t\in[a,b]$.
Use $(x+y)^p\le 2^{p-1}(x^p+y^p)$ and the integral power estimate
$(\int_{[a,b]}|u'|)^p\le(b-a)^{p-1}\int_{[a,b]}|u'|^p$.
Integrate in $t$ and divide by $b-a$.

## Fidelity

The source is Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Theorem 8.8, estimate (5), printed p. 212, which states the embedding
$\|u\|_{L^\infty}\le C\|u\|_{W^{1,p}}$ for $1\le p\le\infty$, including unbounded
intervals. The displayed endpoint inequality is a related local estimate whose explicit
constants are proved here, not the formula printed as (5). The formalization treats real-valued
functions that are $C^1$ within a bounded nondegenerate closed interval, finite $p\ge1$,
and evaluation only at its left endpoint. It does not construct a continuous representative
of a Sobolev equivalence class or state a supremum-norm embedding. Its direct
fundamental-theorem-of-calculus proof differs from the extension and density argument
in Brezis's proof of (5), printed p. 213.

Regularity is Mathlib's `ContDiffOn ℝ 1 u (Set.Icc a b)`. The integral uses the ambient
`deriv u`, which agrees with the derivative within the interval on its interior. The proof
establishes integrability by almost-everywhere agreement with the continuous within
derivative; any fallback value of `deriv` at an endpoint is harmless. The factor $b-a$
is strictly positive, and $p=1$ is included. Only Mathlib definitions occur in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxTrace`

**Lean:** `AnalysisBase.Sobolev.interval_c1_endpoint_bound`, in `AnalysisBase.Sobolev.BoxTrace`

```lean
AnalysisBase.Sobolev.interval_c1_endpoint_bound {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p) {u : ℝ → ℝ}
  (hu : ContDiffOn ℝ 1 u (Set.Icc a b)) :
  |u a| ^ p ≤
    2 ^ (p - 1) *
      (((b - a)⁻¹ * ∫ (t : ℝ) in Set.Icc a b, |u t| ^ p) +
        (b - a) ^ (p - 1) * ∫ (t : ℝ) in Set.Icc a b, |deriv u t| ^ p)
```

**Proof record:** [[Interval-C1-Endpoint-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
