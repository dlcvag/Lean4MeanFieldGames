---
type: "theorem"
title: "Translation estimate in the torus Sobolev space at infinity"
summary: "Translating a torus Sobolev function at exponent infinity changes its value by at most d times the Euclidean displacement times the sum of its weak derivative norms."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le_top"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusLipschitz"
sources: ["brezisFunctionalAnalysisSobolev2010", "evansPartialDifferentialEquations2010"]
authored_by: ["codex"]
---

## Statement

Let $d\in\mathbb N$, including $d=0$, and let
$u\in W^{1,\infty}(\mathbb T^d)$ be in the real [[Torus-Sobolev-Space]]. Write
$v(u)$ for its value and $\partial_i u$ for its coordinate weak derivatives in
$L^\infty(\mathbb T^d)$, using the normalized Haar measure of [[Torus-Measure]].
For $h\in\mathbb R^d$, let $q(h)$ be its torus quotient and define translation
on almost-everywhere classes by $\tau_h f(x)=f(x+q(h))$. Then
$$
\|\tau_h v(u)-v(u)\|_{L^\infty}
\le d\,|h|_2\sum_{i=1}^d\|\partial_i u\|_{L^\infty}.
$$
The empty sum for $d=0$ is $0$.

## Why it matters

This supplies the endpoint translation control complementary to
[[Torus-Sobolev-Translation-Estimate]]. It accompanies the compact embedding in
[[Torus-Rellich-Compactness-Top]].

## Proof idea

Regard the same weak-gradient graph as an element of $W^{1,1}$ and mollify there.
Positive normalized convolution preserves the original essential bounds on values
and coordinate derivatives. The derivative bounds give the Euclidean lifts a
common Lipschitz constant $\sum_i\|\partial_i u\|_{L^\infty}$. Equicontinuity
descends through the open quotient map. Arzelà–Ascoli gives a uniform subsequential
limit, which the $L^1$ convergence identifies with the original value almost
everywhere. Its Lipschitz bound gives the displayed estimate even without the
factor $d$. For $d\ge1$ this implies the stated bound; for $d=0$ translation is
the identity.

## Fidelity

Periodic adaptation of Brezis (2011), Proposition 9.3, printed p. 267, as used in
the proof of Theorem 9.16, p. 286. Proposition 9.3 includes $1<p\le\infty$;
this statement treats only $p=\infty$. On an open Euclidean domain the local
estimate restricts the displacement by the distance of an interior subdomain
to the boundary; its whole-space version allows every displacement. Evans
(2010), §5.7, proof of Theorem 1, pp. 287–288, gives a related translation and
mollification argument at finite exponents. His endpoint compactness assertion
is in the remark on p. 289, rather than the numbered theorem.

The domain is the unit torus with normalized Haar measure, the values are real,
and the translation is by the quotient of an arbitrary Euclidean displacement,
with no boundary-distance restriction.
The constant $d\sum_i\|\partial_i u\|_{L^\infty}$ is coarser than the usual
gradient bound; it is retained exactly as formalized. Dimension zero is included.
Translation of native $L^\infty$ classes is Mathlib's measure-preserving
composition, so it is independent of representatives. The proof uses smoothing
in $W^{1,1}$ and uniform compactness, not density of smooth functions in the
$W^{1,\infty}$ graph norm, which fails in positive dimension.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLipschitz`

**Lean:** `AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le_top`, in `AnalysisBase.Sobolev.TorusLipschitz`

```lean
AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le_top {d : ℕ}
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d ⊤)) (h : EuclideanSpace ℝ (Fin d)) :
  ‖(MeasureTheory.Lp.compMeasurePreserving (fun x => x + AnalysisBase.Domains.torusQuotient d h) ⋯)
          (AnalysisBase.Sobolev.Torus.value u) -
        AnalysisBase.Sobolev.Torus.value u‖ ≤
    ↑d * ‖h‖ * ∑ i, ‖(AnalysisBase.Sobolev.Torus.gradient i) u‖
```

**Proof record:** [[Torus-Sobolev-Translation-Estimate-Top.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
