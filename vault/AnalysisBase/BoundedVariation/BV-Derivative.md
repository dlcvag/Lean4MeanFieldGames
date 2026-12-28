---
type: "definition"
title: "The distributional derivative measure of a BV function"
summary: "A finite vector measure supported in the domain represents the weak gradient through C1 compactly supported scalar tests."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.HasBVGradient", "AnalysisBase.BoundedVariation.ScalarTest", "AnalysisBase.BoundedVariation.ScalarTest.mk", "AnalysisBase.BoundedVariation.ScalarTest.val", "AnalysisBase.BoundedVariation.ScalarTest.noConfusionType", "AnalysisBase.BoundedVariation.ScalarTest.ctorIdx", "AnalysisBase.BoundedVariation.ScalarTest.mk.inj", "AnalysisBase.BoundedVariation.ScalarTest.mk.injEq", "AnalysisBase.BoundedVariation.ScalarTest.mk.sizeOf_spec", "AnalysisBase.BoundedVariation.ScalarTest.casesOn", "AnalysisBase.BoundedVariation.ScalarTest.rec"]
task: ""
sources: ["evansgariepy2015"]
authored_by: ["codex"]
---

## Statement

Use the Euclidean coordinate derivative from [[Bounded-Variation]].

Let $d\in\mathbb N$, let $E=\mathbb R^d$ with its Euclidean norm, let $\Omega\subseteq E$ be open, and let $u:E\to\mathbb R$. A scalar test is a globally defined $C^1$ function $\varphi:E\to\mathbb R$ with compact topological support contained in $\Omega$.

A vector measure $D$ represents the weak gradient of $u$ on $\Omega$ when $u\in L^1(\Omega)$ and $D$, defined on $E$ and taking values in $E$, satisfies
$$
\lvert D\rvert(E)<\infty,\qquad \lvert D\rvert(E\setminus\Omega)=0,
$$
and, for every scalar test $\varphi$ and coordinate $i$,
$$
\int_\Omega u\,\partial_i\varphi\,dx
=-\left(\int_E\varphi\,dD\right)_i.
$$
The predicate explicitly requires integrability of each scalar test with respect to the vector measure and of each product $u\,\partial_i\varphi$ with respect to restricted Lebesgue measure.

## Why it matters

The relation names the measure-valued weak gradient with a fixed sign convention and ambient extension. Later statements can discuss its total variation and its absolutely continuous and singular parts without choosing a density in advance.

## Behaviour

The additional constructor and projection declarations listed with this note are generated machinery for the bundled tests; they make no separate mathematical claims.

`AnalysisBase.BoundedVariation.Examples.hasBVGradient_zero` proves that the zero vector measure represents the derivative of the zero function on every set. The finite-mass and no-mass-outside clauses both hold, and all displayed test products and pairings are integrable.

The no-mass-outside clause excludes arbitrary measure mass on the boundary and in the complement. It is essential when comparing ambient vector measures that represent a derivative on the same open set. No existence or uniqueness theorem for general BV functions is asserted by this definition.

## Fidelity

Evans–Gariepy, revised edition (2015), Theorem 5.1, printed pp. 194–195, represents the derivative of a locally BV function by a Radon measure and a unit vector density. The notation on printed p. 196 combines them into the vector measure $[Df]$ and writes the negative divergence-pairing identity. These are PDF pages 210–212 in the project's copy. The formal parameter `D` corresponds to that full vector measure $[Du]$; it does not denote only the Lebesgue density, which the revised book calls $Du$ on p. 197.

The formal relation is the finite, global version appropriate to [[Bounded-Variation]]: it requires global $L^1(\Omega)$ membership and finite total vector variation, not merely local finiteness. Mathlib's `VectorMeasure` is a countably additive ambient vector measure; finite variation uses the Euclidean norm. The book works on $\Omega$, while the formal measure is extended by zero outside it. The condition $|D|(\Omega^c)=0$ includes the boundary when $\Omega$ is open and does not describe the distributional derivative of the zero extension of $u$.

Scalar coordinate tests express the book's vector-test identity componentwise. The tests are $C^1$, not $C^\infty$, and compact support must lie inside $\Omega$. Openness is a hypothesis of intended applications, not a field of the predicate. Ambient test functions encode zero extensions of the book's tests. Functions are representatives, with no almost-everywhere quotient, and values of $u$ outside $\Omega$ do not enter the relation.

Both the real integral and the vector-measure integral have default values when their integrands fail the relevant integrability condition. Explicit integrability clauses prevent those defaults from witnessing a weak derivative. The $C^1$ test condition similarly prevents default-zero `fderiv` from being used at nondifferentiable points. Representation, uniqueness, and equality between $|D|(E)$ and the variational supremum remain separate theorem obligations.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.BoundedVariation.HasBVGradient`, in `AnalysisBase.Spec.BoundedVariation.Basic`

```lean
AnalysisBase.BoundedVariation.HasBVGradient {d : ℕ} (Ω : Set (AnalysisBase.BoundedVariation.E d))
  (u : AnalysisBase.BoundedVariation.E d → ℝ)
  (D :
    MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
      (AnalysisBase.BoundedVariation.E d)) :
  Prop
```

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
