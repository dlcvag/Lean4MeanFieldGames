---
type: "theorem"
title: "Linearity of the BV class"
summary: "The BV class on an open Euclidean set is closed under addition and real scalar multiplication."
tags: ["analysis", "bounded-variation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_linear_space"]
challenge: "Challenges.AnalysisBase.BoundedVariation.VariationAlgebra"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$ and let $\Omega\subseteq\mathbb R^d$ be open. Let
$u,v:\mathbb R^d\to\mathbb R$ belong to $BV(\Omega)$ in the sense of [[Bounded-Variation]]:
each is integrable on $\Omega$ for Lebesgue measure and has finite variation there. For
every $c\in\mathbb R$,
$$
u+v\in BV(\Omega),\qquad cu\in BV(\Omega).
$$

## Why it matters

Linear combinations preserve the BV hypotheses used in approximation and weak derivative
arguments.

## Proof idea

Integrability is preserved by addition and scalar multiplication. Integrable functions
are locally integrable, so [[Variation-Seminorm]] bounds the variation of the sum by a sum
of finite values and expresses the variation of the scalar multiple as a product of finite
values.

## Fidelity

This is an elementary consequence of Evans–Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition (2015), Definition 5.1(i), printed p. 194, with the open-set
convention on p. 193. It is not a separately numbered theorem on those pages. The
integrability and finite-variation assumptions are exactly the source's BV conditions.

The conclusion gives closure under the two displayed operations. It does not construct a
vector-space instance, a quotient by almost-everywhere equality, a norm, or completeness.
The source also keeps representatives distinct. The formal functions are defined on all
of $\mathbb R^d$, with membership determined only on $\Omega$.

The test-field and nonnegative-supremum encodings are those of [[Bounded-Variation]]:
ambient $C^1$ tests with compact support inside $\Omega$ express the source's $C_c^1$ tests,
and truncation of pairings below at zero leaves the supremum unchanged. Integrability
ensures that the pairings are genuine integrals. Dimension zero and the empty open set
are included, and neither boundedness nor finite measure of $\Omega$ is assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.VariationAlgebra`

**Lean:** `AnalysisBase.BoundedVariation.bv_linear_space`, in `AnalysisBase.BoundedVariation.VariationAlgebra`

```lean
AnalysisBase.BoundedVariation.bv_linear_space {d : ℕ} {Ω : Set (AnalysisBase.BoundedVariation.E d)}
  (hΩ : IsOpen Ω) {u v : AnalysisBase.BoundedVariation.E d → ℝ}
  (hu : AnalysisBase.BoundedVariation.MemBV Ω u) (hv : AnalysisBase.BoundedVariation.MemBV Ω v)
  (c : ℝ) :
  AnalysisBase.BoundedVariation.MemBV Ω (u + v) ∧ AnalysisBase.BoundedVariation.MemBV Ω (c • u)
```

**Proof record:** [[BV-Linear-Space.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
