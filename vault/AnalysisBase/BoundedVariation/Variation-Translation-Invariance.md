---
type: "theorem"
title: "Translation and reflection invariance of the variation"
summary: "Translating or reflecting both a function and its domain preserves the variational supremum."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.variation_translation_invariance"]
challenge: "Challenges.AnalysisBase.BoundedVariation.VariationAlgebra"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, let
$u:\mathbb R^d\to\mathbb R$ be any function, and let $h\in\mathbb R^d$. Set
$$
\Omega-h=\{x\in\mathbb R^d:x+h\in\Omega\},\qquad
-\Omega=\{x\in\mathbb R^d:-x\in\Omega\}.
$$
For the extended variational supremum $V$ of [[Bounded-Variation]],
$$
V_{\Omega-h}\bigl(u(\cdot+h)\bigr)=V_\Omega(u),\qquad
V_{-\Omega}\bigl(u(-\,\cdot)\bigr)=V_\Omega(u)
\quad\text{in }[0,\infty].
$$
Here each nonintegrable divergence pairing in the definition of $V$ is assigned value
zero. No measurability or integrability of $u$ is assumed.

## Why it matters

The identities allow a domain and its function to be moved together in local BV estimates.
For locally integrable functions they give the usual translation and reflection
invariance of variation.

## Proof idea

Transport a test field from $\Omega-h$ to $\Omega$ by
$\varphi(x)\mapsto\varphi(y-h)$. For reflection, use
$\varphi(x)\mapsto-\varphi(-y)$, whose divergence is the original divergence evaluated at
$-y$. These transformations preserve regularity, compact support, and the Euclidean norm
bound. Translation and reflection invariance of Lebesgue measure identify the pairings.
Apply the inverse transformations to obtain both inequalities in each equality.

## Fidelity

For locally integrable functions the identities are elementary consequences of the
variational definition in Evans–Gariepy, *Measure Theory and Fine Properties of Functions*,
revised edition (2015), Definition 5.1(i), printed p. 194, with the open-set convention on
p. 193. They are not separately numbered theorems on those pages.

The source's BV definition requires integrability and finite variation. This Lean theorem
requires neither, nor even measurability. It therefore asserts invariance of the formal
supremum on arbitrary functions, using Lean's zero value for a nonintegrable integral. The
Statement includes that convention because without it the claim for arbitrary functions
would not describe classical distributional variation. With local integrability, the
compactly supported divergence pairings are genuinely integrable and the usual
interpretation applies. The theorem does not assert preservation of BV membership or
integrability as an additional conclusion.

The test fields are ambient $C^1$ functions with compact support in the domain and a
Euclidean unit bound; truncating pairings below at zero does not alter their supremum.
Functions are ambient representatives, with no almost-everywhere quotient. The reflection
is specifically $x\mapsto-x$, not a claim about all orthogonal transformations. Openness
is retained although unused by the proof. Dimension zero, the empty open set, and
unbounded domains are all allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.VariationAlgebra`

**Lean:** `AnalysisBase.BoundedVariation.variation_translation_invariance`, in `AnalysisBase.BoundedVariation.VariationAlgebra`

```lean
AnalysisBase.BoundedVariation.variation_translation_invariance {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  (u : AnalysisBase.BoundedVariation.E d → ℝ) (h : AnalysisBase.BoundedVariation.E d) :
  (AnalysisBase.BoundedVariation.variation ((fun x => x + h) ⁻¹' Ω) fun x => u (x + h)) =
      AnalysisBase.BoundedVariation.variation Ω u ∧
    (AnalysisBase.BoundedVariation.variation ((fun x => -x) ⁻¹' Ω) fun x => u (-x)) =
      AnalysisBase.BoundedVariation.variation Ω u
```

**Proof record:** [[Variation-Translation-Invariance.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
