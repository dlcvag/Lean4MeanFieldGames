---
type: "theorem"
title: "Seminorm properties of the variation"
summary: "Variation is subadditive and absolutely homogeneous on locally integrable functions."
tags: ["analysis", "bounded-variation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.variation_seminorm"]
challenge: "Challenges.AnalysisBase.BoundedVariation.VariationAlgebra"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let
$u,v:\mathbb R^d\to\mathbb R$ be locally integrable on $\Omega$ with respect to Lebesgue
measure. For every $c\in\mathbb R$, the variation of [[Bounded-Variation]] satisfies
$$
V_\Omega(u+v)\leq V_\Omega(u)+V_\Omega(v),\qquad
V_\Omega(cu)=|c|\,V_\Omega(u).
$$
Both formulas are in $[0,\infty]$, with the convention $0\cdot\infty=0$.

## Why it matters

These estimates control variation under linear combinations and give the finite-variation
part of [[BV-Linear-Space]]. They also apply before finiteness of the variation is known.

## Proof idea

Local integrability makes each divergence pairing integrable, since the test field has
compact support inside $\Omega$ and continuous, bounded divergence there. Split the pairing
for $u+v$, bound each term by its supremum, and take the supremum over test fields. A
nonnegative scalar factors out of the integral and the extended supremum. Negating the
test field proves $V_\Omega(-u)=V_\Omega(u)$ and handles negative scalars.

## Fidelity

This is an elementary consequence of Evans–Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition (2015), Definition 5.1(i), printed p. 194, with the open-set
convention on p. 193. It is not a separately numbered theorem on those pages.

The source defines $BV(\Omega)$ using integrable functions with finite variation. This
statement applies to all locally integrable functions and allows infinite variation; it
asserts the two seminorm properties, not a finite-valued or bundled seminorm. The scalar
factor is embedded in the extended nonnegative reals, including $0\cdot\infty=0$.

As in [[Bounded-Variation]], the formal test fields are ambient $C^1$ functions whose compact
topological supports lie inside $\Omega$, with the Euclidean norm bounded by one. This
expresses the source's $C_c^1$ tests on an open set. Each pairing is truncated below at zero
before taking its supremum; the zero test and closure under negation make this the same
supremum. The local integrability hypotheses prevent default-zero values for nonintegrable
pairings. Functions are ambient representatives rather than equivalence classes, consistent
with the source's representative convention. Dimension zero and the empty open set are
allowed; no positivity of $d$, boundedness of $\Omega$, or finiteness of its measure is
assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.VariationAlgebra`

**Lean:** `AnalysisBase.BoundedVariation.variation_seminorm`, in `AnalysisBase.BoundedVariation.VariationAlgebra`

```lean
AnalysisBase.BoundedVariation.variation_seminorm {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u v : AnalysisBase.BoundedVariation.E d → ℝ}
  (hu : MeasureTheory.LocallyIntegrableOn u Ω MeasureTheory.volume)
  (hv : MeasureTheory.LocallyIntegrableOn v Ω MeasureTheory.volume) (c : ℝ) :
  AnalysisBase.BoundedVariation.variation Ω (u + v) ≤
      AnalysisBase.BoundedVariation.variation Ω u + AnalysisBase.BoundedVariation.variation Ω v ∧
    AnalysisBase.BoundedVariation.variation Ω (c • u) =
      ENNReal.ofReal |c| * AnalysisBase.BoundedVariation.variation Ω u
```

**Proof record:** [[Variation-Seminorm.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
