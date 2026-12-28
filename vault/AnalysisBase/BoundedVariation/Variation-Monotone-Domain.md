---
type: "theorem"
title: "Domain monotonicity of the variation"
summary: "Restricting an integrable function to a smaller open domain cannot increase its variation."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.variation_monotone_domain"]
challenge: "Challenges.AnalysisBase.BoundedVariation.VariationAlgebra"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, let $\Omega',\Omega\subseteq\mathbb R^d$ be open with
$\Omega'\subseteq\Omega$, and let $u:\mathbb R^d\to\mathbb R$ be integrable on $\Omega$
with respect to Lebesgue measure. Then the variation of [[Bounded-Variation]] satisfies
$$
V_{\Omega'}(u)\leq V_\Omega(u)\quad\text{in }[0,\infty].
$$

## Why it matters

Variation estimates on a domain also control every smaller open domain. This is the basic
localization inequality for BV arguments.

## Proof idea

A unit test field supported compactly in $\Omega'$ is also admissible on $\Omega$. Its
divergence vanishes outside its topological support, so its pairing over $\Omega'$ equals
its pairing over $\Omega$. Compare the two suprema.

## Fidelity

This is an elementary consequence of Evans–Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition (2015), Definition 5.1(i), printed p. 194, with the open-set
convention on p. 193. It is not a separately numbered theorem on those pages.

The theorem assumes integrability on the larger domain but not finite variation, so the
comparison may involve infinity. Both openness hypotheses and global integrability on
$\Omega$ are retained exactly as stated in Lean, even though its proof works without
them for the totalized variational supremum. No local-integrability-only strengthening is
asserted here.

The formal function is an ambient representative. The compactly supported ambient $C^1$
test fields and truncation of pairings below at zero encode the source's supremum as
explained in [[Bounded-Variation]]. The stated integrability hypothesis makes every
pairing integrable, so no default-zero integral is used to interpret the result. Dimension
zero and empty domains are allowed; no boundedness or finite-measure hypothesis is added.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.VariationAlgebra`

**Lean:** `AnalysisBase.BoundedVariation.variation_monotone_domain`, in `AnalysisBase.BoundedVariation.VariationAlgebra`

```lean
AnalysisBase.BoundedVariation.variation_monotone_domain {d : ℕ}
  {Ω' Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω) (hsub : Ω' ⊆ Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ}
  (hu : MeasureTheory.IntegrableOn u Ω MeasureTheory.volume) :
  AnalysisBase.BoundedVariation.variation Ω' u ≤ AnalysisBase.BoundedVariation.variation Ω u
```

**Proof record:** [[Variation-Monotone-Domain.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
