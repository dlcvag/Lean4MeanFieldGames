---
type: "theorem"
title: "Eventual properties along the coercivity filter"
summary: "A property holds eventually along the coercivity filter exactly when it holds on K outside some ball."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.eventually_cobounded_inf_principal_iff"]
challenge: "Challenges.AnalysisBase.Monotone.CoerciveBound"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $D \subseteq X$ be a subset of a normed space and $P$ a property of points of $X$. Then $P$ holds along the filter $\mathrm{cobounded}\sqcap\mathcal P(D)$ (the filter in the definition of [[Coercive-Operator]]) if and only if there is $R$ with $P(v)$ for all $v\in D$ with $\|v\|\ge R$.

## Why it matters

It turns the filter limit in the definition of coercivity into a radius statement, which is the form every a priori bound uses, as in [[Coercive-VI-Solution-Bound]].

## Proof idea

The filter has the basis of sets $\{\|v\|\ge R\}\cap D$, and `Filter.eventually_inf_principal` unfolds the intersection with the principal filter.

## Fidelity

The statement is the standard description of a filter with a basis, with no hypothesis on $D$. It is a project lemma, not stated in a printed source. The Lean proof was adapted from the formalization of the monotone-operator paper (FerreiraGomesUcer2025) and Mathlib.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.CoerciveBound`

**Lean:** `AnalysisBase.Monotone.eventually_cobounded_inf_principal_iff`, in `AnalysisBase.Monotone.CoerciveBound`

```lean
AnalysisBase.Monotone.eventually_cobounded_inf_principal_iff.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] (D : Set X) (P : X → Prop) :
  (∀ᶠ (v : X) in Bornology.cobounded X ⊓ Filter.principal D, P v) ↔ ∃ R, ∀ v ∈ D, R ≤ ‖v‖ → P v
```

**Proof record:** [[Coercivity-Filter-Eventually-Iff.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
