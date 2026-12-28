---
type: "theorem"
title: "A linear isometry of R^d maps the first basis vector to any unit vector"
summary: "For d ≥ 1 and a unit vector ν there is a linear isometric equivalence R of ℝ^d with R e₀ = ν, given by a Householder reflection."
tags: ["analysis", "euclidean-space", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.exists_linearIsometryEquiv_map_single"]
challenge: "Challenges.AnalysisBase.Lp.HyperplaneSplitting"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\ge1$, $e_0=(1,0,\dots,0)\in\mathbb{R}^d$ and $\nu\in\mathbb{R}^d$ with $\|\nu\|=1$. Then there is a linear isometric equivalence $R:\mathbb{R}^d\to\mathbb{R}^d$ with $R\,e_0=\nu$.

## Why it matters

It lets one rotate any unit direction to the first coordinate axis, which is the first step of [[Orthogonal-Hyperplane-Splitting]].

## Proof idea

Take the reflection in the hyperplane orthogonal to $e_0-\nu$ (Mathlib's `Submodule.reflection` and `Submodule.reflection_sub`, which needs only $\|e_0\|=\|\nu\|$; for $\nu=e_0$ it is the identity).

## Fidelity

No printed source is cited, so this is a project lemma, an immediate consequence of the Householder construction in Mathlib. The Lean statement assumes $1\le d$ (so that $e_0$ exists) and $\|\nu\|=1$, both printed above, and the conclusion is the stated existence of $R$ with $Re_0=\nu$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.HyperplaneSplitting`

**Lean:** `AnalysisBase.Lp.exists_linearIsometryEquiv_map_single`, in `AnalysisBase.Lp.HyperplaneSplitting`

```lean
AnalysisBase.Lp.exists_linearIsometryEquiv_map_single {d : ℕ} (hd : 1 ≤ d)
  {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) : ∃ R, R (EuclideanSpace.single ⟨0, hd⟩ 1) = ν
```

**Proof record:** [[Householder-Isometry-To-Unit-Vector.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
