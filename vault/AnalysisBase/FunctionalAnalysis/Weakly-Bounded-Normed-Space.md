---
type: "theorem"
title: "Weakly Bounded Subsets of Any Normed Space Are Norm-Bounded"
summary: "In any real or complex normed space (not assumed complete), a subset whose image under every continuous linear functional is bounded is bounded in norm."
tags: ["analysis", "functional-analysis", "banach-steinhaus", "weak-topology"]
aliases: ["Friedman Theorem 4.10.3"]
lean: ["AnalysisBase.FunctionalAnalysis.isBounded_of_forall_dual_isBounded"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.BanachComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $E$ be a normed vector space over $\mathbb{K}$ (not assumed complete), and let $B \subseteq E$. If for every continuous linear functional $f \in E^*$ the image $f(B) \subseteq \mathbb{K}$ is bounded, then $B$ is bounded in norm in $E$.

## Why it matters

Shows that weak boundedness implies norm boundedness even in incomplete normed spaces, because Banach–Steinhaus only requires completeness of the dual space $E^*$, which holds automatically.

## Proof idea

Embed $B$ isometrically into $E^{**}$ via the canonical evaluation map $J : E \hookrightarrow E^{**}$. Because $E^*$ is automatically complete, the pointwise boundedness hypothesis $\sup_{x \in B} \lvert (J x)(f) \rvert < \infty$ for all $f \in E^*$ triggers Banach–Steinhaus on $E^*$, yielding a uniform bound on $\|J x\| = \|x\|$ for $x \in B$.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Theorem 4.10.3, printed p. 159 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`). Boundedness is expressed with Mathlib's `Bornology.IsBounded` to avoid `⨆` defaulting to `0` on unbounded sets. Unlike `isBounded_iff_forall_isBounded_image_and_dual` in `OpenMappingCorollaries.lean`, no `[CompleteSpace E]` hypothesis is assumed. Vacuity check: holds for any subset $B$ of any `RCLike 𝕜` normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.BanachComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.isBounded_of_forall_dual_isBounded`, in `AnalysisBase.FunctionalAnalysis.BanachComplements`

```lean
AnalysisBase.FunctionalAnalysis.isBounded_of_forall_dual_isBounded.{u_1, u_2} {𝕜 : Type u_1}
  {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {B : Set E}
  (hB : ∀ (f : StrongDual 𝕜 E), Bornology.IsBounded (⇑f '' B)) : Bornology.IsBounded B
```

**Proof record:** [[Weakly-Bounded-Normed-Space.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
