---
type: "theorem"
title: "Uniqueness and mass of the BV derivative"
summary: "On an open set, the derivative measure of a function is unique and its total variation equals the test-field variation."
tags: ["analysis", "bounded-variation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.gradient_unique_mass"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-DERIVATIVE-UNIQUENESS-AND-MASS"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let $u:\mathbb R^d\to\mathbb R$. If vector measures $D$ and $D'$ both represent the weak gradient of $u$ on $\Omega$, in the sense of [[BV-Derivative]], then $D=D'$ and $\lvert D\rvert(\mathbb R^d)=V_\Omega(u)$, with $V_\Omega$ the variation of [[Bounded-Variation]].

## Why it matters

It makes the derivative measure a well-defined function of $u$ and identifies its mass with the variation, which later results on strict convergence and slicing rely on.

## Proof idea

Uniqueness is [[BV-Derivative-Uniqueness]]. The construction in [[BV-Finite-Derivative-Representation]] gives some derivative with mass at most $V_\Omega(u)$; by uniqueness it is $D$, and [[BV-Variation-Bounded-By-Derivative-Mass]] gives the reverse inequality.

## Fidelity

Evans–Gariepy, revised edition, Theorem 5.1 and its extension argument, pp. 194–195, and §5.1 notation and Remarks (i)–(iii), pp. 196–197. Uniqueness on the ambient space and the global mass identity are consequences of the source, not a separately numbered theorem. The mass is the Euclidean total variation, not a sum of coordinate variations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.gradient_unique_mass`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.gradient_unique_mass {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ}
  {D D' :
    MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
      (AnalysisBase.BoundedVariation.E d)}
  (hD : AnalysisBase.BoundedVariation.HasBVGradient Ω u D)
  (hD' : AnalysisBase.BoundedVariation.HasBVGradient Ω u D') :
  D = D' ∧ D.variation Set.univ = AnalysisBase.BoundedVariation.variation Ω u
```

**Proof record:** [[BV-Derivative-Uniqueness-And-Mass.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
