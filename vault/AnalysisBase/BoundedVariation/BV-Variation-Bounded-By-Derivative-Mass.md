---
type: "theorem"
title: "Variation is bounded by derivative mass"
summary: "If a vector measure represents the weak gradient, the test-field variation is at most its total variation mass."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.variation_le_gradient_mass"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-VARIATION-BOUNDED-BY-DERIVATIVE-MASS"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$, and let $u:\mathbb R^d\to\mathbb R$. If a vector measure $D$ represents the weak gradient of $u$ on $\Omega$, in the sense of [[BV-Derivative]], then the variation of [[Bounded-Variation]] satisfies $V_\Omega(u)\le\lvert D\rvert(\mathbb R^d)$. The set $\Omega$ need not be open.

## Why it matters

It is the easy half of the mass identity in [[BV-Derivative-Uniqueness-And-Mass]] and gives [[BV-Membership-Of-Finite-Derivative]].

## Proof idea

For a unit test field $\varphi$, summing the coordinate identities gives $\int_\Omega u\operatorname{div}\varphi=-\int\varphi\cdot dD$, and the integral of a field bounded by one against $D$ is at most $\lvert D\rvert(\mathbb R^d)$.

## Fidelity

Evans–Gariepy, revised edition, Theorem 5.1(ii), p. 195, and §5.1 Remarks (i)–(iii), p. 197, as the easy inequality of the mass characterization. Openness of $\Omega$ is not needed and is not assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.variation_le_gradient_mass`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.variation_le_gradient_mass {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} {u : AnalysisBase.BoundedVariation.E d → ℝ}
  {D :
    MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
      (AnalysisBase.BoundedVariation.E d)}
  (hD : AnalysisBase.BoundedVariation.HasBVGradient Ω u D) :
  AnalysisBase.BoundedVariation.variation Ω u ≤ D.variation Set.univ
```

**Proof record:** [[BV-Variation-Bounded-By-Derivative-Mass.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
