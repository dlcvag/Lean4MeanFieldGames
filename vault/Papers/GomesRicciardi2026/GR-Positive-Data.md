---
type: "definition"
title: "Strictly positive initial density and inflow (Assumption hp3)"
summary: "The initial density and the inflow lie between 1/C and C."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.HypothesisPositive", "GomesRicciardiChallenge.HypothesisPositive.mk"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

The initial density $m_0$ and the inflow $j$ are **strictly positive and bounded**, with constant $C_d$, if $C_d>0$, $C_d^{-1}\le m_0(x)\le C_d$ for every $x$ in the open [[GR-Box-And-Cylinder|box]] $\Omega$, and $C_d^{-1}\le j(t,x)\le C_d$ for every $(t,x)$ in the lateral set $[0,T]\times\partial\Omega$.

## Why it matters

It is a hypothesis of the main theorem ([[GR-Theorem-Mainalt-Existence]], [[GR-Theorem-Mainalt-Uniqueness]]). The proofs use it to compare integrals against $m_0\,dx$ and $j\,dt\,d\sigma$ with Lebesgue and surface measure, and to build a pair of finite action for the duality theorem.

## Fidelity

This is Assumption `hp3`, item `item8` (`final_version.tex`, l. 742–748). The paper asks the bounds for $j$ on $(0,T)\times\partial\Omega$; the challenge asks them on the closed set $[0,T]\times\partial\Omega$, where the [[GR-Standing-Assumptions|standing assumptions]] make $j$ continuous, so the two are equivalent. The constant is named $C_d$ rather than $C$, so it need not be the constant of Assumption `hp`; taking the larger of the two shows this is no loss.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.HypothesisPositive`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.HypothesisPositive {N : ℕ} (a b : GomesRicciardiChallenge.Point N) (T : ℝ)
  (m0 : GomesRicciardiChallenge.Point N → ℝ) (j : GomesRicciardiChallenge.SpaceTime N → ℝ)
  (Cd : ℝ) : Prop
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->
