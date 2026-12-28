---
type: "definition"
title: "Weak time and spatial derivatives on a cylinder"
summary: "Integrable cylinder representatives satisfy periodic C1 integration by parts, using zero time faces only for the time derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv", "AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

Let $\mu=\mu_{d,T}$ be [[Cylinder-Measure]], and let $f,g:\mathbb R\times\mathbb T^d\to\mathbb R$. The relation that $g$ is the weak time derivative of $f$ requires both functions to be integrable and
$$
\int g\,\varphi\,d\mu=-\int f\,\partial_t\varphi\,d\mu
$$
for every periodic $C^1$ cylinder test vanishing at time $0$ and time $T$. The relation that $g$ is the $i$th weak spatial derivative of $f$ requires both functions to be integrable and
$$
\int g\,\varphi\,d\mu=-\int f\,\partial_i\varphi\,d\mu
$$
for every periodic $C^1$ cylinder test, without a time-face restriction. In both formulas, test values and derivatives are evaluated through the cylinder section.

## Why it matters

The test class is [[Cylinder-Test-Function]]. These are the representative-level relations used to constrain all derivative components of the cylinder Sobolev graph. The time and spatial test conditions reflect their different boundary terms.

## Behaviour

`AnalysisBase.Sobolev.CylinderGreen.hasWeakTimeDeriv_c1` proves the classical time derivative relation for every bundled test when $T\ge0$, and `.hasWeakSpaceDeriv_c1` proves the spatial relation for every $T$. In `AnalysisBase.Sobolev.Cylinder`, `hasWeakTimeDeriv_congr` and `hasWeakSpaceDeriv_congr` prove invariance under almost-everywhere changes, while `HasWeakTimeDeriv.unique` and `HasWeakSpaceDeriv.unique` prove almost-everywhere uniqueness. The theorem `integrable_mul_test` verifies that the products appearing in the equations are integrable.

## Fidelity

The sign and $L^p$ weak-derivative interpretation follow Brezis (2011), §9.1, printed pp. 263–264, especially the definition and Remark 3. Decision D3 adopts a concrete cylinder version: Haar probability measure in space, unnormalized Lebesgue measure on $(0,T)$ in time, and $C^1$ periodic Euclidean-extension tests. Unlike the compactly supported smooth Euclidean tests in the displayed definition on p. 263, time tests here may reach the endpoints but vanish there; spatial tests have unrestricted time faces. The equivalence with a separately defined compact-test cylinder relation is not claimed as an additional formal theorem.

Both predicates explicitly require $f,g\in L^1(\mu)$. These requirements, combined with the proved boundedness of tests and their genuine classical derivatives, prevent the total-integral convention from admitting fake identities: Lean returns $0$ for a nonintegrable integrand. The predicates impose no terminal or initial value on $f$. They are defined for all $T$; for $T\le0$ the measure is zero and the equations are vacuous with respect to that zero measure. No nondegenerate cylinder theorem should infer $T>0$ from these predicates alone.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv`, in `AnalysisBase.Spec.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv {d : ℕ} {T : ℝ}
  (f g : ℝ × UnitAddTorus (Fin d) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
