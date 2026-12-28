---
type: "theorem"
title: "Fundamental lemma on the cylinder"
summary: "An integrable cylinder function orthogonal to every periodic C1 test vanishing at both time faces is zero almost everywhere."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.ae_eq_zero_of_integral_c1PeriodicTest_interiorTime"]
challenge: "Challenges.AnalysisBase.Sobolev.Cylinder"
task: "CYLINDER-FUNDAMENTAL-LEMMA"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
review: "agent"
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$, and let $f$ be integrable for the
[[Cylinder-Measure]] $\mu_{d,T}$. If
$$
\int f\,\varphi\,d\mu_{d,T}=0
$$
for every [[Cylinder-Test-Function|periodic $C^1$ cylinder test]] $\varphi$ vanishing at time
$0$ and at time $T$, then $f=0$ $\mu_{d,T}$-almost everywhere.

## Why it matters

This is the separation property behind uniqueness of weak derivatives
([[Cylinder-Weak-Time-Derivative-Unique]], [[Cylinder-Weak-Space-Derivative-Unique]]) and
hence behind [[Cylinder-Sobolev-Value-Injective]].

## Proof idea

Use separated tests $H(t)\psi(x)$, with $H$ a $C^1$ time profile vanishing at both
faces and $\psi$ a smooth periodic spatial test. Vanishing against all $\psi$ gives, for each
such $H$, a time function whose spatial integrals against every $\psi$ vanish, hence a null
spatial function; vanishing against all $H$ then identifies all rectangle integrals, and a
product-measure uniqueness argument gives $f=0$ almost everywhere.

## Fidelity

Brezis, §9.1, printed p. 263, footnote 2, and Corollary 4.24, printed p. 110, give the
fundamental lemma for $C_c^\infty$ tests on open sets. Here the tests are globally $C^1$,
spatially periodic, and only required to vanish on the two time faces, not to have compact
support. Each test is less restricted, but the class of tests is larger, so the hypothesis
(vanishing against every such test) is stronger and the theorem weaker than Corollary 4.24 on the
open cylinder $(0,T)\times(0,1)^d$; the statement is a periodic-cylinder adaptation, not a
printed result. Integrability of $f$ is an explicit hypothesis. All real $T$ are allowed; for
$T\le0$ the measure is zero and the conclusion is trivial.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Cylinder`

**Lean:** `AnalysisBase.Sobolev.Cylinder.ae_eq_zero_of_integral_c1PeriodicTest_interiorTime`, in `AnalysisBase.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.ae_eq_zero_of_integral_c1PeriodicTest_interiorTime {d : ℕ} {T : ℝ}
  {f : ℝ × UnitAddTorus (Fin d) → ℝ}
  (hf : MeasureTheory.Integrable f (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (h_int :
    ∀ (φ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d),
      φ.InteriorTime T →
        ∫ (z : ℝ × UnitAddTorus (Fin d)),
            f z * φ.toCylinder z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
          0) :
  f =ᵐ[AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T] 0
```

**Proof record:** [[Cylinder-Fundamental-Lemma.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Test-Function]]
<!-- generated:end -->
