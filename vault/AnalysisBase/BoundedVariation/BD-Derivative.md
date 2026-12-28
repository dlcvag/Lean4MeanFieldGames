---
type: "definition"
title: "The symmetric gradient measure of a BD field"
summary: "A symmetric family of finite signed measures carried by the domain represents the symmetric gradient through smooth compactly supported tests."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.HasBDDerivative", "AnalysisBase.BoundedVariation.SmoothTest", "AnalysisBase.BoundedVariation.SmoothTest.mk", "AnalysisBase.BoundedVariation.SmoothTest.val", "AnalysisBase.BoundedVariation.SmoothTest.noConfusionType", "AnalysisBase.BoundedVariation.SmoothTest.ctorIdx", "AnalysisBase.BoundedVariation.SmoothTest.mk.inj", "AnalysisBase.BoundedVariation.SmoothTest.mk.injEq", "AnalysisBase.BoundedVariation.SmoothTest.mk.sizeOf_spec", "AnalysisBase.BoundedVariation.SmoothTest.casesOn", "AnalysisBase.BoundedVariation.SmoothTest.rec"]
sources: []
authored_by: ["claude"]
---
## Statement

Use the notation of [[Bounded-Deformation]]. A smooth test is a $C^\infty$ function $\varphi:E\to\mathbb R$ with compact support contained in $\Omega$. A family $(\varepsilon_{ij})_{i,j=1}^d$ of signed measures on $E$ is the symmetric gradient of $u:E\to E$ on $\Omega$ when $u\in L^1(\Omega;\mathbb R^d)$, $\varepsilon_{ij}=\varepsilon_{ji}$,
$$
\lvert\varepsilon_{ij}\rvert(E)<\infty,\qquad\lvert\varepsilon_{ij}\rvert(E\setminus\Omega)=0,
$$
and, for every smooth test $\varphi$ and all $i,j$, $\varphi$ is $\varepsilon_{ij}$-integrable and
$$
\int_\Omega\frac{u_i\,\partial_j\varphi+u_j\,\partial_i\varphi}{2}\,dx=-\int_E\varphi\,d\varepsilon_{ij}.
$$

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

The trace theorem and the Gauss--Green formula pair the strain measure with test functions that don't vanish on the boundary, so they need the measure itself, not only its total variation.

## Behaviour

The constructor and projection declarations of `SmoothTest` listed with this note are generated machinery. `AnalysisBase.BoundedVariation.DeformationBasic.hasBDDerivative_zero` proves that the zero family represents the symmetric gradient of the zero field on every set. The no-mass-outside clause fixes the measure on $E\setminus\Omega$, as for [[BV-Derivative]]. No existence or uniqueness is asserted here; existence for BD fields is [[BD-Derivative-Representation]].

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Definition 1.1 and the remark after it, p. 9, use the strains $\varepsilon_{ij}(u)$ of (1.2) as bounded measures on $\Omega$. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. The sign convention is that of distributions: for smooth $u$, $\varepsilon_{ij}=\tfrac12(\partial_ju_i+\partial_iu_j)\,dx$ on $\Omega$. The measures are signed measures on all of $E$, with no mass outside $\Omega$, standing for Temam's bounded measures on $\Omega$. Integrability against each measure is required explicitly, so the integral identity can't hold vacuously.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.BoundedVariation.HasBDDerivative`, in `AnalysisBase.Spec.BoundedVariation.Deformation`

```lean
AnalysisBase.BoundedVariation.HasBDDerivative {d : ℕ} (Ω : Set (AnalysisBase.BoundedVariation.E d))
  (u : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d)
  (ε : Fin d → Fin d → MeasureTheory.SignedMeasure (AnalysisBase.BoundedVariation.E d)) : Prop
```

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
