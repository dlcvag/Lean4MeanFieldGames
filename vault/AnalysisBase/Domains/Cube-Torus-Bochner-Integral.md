---
type: "theorem"
title: "Cube-to-torus transfer preserves Bochner integrals"
summary: "The Bochner integral of a function on $[0, 1)^d$ equals the Bochner integral of its torus transfer on $\\mathbb{T}^d$."
tags: ["analysis", "domains", "torus", "measure-theory"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_integral"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a real normed vector space, and let $f : \mathbb{R}^d \to E$. Then the Bochner integral of the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of $f$ with respect to [[Torus-Measure|normalized Haar measure]] on $\mathbb{T}^d$ equals the Bochner integral of $f$ with respect to Lebesgue measure restricted to $[0, 1)^d$:
$$
\int_{\mathbb{T}^d} \operatorname{cubeToTorus}(f)(x)\,dx = \int_{[0, 1)^d} f(x)\,dx.
$$

Convention. The integral is Mathlib's Bochner integral, which is totalized: it is $0$ when the integrand is not integrable, and it is $0$ for every integrand when $E$ is not complete. So the equality is a statement about the usual Bochner integral when $E$ is a Banach space and $f$ is integrable (then the transfer is integrable too), and it reads $0=0$ otherwise. For example, on $d=1$ with $E=\mathbb{R}$ and $f(x)=1/x$ on $(0,1)$ and $0$ elsewhere, both sides are $0$ although no integral exists; and for the incomplete normed space of finitely supported real sequences with the $\ell^1$ norm, both sides are $0$ even for a constant $f$.

## Why it matters

Transports weak-formulation pairings and energy integrals between the unit cube and the torus.

## Proof idea

Follows from `MeasurePreserving.integral_comp` applied to the measure-preserving measurable embedding given by the coordinate torus section.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: the identity holds unconditionally for Mathlib's totalized Bochner integral (both sides vanish simultaneously when $f$ is non-integrable, by `cubeToTorus_integrable_iff`); applications requiring genuine non-vacuous integrals pair it with `cubeToTorus_integrable_iff`.

**Convention: the integral is totalized.** The Lean statement has no integrability or completeness hypothesis, and `MeasureTheory.integral` returns $0$ for a non-integrable function (both sides vanish together, by `cubeToTorus_integrable_iff`) and for every function when the target $E$ is not complete (Mathlib's `integral_of_not_completeSpace`), however nice $f$ is. The identity is therefore true as stated, but it carries information only for a complete $E$ and an integrable $f$; applications pair it with `cubeToTorus_integrable_iff` and take $E$ complete. The note is a project lemma with no printed source: the citation of Brezis is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_integral`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_integral.{u_1} {d : ℕ} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (f : (Fin d → ℝ) → E) :
  ∫ (x : UnitAddTorus (Fin d)),
      AnalysisBase.Domains.cubeToTorus f x ∂AnalysisBase.Domains.torusMeasure d =
    ∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Ico 0 1, f x
```

**Proof record:** [[Cube-Torus-Bochner-Integral.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->
