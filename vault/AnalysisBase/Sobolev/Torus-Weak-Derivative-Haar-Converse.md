---
type: "theorem"
title: "Torus weak derivatives from Haar integrals"
summary: "If integrable torus functions satisfy the integration-by-parts identity against every smooth periodic test with Haar integrals, they satisfy the cell-defined weak-derivative relation."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_integral_eq"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-WEAK-DERIVATIVE-HAAR-CONVERSE"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$, let $i$ be a coordinate, and let $f,g:\mathbb T^d\to\mathbb R$ be
integrable for [[Torus-Measure|normalized Haar measure]] $\mu_d$. If
$$
\int_{\mathbb T^d} g\,\varphi\,d\mu_d=-\int_{\mathbb T^d} f\,D_i\varphi\,d\mu_d
$$
for every [[Smooth-Periodic-Function|smooth periodic test]] $\varphi$, then $g$ is the $i$th
[[Torus-Weak-Derivative|weak derivative]] of $f$.

## Why it matters

The weak derivative is defined by integrals over the Euclidean unit cell. This result
lets one verify it with intrinsic Haar integrals on the torus instead.

## Proof idea

Transport each Haar integral to the unit cell $(0,1]^d$ through the quotient map, which
preserves measure, and identify the descended tests with their Euclidean lifts.

## Fidelity

Local measure-bridge converse. Evans, §5.2.1, p. 256, gives the weak-derivative
definition, not this transport. The opposite implication is a separate existing declaration,
`AnalysisBase.Domains.HasWeakDeriv.integral_eq`, in a domain module; no single equivalence is
stated.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_integral_eq`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_integral_eq {d : ℕ} {i : Fin d}
  {f g : UnitAddTorus (Fin d) → ℝ}
  (hf : MeasureTheory.Integrable f (AnalysisBase.Domains.torusMeasure d))
  (hg : MeasureTheory.Integrable g (AnalysisBase.Domains.torusMeasure d))
  (h :
    ∀ (φ : AnalysisBase.Domains.SmoothPeriodic d),
      ∫ (x : UnitAddTorus (Fin d)), g x * φ.toTorus x ∂AnalysisBase.Domains.torusMeasure d =
        -∫ (x : UnitAddTorus (Fin d)),
            f x * φ.derivToTorus i x ∂AnalysisBase.Domains.torusMeasure d) :
  AnalysisBase.Domains.HasWeakDeriv i f g
```

**Proof record:** [[Torus-Weak-Derivative-Haar-Converse.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
- [[Torus-Weak-Derivative]]
<!-- generated:end -->
