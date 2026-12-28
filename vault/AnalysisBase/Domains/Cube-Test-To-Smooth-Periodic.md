---
type: "theorem"
title: "Smooth periodic coordinate tests yield library smooth periodic tests"
summary: "Every $C^\\infty$ integer-periodic function on coordinate space $\\mathbb{R}^d$ gives a library `SmoothPeriodic d` test with matching values and coordinate derivatives."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.exists_smoothPeriodic_of_cube"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$ and let $\varphi : \mathbb{R}^d \to \mathbb{R}$ be a $C^\infty$ function on supremum-norm coordinate space that is integer-periodic, i.e., $\varphi(x + k) = \varphi(x)$ for all $k \in \mathbb{Z}^d$ and $x \in \mathbb{R}^d$. Then there exists a [[Smooth-Periodic-Function|smooth periodic test function]] $\psi$ on Euclidean $\mathbb{R}^d$ such that:

1. $\psi(x) = \varphi(x)$ for all $x \in \mathbb{R}^d$ (under the coordinate identification between supremum-norm and Euclidean $\mathbb{R}^d$);
2. for every coordinate $i \in \{1, \dots, d\}$ and every $x \in \mathbb{R}^d$, the Euclidean partial derivative $\partial_i \psi(x)$ equals the coordinate Fréchet derivative $D\varphi(x)(e_i)$ along the $i$-th standard basis vector.

## Why it matters

Connects paper-side smooth periodic test functions on `Fin d → ℝ` with the library's `SmoothPeriodic d` test class on `EuclideanSpace ℝ (Fin d)`.

## Proof idea

Transport $\varphi$ through the continuous linear equivalence `PiLp.continuousLinearEquiv 2 ℝ` between `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ`, which preserves $C^\infty$ regularity, integer periodicity, and coordinate directional derivatives.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. All definitions in the signature (`SmoothPeriodic`, `partialDeriv`) live in `AnalysisBase.Spec.Domains.Torus`, so this theorem is included in `Challenges.AnalysisBase.Domains.CubeTorus`.

Vacuity check: because $\varphi$ is `ContDiff ℝ ∞`, `fderiv ℝ φ x` is the genuine Fréchet derivative at every $x$, and constant or trigonometric functions satisfy all hypotheses.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.exists_smoothPeriodic_of_cube`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.exists_smoothPeriodic_of_cube {d : ℕ} (φ : (Fin d → ℝ) → ℝ)
  (hφ : ContDiff ℝ (↑⊤) φ)
  (hper : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun i => ↑(k i)) = φ x) :
  ∃ ψ,
    (∀ (x : (i : Fin d) → (fun x => ℝ) i), ψ.toFun (WithLp.toLp 2 x) = φ x) ∧
      ∀ (i : Fin d) (x : (i : Fin d) → (fun x => ℝ) i),
        AnalysisBase.Domains.partialDeriv i ψ.toFun (WithLp.toLp 2 x) =
          (fderiv ℝ φ x) ((Pi.basisFun ℝ (Fin d)) i)
```

**Proof record:** [[Cube-Test-To-Smooth-Periodic.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
