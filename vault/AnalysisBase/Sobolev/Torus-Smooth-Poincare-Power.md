---
type: "theorem"
title: "Poincaré inequality in power form for smooth periodic functions"
summary: "For a smooth periodic function on the d-torus and real q ≥ 1, the q-th power integral of the function minus its mean is at most d^(q−1) times the sum of the q-th power integrals of its partial derivatives."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_power"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusPoincare"
task: "TORUS-SMOOTH-POINCARE-POWER"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$, $\varphi$ a [[Smooth-Periodic-Function|smooth periodic function]] on
$\mathbb R^d$ viewed on $\mathbb T^d$, $\bar\varphi=\int_{\mathbb T^d}\varphi\,d\mu_d$ for [[Torus-Measure|normalized Haar measure]] $\mu_d$, and
$q\ge 1$ real. Then
$$
\int_{\mathbb T^d}|\varphi-\bar\varphi|^q\,d\mu_d\le d^{\,q-1}\sum_{i=1}^d
\int_{\mathbb T^d}|D_i\varphi|^q\,d\mu_d,
$$
with the integrals taken in $[0,\infty]$.

## Why it matters

This gives an explicit constant in the Poincaré–Wirtinger inequality, from which the
$L^p$ form [[Torus-Poincare-Wirtinger]] follows.

## Proof idea

Telescope $\varphi(x)-\varphi(y)$ through $d$ points that change one coordinate at a
time, and apply convexity of $t\mapsto t^q$ to the sum of $d$ terms. Each term is a
one-dimensional difference, controlled by
[[Torus-Poincare-Wirtinger-One-Dimensional-Smooth]]. Translation invariance of Haar measure
removes the mixed-coordinate integrals.

## Fidelity

Quantitative periodic variant of Evans, §5.8.1, Theorem 1, p. 290, and Brezis, §9.8,
Comment 3(A), pp. 312–313, which give an unspecified constant on Euclidean domains; neither
gives this $d^{\,q-1}$ formula. For $d=0$ both sides are $0$: the coordinate sum is empty,
and the centered function vanishes on the one-point torus. When $q=1$, Lean's convention
$0^0=1$ applies to the factor $d^{\,q-1}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusPoincare`

**Lean:** `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_power`, in `AnalysisBase.Sobolev.TorusPoincare`

```lean
AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_power {d : ℕ}
  (φ : AnalysisBase.Domains.SmoothPeriodic d) {q : ℝ} (hq : 1 ≤ q) :
  ∫⁻ (x : UnitAddTorus (Fin d)),
      ‖φ.toTorus x -
            ∫ (y : UnitAddTorus (Fin d)), φ.toTorus y ∂AnalysisBase.Domains.torusMeasure d‖ₑ ^
        q ∂AnalysisBase.Domains.torusMeasure d ≤
    ↑d ^ (q - 1) *
      ∑ i,
        ∫⁻ (x : UnitAddTorus (Fin d)),
          ‖φ.derivToTorus i x‖ₑ ^ q ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Torus-Smooth-Poincare-Power.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
