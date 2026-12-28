---
type: "theorem"
title: "Poincaré–Wirtinger inequality for smooth periodic functions"
summary: "For a smooth periodic function on the d-torus and 1 ≤ p ≤ ∞, the Lp norm of the function minus its mean is at most d times the sum of the Lp norms of its partial derivatives."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusPoincare.smooth_poincare"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusPoincare"
task: "TORUS-POINCARE-WIRTINGER"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex", "claude"]
review: "agent"
---

## Statement

Let $d\ge 0$, $\varphi$ a [[Smooth-Periodic-Function|smooth periodic function]] on
$\mathbb R^d$ viewed on $\mathbb T^d$, $\bar\varphi=\int_{\mathbb T^d}\varphi\,d\mu_d$ for [[Torus-Measure|normalized Haar measure]] $\mu_d$, and
$1\le p\le\infty$. Then
$$
\|\varphi-\bar\varphi\|_{L^p(\mathbb T^d)}\le d\sum_{i=1}^d\|D_i\varphi\|_{L^p(\mathbb T^d)}.
$$

## Why it matters

Poincaré–Wirtinger controls a periodic function by its gradient up to its mean. It is
the coercivity estimate for periodic variational problems.

## Proof idea

Take $p$-th roots in [[Torus-Smooth-Poincare-Power]] with $q=p$, and bound each
$\|D_i\varphi\|_p$ by the sum $S$, so that $d^{\,p-1}\sum_i\|D_i\varphi\|_p^p\le(dS)^p$.

## Fidelity

Periodic analogue of Evans, §5.8.1, Theorem 1, p. 290, and Brezis, §9.8, Comment 3(A),
pp. 312–313. Both allow $1\le p\le\infty$ with an unspecified constant; this result is for
smooth data, all $1\le p\le\infty$, and the explicit nonoptimal constant $d$. Norms are extended
`eLpNorm` values.

The proposal's headline statements for Sobolev functions, `poincare`,
`poincare_gradientLp` and `poincare_eLpNorm` in `AnalysisBase.Sobolev.TorusPoincare`, are not
stated here. Their signatures use `centeredValue`, `gradientLp` or `gradientField`, none of
which is in a `Spec/` module. This note covers only the smooth specialization until those
definitions are specified.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusPoincare`

**Lean:** `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare`, in `AnalysisBase.Sobolev.TorusPoincare`

```lean
AnalysisBase.Sobolev.TorusPoincare.smooth_poincare {d : ℕ}
  (φ : AnalysisBase.Domains.SmoothPeriodic d) {p : ENNReal} (hp : 1 ≤ p) :
  MeasureTheory.eLpNorm
      (fun x =>
        φ.toTorus x -
          ∫ (y : UnitAddTorus (Fin d)), φ.toTorus y ∂AnalysisBase.Domains.torusMeasure d)
      p (AnalysisBase.Domains.torusMeasure d) ≤
    ↑d * ∑ i, MeasureTheory.eLpNorm (φ.derivToTorus i) p (AnalysisBase.Domains.torusMeasure d)
```

**Proof record:** [[Torus-Poincare-Wirtinger.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
