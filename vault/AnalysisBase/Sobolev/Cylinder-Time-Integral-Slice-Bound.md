---
type: "theorem"
title: "Lp bound for time integrals of cylinder functions"
summary: "The spatial Lp norm of a time integral over [a, b] inside [0, T] is at most |b − a|^(1 − 1/p) times the cylinder Lp norm."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_intervalSlice_le"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderRepresentative"
task: "CYLINDER-TIME-INTEGRAL-SLICE-BOUND"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
review: "agent"
---

## Statement

Let $1\le p\le\infty$, $a,b\in[0,T]$ and $g\in L^p(\mu_{d,T})$ on the
[[Cylinder-Measure|cylinder]], and write $L^p(\mathbb T^d)$ for the
[[Torus-Measure|normalized torus measure]]. Then
$$
\Bigl\|x\mapsto\int_a^b g(s,x)\,ds\Bigr\|_{L^p(\mathbb T^d)}\le|b-a|^{1-1/p}\,\|g\|_{L^p(\mu_{d,T})},
$$
with $1/\infty=0$. Norms are extended-valued seminorms, and $a > b$ is allowed.

## Why it matters

It gives Hölder continuity in time, with values in $L^p(\mathbb T^d)$, of the primitive of a
cylinder $L^p$ function. This is the estimate behind continuous time representatives and slice
traces of [[Cylinder-Sobolev-Space|Sobolev graph]] elements.

## Proof idea

For each $x$, Hölder's inequality on the interval gives
$|\int_a^b g(s,x)\,ds|\le|b-a|^{1-1/p}(\int_a^b|g(s,x)|^p\,ds)^{1/p}$. Raise to the $p$th power,
integrate in $x$ and use Tonelli; for $p=\infty$ the fibre integral is bounded directly by
$|b-a|\,\|g\|_{L^\infty}$.

## Fidelity

A local Hölder–Tonelli estimate, adapting the fibrewise arguments of Brezis, Theorem 8.2 and
Remark 5, printed p. 204, and Lemmas 8.1–8.2, printed pp. 204–205. The constant and the endpoint
$p=\infty$ are proved here, not quoted. The exponent is `1 - p.toReal⁻¹` on `ℝ≥0∞`. At $p=1$
it is zero and the bound reads $\|\cdot\|_{L^1}\le\|g\|_{L^1}$, which does not shrink with the
interval; [[Cylinder-L1-Time-Integral-Slice-Bound]] supplies the shrinking bound. For $T<0$ the
hypotheses on $a,b$ cannot hold.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderRepresentative`

**Lean:** `AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_intervalSlice_le`, in `AnalysisBase.Sobolev.CylinderRepresentative`

```lean
AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_intervalSlice_le {d : ℕ} {T a b : ℝ}
  {p : ENNReal} [Fact (1 ≤ p)] (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
  {g : ℝ × UnitAddTorus (Fin d) → ℝ}
  (hg : MeasureTheory.MemLp g p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)) :
  MeasureTheory.eLpNorm (fun x => ∫ (s : ℝ) in a..b, g (s, x)) p
      (AnalysisBase.Domains.torusMeasure d) ≤
    ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹) *
      MeasureTheory.eLpNorm g p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)
```

**Proof record:** [[Cylinder-Time-Integral-Slice-Bound.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
