---
type: "theorem"
title: "L1 bound for time integrals of integrable cylinder functions"
summary: "The spatial L1 norm of a time integral over [a, b] is at most the time integral over [a, b] of the spatial L1 norm."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_one_intervalSlice_le"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderRepresentative"
task: "CYLINDER-L1-TIME-INTEGRAL-SLICE-BOUND"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
review: "agent"
---

## Statement

Let $a,b\in[0,T]$ and let $g$ be integrable on the [[Cylinder-Measure|cylinder]].
With $dx$ the [[Torus-Measure|normalized torus measure]],
$$
\Bigl\|x\mapsto\int_a^b g(s,x)\,ds\Bigr\|_{L^1(\mathbb T^d)}\le
\Bigl|\int_a^b\int_{\mathbb T^d}|g(s,x)|\,dx\,ds\Bigr|.
$$

## Why it matters

At $p=1$ the bound of [[Cylinder-Time-Integral-Slice-Bound]] has exponent zero and gives no
continuity. This bound tends to zero as the interval shrinks, by absolute continuity of the
integral, which gives continuity of time representatives at $p=1$.

## Proof idea

Bound $|\int_a^b g(s,x)\,ds|$ by $|\int_a^b|g(s,x)|\,ds|$ and exchange the order of
integration by Tonelli.

## Fidelity

A local integral-triangle and Fubini estimate, adapting the fibrewise arguments of Brezis,
Theorem 8.2 and Remark 5, printed p. 204, and Lemmas 8.1–8.2, printed pp. 204–205. The right side
is a real absolute value converted by `ENNReal.ofReal`; the orientation $a>b$ is allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderRepresentative`

**Lean:** `AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_one_intervalSlice_le`, in `AnalysisBase.Sobolev.CylinderRepresentative`

```lean
AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_one_intervalSlice_le {d : ℕ} {T a b : ℝ}
  (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) {g : ℝ × UnitAddTorus (Fin d) → ℝ}
  (hg : MeasureTheory.Integrable g (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)) :
  MeasureTheory.eLpNorm (fun x => ∫ (s : ℝ) in a..b, g (s, x)) 1
      (AnalysisBase.Domains.torusMeasure d) ≤
    ENNReal.ofReal
      |∫ (s : ℝ) in a..b,
          ∫ (x : UnitAddTorus (Fin d)), ‖g (s, x)‖ ∂AnalysisBase.Domains.torusMeasure d|
```

**Proof record:** [[Cylinder-L1-Time-Integral-Slice-Bound.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
