---
type: "theorem"
title: "Time Green formula with conjugate exponents"
summary: "The cylinder time Green formula when value and derivative fields lie in conjugate Lp spaces."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderGreen.green_holder"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderGreen"
task: "CYLINDER-AC-HOLDER-TIME-GREEN"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $T\ge0$ and let $p,q\in[1,\infty]$ satisfy $1/p+1/q=1$. Let $u,v,d_u,d_v$ be
as in [[Cylinder-AC-Time-Green]]: almost-everywhere absolutely continuous time fibres on $[0,T]$
with derivative fields $d_u,d_v$. Assume $u,d_u\in L^p$ and $v,d_v\in L^q$ on the
[[Cylinder-Measure|cylinder]], and $u(0,\cdot),u(T,\cdot)\in L^p(\mathbb T^d)$ for the [[Torus-Measure|normalized torus measure]],
$v(0,\cdot),v(T,\cdot)\in L^q(\mathbb T^d)$. Then the formula of [[Cylinder-AC-Time-Green]]
holds.

## Why it matters

It replaces four product-integrability hypotheses by membership conditions, which is the
form used when pairing a function in $L^p$ with one in the dual exponent.

## Proof idea

Hölder's inequality ([[Holder-Inequality]]) makes each of the four products integrable,
and [[Cylinder-AC-Time-Green]] applies.

## Fidelity

Brezis, Corollary 8.10, printed p. 215, equation (11), with Hölder's inequality. The
conjugacy is `ENNReal.HolderTriple p q 1`, which includes $(1,\infty)$ and $(\infty,1)$. Endpoint
membership is a hypothesis, not a trace conclusion; this is not yet a trace theorem for the
Sobolev graph.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderGreen`

**Lean:** `AnalysisBase.Sobolev.CylinderGreen.green_holder`, in `AnalysisBase.Sobolev.CylinderGreen`

```lean
AnalysisBase.Sobolev.CylinderGreen.green_holder {d : ℕ} {T : ℝ} {p q : ENNReal} [p.HolderTriple q 1]
  (hT : 0 ≤ T) {u v du dv : ℝ × UnitAddTorus (Fin d) → ℝ}
  (hu :
    ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
      AbsolutelyContinuousOnInterval (fun t => u (t, x)) 0 T)
  (hv :
    ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
      AbsolutelyContinuousOnInterval (fun t => v (t, x)) 0 T)
  (hdu :
    ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
      HasDerivAt (fun t => u (t, z.2)) (du z) z.1)
  (hdv :
    ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
      HasDerivAt (fun t => v (t, z.2)) (dv z) z.1)
  (huLp : MeasureTheory.MemLp u p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hvLp : MeasureTheory.MemLp v q (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hduLp : MeasureTheory.MemLp du p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hdvLp : MeasureTheory.MemLp dv q (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hu0 : MeasureTheory.MemLp (fun x => u (0, x)) p (AnalysisBase.Domains.torusMeasure d))
  (hv0 : MeasureTheory.MemLp (fun x => v (0, x)) q (AnalysisBase.Domains.torusMeasure d))
  (huT : MeasureTheory.MemLp (fun x => u (T, x)) p (AnalysisBase.Domains.torusMeasure d))
  (hvT : MeasureTheory.MemLp (fun x => v (T, x)) q (AnalysisBase.Domains.torusMeasure d)) :
  ∫ (z : ℝ × UnitAddTorus (Fin d)), u z * dv z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
    ∫ (x : UnitAddTorus (Fin d)), u (T, x) * v (T, x) ∂AnalysisBase.Domains.torusMeasure d -
        ∫ (x : UnitAddTorus (Fin d)), u (0, x) * v (0, x) ∂AnalysisBase.Domains.torusMeasure d -
      ∫ (z : ℝ × UnitAddTorus (Fin d)),
        du z * v z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T
```

**Proof record:** [[Cylinder-AC-Holder-Time-Green.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
