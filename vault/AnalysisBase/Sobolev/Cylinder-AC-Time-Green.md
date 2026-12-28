---
type: "theorem"
title: "Time Green formula for absolutely continuous fibres"
summary: "Time integration by parts on the cylinder for functions with absolutely continuous time fibres, under explicit integrability hypotheses."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderGreen.green"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderGreen"
task: "CYLINDER-AC-TIME-GREEN"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $T\ge0$ and $u,v,d_u,d_v:\mathbb R\times\mathbb T^d\to\mathbb R$. Assume that
for almost every $x\in\mathbb T^d$ the fibres $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are
absolutely continuous on $[0,T]$; that for almost every $(t,x)$ in the [[Cylinder-Measure|cylinder]]
these fibres have derivatives $d_u(t,x)$ and $d_v(t,x)$ at $t$; and that $u\,d_v$ and $d_u\,v$
are integrable on the cylinder and $u(0,\cdot)v(0,\cdot)$, $u(T,\cdot)v(T,\cdot)$ are
integrable for the [[Torus-Measure|normalized torus measure]]. Then
$$
\int u\,d_v\,d\mu_{d,T}=\int_{\mathbb T^d}u(T,x)v(T,x)\,dx
-\int_{\mathbb T^d}u(0,x)v(0,x)\,dx-\int d_u\,v\,d\mu_{d,T}.
$$

## Why it matters

This is the representative-level time integration by parts on which trace and energy
identities for cylinder Sobolev functions are built. The Hölder form is
[[Cylinder-AC-Holder-Time-Green]] and the classical form is [[Cylinder-Classical-Time-Green]].

## Proof idea

For almost every $x$, apply one-dimensional integration by parts for absolutely continuous
functions on $[0,T]$ to the fibres, then integrate in $x$ by Fubini. The derivative fields agree
almost everywhere with the fibre derivatives, so they may replace them under the integrals.

## Fidelity

Brezis, Corollary 8.10, printed p. 215, equation (11), is the one-dimensional formula for
$W^{1,p}(I)$. Here it is integrated over the normalized torus, with both boundary terms kept.
Absolute continuity of fibres, the derivative fields and all four integrabilities are explicit
hypotheses, so no Bochner integral defaults to zero. No weak spatial derivative is assumed, and
the theorem does not claim that a Sobolev class has such representatives. For $T=0$ every term
vanishes.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderGreen`

**Lean:** `AnalysisBase.Sobolev.CylinderGreen.green`, in `AnalysisBase.Sobolev.CylinderGreen`

```lean
AnalysisBase.Sobolev.CylinderGreen.green {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
  {u v du dv : ℝ × UnitAddTorus (Fin d) → ℝ}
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
  (huv :
    MeasureTheory.Integrable (fun z => u z * dv z)
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hvu :
    MeasureTheory.Integrable (fun z => du z * v z)
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hzero :
    MeasureTheory.Integrable (fun x => u (0, x) * v (0, x)) (AnalysisBase.Domains.torusMeasure d))
  (hterm :
    MeasureTheory.Integrable (fun x => u (T, x) * v (T, x)) (AnalysisBase.Domains.torusMeasure d)) :
  ∫ (z : ℝ × UnitAddTorus (Fin d)), u z * dv z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
    ∫ (x : UnitAddTorus (Fin d)), u (T, x) * v (T, x) ∂AnalysisBase.Domains.torusMeasure d -
        ∫ (x : UnitAddTorus (Fin d)), u (0, x) * v (0, x) ∂AnalysisBase.Domains.torusMeasure d -
      ∫ (z : ℝ × UnitAddTorus (Fin d)),
        du z * v z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T
```

**Proof record:** [[Cylinder-AC-Time-Green.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
