---
type: "theorem"
title: "The cylinder quotient preserves Lp seminorms"
summary: "Lifting a cylinder function through the spatial quotient leaves its extended Lp seminorm unchanged."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_quotient_eLpNorm"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderTransport"
task: "CYLINDER-QUOTIENT-LP-SEMINORM"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$, let $E$ be a normed additive commutative group, and let $p\in[0,\infty]$. Let $q$ and $C=(0,1]^d$ be as in [[Torus-Measure]], and let $\lambda_T\otimes\lambda_C$ be the product of Lebesgue measure restricted to $(0,T)$ and Lebesgue measure restricted to $C$. If $f:\mathbb R\times\mathbb T^d\to E$ is almost everywhere strongly measurable for the [[Cylinder-Measure]] $\mu_{d,T}$, then the extended $L^p$ seminorms satisfy
$$
\|(t,x)\mapsto f(t,q(x))\|_{L^p(\lambda_T\otimes\lambda_C)}=\|f\|_{L^p(\mu_{d,T})}\in[0,\infty].
$$

## Why it matters

It lets estimates for cylinder $L^p$ spaces be proved on the Euclidean fundamental cylinder $(0,T)\times(0,1]^d$ and transported back, as needed for the integrability arguments for the regularized problem in Gomes–Üçer (2026).

## Proof idea

Mathlib's invariance of the extended $L^p$ seminorm under composition with a measure-preserving map, applied to [[Cylinder-Quotient-Measure-Preserving]].

## Fidelity

Source: Gomes–Üçer (2026), Problem `prob.mfg`, `main.tex` lines 204–205; the spaces of the regularized problem at lines 1452–1458; and the integrability argument after equation `defA`, lines 1472–1479. The paper does not state this transport separately. The statement uses the native seminorm `eLpNorm`, so $p=0$ is included with Mathlib's convention that the seminorm is zero, and the common value may be infinite; it asserts no integrability. The almost-everywhere strong measurability hypothesis is retained and $E$ need not be complete.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderTransport`

**Lean:** `AnalysisBase.Sobolev.cylinder_quotient_eLpNorm`, in `AnalysisBase.Sobolev.CylinderTransport`

```lean
AnalysisBase.Sobolev.cylinder_quotient_eLpNorm.{u_1} {d : ℕ} {T : ℝ} {E : Type u_1}
  [NormedAddCommGroup E] (p : ENNReal) (f : ℝ × UnitAddTorus (Fin d) → E)
  (hf : MeasureTheory.AEStronglyMeasurable f (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)) :
  MeasureTheory.eLpNorm (fun z => f (z.1, AnalysisBase.Domains.torusQuotient d z.2)) p
      ((MeasureTheory.volume.restrict (Set.Ioo 0 T)).prod
        (MeasureTheory.volume.restrict (AnalysisBase.Domains.euclideanCell d))) =
    MeasureTheory.eLpNorm f p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)
```

**Proof record:** [[Cylinder-Quotient-Lp-Seminorm.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
