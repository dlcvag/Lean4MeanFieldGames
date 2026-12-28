---
type: "theorem"
title: "Time integrals of cylinder Lp functions are spatially Lp"
summary: "For a, b in [0, T], the time integral over [a, b] of a cylinder Lp function lies in Lp of the torus."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderRepresentative.memLp_intervalSlice"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderRepresentative"
task: "CYLINDER-TIME-INTEGRAL-SLICE-IN-LP"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
review: "agent"
---

## Statement

Let $1\le p\le\infty$, $a,b\in[0,T]$ and $g\in L^p(\mu_{d,T})$ on the
[[Cylinder-Measure|cylinder]]. Then $x\mapsto\int_a^b g(s,x)\,ds$ belongs to $L^p(\mathbb T^d)$ for the
[[Torus-Measure|normalized torus measure]]:
it is almost-everywhere strongly measurable and has finite $L^p$ norm.

## Why it matters

It lets the time integral be taken as an $L^p(\mathbb T^d)$ class, which is how increments of
continuous time representatives and slice traces are expressed.

## Proof idea

Measurability follows from measurability of parametric integrals of a jointly measurable
function. Finiteness follows from [[Cylinder-Time-Integral-Slice-Bound]].

## Fidelity

A project integrability consequence of the Hölder–Tonelli estimate, adapting Brezis, Theorem
8.2 and Remark 5, printed p. 204, and Lemmas 8.1–8.2, printed pp. 204–205. Membership includes
measurability as well as finiteness. The orientation $a>b$ is allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderRepresentative`

**Lean:** `AnalysisBase.Sobolev.CylinderRepresentative.memLp_intervalSlice`, in `AnalysisBase.Sobolev.CylinderRepresentative`

```lean
AnalysisBase.Sobolev.CylinderRepresentative.memLp_intervalSlice {d : ℕ} {T a b : ℝ} {p : ENNReal}
  [Fact (1 ≤ p)] (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) {g : ℝ × UnitAddTorus (Fin d) → ℝ}
  (hg : MeasureTheory.MemLp g p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)) :
  MeasureTheory.MemLp (fun x => ∫ (s : ℝ) in a..b, g (s, x)) p (AnalysisBase.Domains.torusMeasure d)
```

**Proof record:** [[Cylinder-Time-Integral-Slice-In-Lp.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
