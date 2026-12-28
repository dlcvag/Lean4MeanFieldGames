---
type: "theorem"
title: "Fields of bounded variation have bounded deformation"
summary: "An integrable field whose components are BV belongs to BD."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.memBD_of_memBV"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationBasic"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$ and $u\in L^1(\Omega;\mathbb R^d)$ with $u_i\in BV(\Omega)$ for every $i$, in the sense of [[Bounded-Variation]]. Then $u\in BD(\Omega)$, in the sense of [[Bounded-Deformation]].

## Why it matters

It is the inclusion $BV(\Omega;\mathbb R^d)\subseteq BD(\Omega)$, strict for $d\ge2$.

## Proof idea

By [[BD-Variation-Bounded-By-Component-Variations]].

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Introduces $BD(\Omega)$ on p. 8 as a space larger than $BV^N$, the vector fields whose first derivatives are all measures, and states the inclusion in words only, with no proof. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. The integrability of $u$ as a vector field is a hypothesis; it follows from that of the components, but is stated to keep the statement short.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationBasic`

**Lean:** `AnalysisBase.BoundedVariation.memBD_of_memBV`, in `AnalysisBase.BoundedVariation.DeformationBasic`

```lean
AnalysisBase.BoundedVariation.memBD_of_memBV {d : ℕ} {Ω : Set (AnalysisBase.BoundedVariation.E d)}
  {u : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  (hu : MeasureTheory.Integrable u (MeasureTheory.volume.restrict Ω))
  (hbv : ∀ (i : Fin d), AnalysisBase.BoundedVariation.MemBV Ω fun x => (u x).ofLp i) :
  AnalysisBase.BoundedVariation.MemBD Ω u
```

**Proof record:** [[BD-Contains-BV.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
