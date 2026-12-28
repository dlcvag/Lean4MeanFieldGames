---
type: "theorem"
title: "The kernel of the symmetric gradient"
summary: "On a connected open set, an integrable field with zero total deformation is almost everywhere a rigid displacement."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.eq_rigid_of_deformationVariation_eq_zero"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationStructure"
task: "BD-KERNEL-RIGID"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$ be open and connected, and let $u\in L^1(\Omega;\mathbb R^d)$ with $\lvert\varepsilon(u)\rvert(\Omega)=0$, in the sense of [[Bounded-Deformation]]. Then there is a rigid displacement $r$, in the sense of [[Rigid-Displacement]], with $u=r$ almost everywhere on $\Omega$.

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

With [[BD-Rigid-Zero-Deformation]] it identifies the kernel of $\varepsilon$, which is what the Poincare--Korn inequality [[BD-Poincare-Korn]] quotients by.

## Proof idea

In distributions, $\partial_j\partial_ku_i=\partial_j\varepsilon_{ik}+\partial_k\varepsilon_{ij}-\partial_i\varepsilon_{jk}=0$. So every second distributional derivative of each $u_i$ vanishes, and on a connected open set $u_i$ is almost everywhere affine. Then $\varepsilon(u)=0$ makes the linear part skew. The step from vanishing distributional derivatives to an affine function needs mollification or the corresponding Sobolev result.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Says in (2.10)--(2.11), p. 17, that the kernel of $\varepsilon$ on $\mathcal D'(\Omega)^N$ 'is known to be' the set of rigid motions, with no proof and no connectedness assumption. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. Connectedness is needed: on two disjoint balls, different rigid displacements on each give zero deformation. The hypothesis is the owner's ruling R21 in `pending_decisions.md` (10 December 2026), logged in `docs/SPEC_CHANGES.md`: the paper's sentence is read as being about connected $\Omega$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationStructure`

**Lean:** `AnalysisBase.BoundedVariation.eq_rigid_of_deformationVariation_eq_zero`, in `AnalysisBase.BoundedVariation.DeformationStructure`

```lean
AnalysisBase.BoundedVariation.eq_rigid_of_deformationVariation_eq_zero {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
  {u : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  (hu : MeasureTheory.Integrable u (MeasureTheory.volume.restrict Ω))
  (h0 : AnalysisBase.BoundedVariation.deformationVariation Ω u = 0) :
  ∃ r, AnalysisBase.BoundedVariation.IsRigidMotion r ∧ u =ᵐ[MeasureTheory.volume.restrict Ω] r
```

**Proof record:** [[BD-Kernel-Rigid-Displacements.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
- [[Rigid-Displacement]]
<!-- generated:end -->
