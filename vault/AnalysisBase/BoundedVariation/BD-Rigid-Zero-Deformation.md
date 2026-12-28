---
type: "theorem"
title: "Rigid displacements have zero deformation"
summary: "A rigid displacement has zero total deformation on every set."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.deformationVariation_rigid"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationBasic"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$ and let $r$ be a rigid displacement, in the sense of [[Rigid-Displacement]]. Then $\lvert\varepsilon(r)\rvert(\Omega)=0$, in the sense of [[Bounded-Deformation]].

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

It is the easy half of the description of the kernel of $\varepsilon$; the converse is [[BD-Kernel-Rigid-Displacements]].

## Proof idea

Write $r(x)=a+Bx$. Integration by parts gives $\int u_i\partial_j\Phi_{ij}=-B_{ij}\int\Phi_{ij}$, and $\sum_{ij}B_{ij}\Phi_{ij}=0$ because $B$ is skew and $\Phi$ symmetric.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. States in (2.10)--(2.11), p. 17, that the kernel of $\varepsilon$ is the set of rigid motions, calling it known and giving no proof. This note is the easy inclusion, that a rigid motion has $\varepsilon(u)=0$, in the form $\lvert\varepsilon(u)\rvert(\Omega)=0$ for every $\Omega$. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. No openness or integrability is needed: the pairing integrands are continuous with compact support whatever $\Omega$ is.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationBasic`

**Lean:** `AnalysisBase.BoundedVariation.deformationVariation_rigid`, in `AnalysisBase.BoundedVariation.DeformationBasic`

```lean
AnalysisBase.BoundedVariation.deformationVariation_rigid {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)}
  {r : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  (hr : AnalysisBase.BoundedVariation.IsRigidMotion r) :
  AnalysisBase.BoundedVariation.deformationVariation Ω r = 0
```

**Proof record:** [[BD-Rigid-Zero-Deformation.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
- [[Rigid-Displacement]]
<!-- generated:end -->
