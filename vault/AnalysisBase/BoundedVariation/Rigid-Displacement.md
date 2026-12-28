---
type: "definition"
title: "Rigid displacement"
summary: "A vector field of the form a + Bx with B skew-adjoint."
tags: ["analysis", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.IsRigidMotion"]
sources: []
authored_by: ["claude"]
---
## Statement

A field $r:\mathbb R^d\to\mathbb R^d$ is a rigid displacement when there are $a\in\mathbb R^d$ and a linear map $B:\mathbb R^d\to\mathbb R^d$ with $\langle Bx,y\rangle=-\langle x,By\rangle$ for all $x,y$, such that $r(x)=a+Bx$ for every $x$.

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

Rigid displacements form the kernel of the symmetric gradient on a connected open set, so they appear in the Korn and Poincare inequalities for BD, which hold only modulo them.

## Behaviour

`isRigidMotion_const` proves that every constant field is a rigid displacement, and `deformationVariation_rigid` that every rigid displacement has zero total deformation, so the class is nonempty and nontrivial.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. By (2.10)--(2.11), p. 17, the distributions with $\varepsilon(u)=0$ form the set $\mathcal R$ of rigid motions $u(x)=a+bx$, with $a\in\mathbb R^N$ and $b$ an $N\times N$ skew-symmetric matrix. Here $b$ is a skew-adjoint linear map of Euclidean space, which is a skew-symmetric matrix in any orthonormal basis. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. Temam calls these the rigid displacements, the space $\mathcal R$ of fields $a+b\wedge x$ in dimension three; in dimension $d$ the wedge product is replaced by a skew-symmetric matrix, here a skew-adjoint linear map on Euclidean space. They are infinitesimal rigid motions, not isometries.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.BoundedVariation.IsRigidMotion`, in `AnalysisBase.Spec.BoundedVariation.Deformation`

```lean
AnalysisBase.BoundedVariation.IsRigidMotion {d : ℕ}
  (r : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d) : Prop
```

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
