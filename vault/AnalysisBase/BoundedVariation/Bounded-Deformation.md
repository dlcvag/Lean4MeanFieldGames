---
type: "definition"
title: "Bounded deformation on an open Euclidean set"
summary: "An integrable vector field has bounded deformation when its pairings with smooth symmetric unit tensor fields are uniformly bounded."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.MemBD", "AnalysisBase.BoundedVariation.deformationVariation", "AnalysisBase.BoundedVariation.bdNorm", "AnalysisBase.BoundedVariation.SymUnitTensorField", "AnalysisBase.BoundedVariation.SymUnitTensorField.mk", "AnalysisBase.BoundedVariation.SymUnitTensorField.val", "AnalysisBase.BoundedVariation.SymUnitTensorField.noConfusionType", "AnalysisBase.BoundedVariation.SymUnitTensorField.ctorIdx", "AnalysisBase.BoundedVariation.SymUnitTensorField.mk.inj", "AnalysisBase.BoundedVariation.SymUnitTensorField.mk.injEq", "AnalysisBase.BoundedVariation.SymUnitTensorField.mk.sizeOf_spec", "AnalysisBase.BoundedVariation.SymUnitTensorField.casesOn", "AnalysisBase.BoundedVariation.SymUnitTensorField.rec"]
task: "BD-DEFINITIONS"
sources: []
authored_by: ["claude"]
---
## Statement

Use the Euclidean space and coordinate derivatives $\partial_j$ of [[Bounded-Variation]]. Let $d\in\mathbb N$, let $E=\mathbb R^d$, and let $\Omega\subseteq E$ be open. A symmetric unit tensor field is a family $\Phi=(\Phi_{ij})_{i,j=1}^d$ of $C^\infty$ functions $E\to\mathbb R$, each with compact support contained in $\Omega$, with $\Phi_{ij}=\Phi_{ji}$ and
$$
\sum_{i,j=1}^d\Phi_{ij}(x)^2\le1\qquad\text{for every }x\in E.
$$
For a vector field $u:E\to E$ and a symmetric unit tensor field $\Phi$, write $P_\Phi(u)=\int_\Omega\sum_{i,j=1}^d u_i\,\partial_j\Phi_{ij}\,dx$ when this integrand is Lebesgue integrable on $\Omega$, and $P_\Phi(u)=0$ when it is not. The total deformation of $u$ is
$$
\lvert\varepsilon(u)\rvert(\Omega)=\sup_{\Phi}\max\{P_\Phi(u),\ 0\}\in[0,\infty].
$$
When $u\in L^1(\Omega;\mathbb R^d)$, every integrand is integrable, so the convention $P_\Phi(u)=0$ is never used for the fields of $BD(\Omega)$; it only makes $\lvert\varepsilon(u)\rvert(\Omega)$ defined for every $u$.
A field $u$ belongs to $BD(\Omega)$ when $u\in L^1(\Omega;\mathbb R^d)$ and $\lvert\varepsilon(u)\rvert(\Omega)<\infty$. Its BD norm is $\lVert u\rVert_{L^1(\Omega)}+\lvert\varepsilon(u)\rvert(\Omega)\in[0,\infty]$.

## Why it matters

$BD(\Omega)$ is the space of displacements in perfect plasticity: the symmetric gradient $\varepsilon(u)=(Du+Du^T)/2$ of a minimizer is a measure, while the full gradient need not be. It contains $W^{1,1}(\Omega;\mathbb R^d)$ and $BV(\Omega;\mathbb R^d)$ strictly.

## Behaviour

The constructor and projection declarations of `SymUnitTensorField` listed with this note are generated machinery; they make no separate mathematical claims.

`AnalysisBase.BoundedVariation.DeformationBasic` proves `deformationVariation_rigid`, that rigid displacements have zero total deformation, and `memBD_rigid_of_isBounded` with `isRigidMotion_const`: every constant field, in particular a nonzero one, is BD on every bounded set, such as the unit ball. So the definition admits nonzero fields on a nonempty bounded open set.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Definition 1.1, p. 9, defines $BD(\Omega)$, for $\Omega$ open and bounded with $C^1$ boundary (assumption (1.1)), as the $u\in L^1(\Omega)^N$ with $\alpha\cdot\operatorname{grad}(\alpha\cdot u)\in M_1(\Omega)$ for every $\alpha\in\mathbb R^N$, shows on the same page that this holds exactly when every $\varepsilon_{ij}(u)=\tfrac12(\partial_ju_i+\partial_iu_j)$ of (1.2) is a bounded measure, and gives it the norm (1.4), $\lVert u\rVert_{L^1}+\sum_{i,j}\lVert\varepsilon_{ij}(u)\rVert_{M_1(\Omega)}$. The definition here assumes nothing of $\Omega$; the results that need boundedness or a regular boundary assume it. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. The total deformation here is the total variation of the matrix measure $\varepsilon(u)$ for the Frobenius norm on symmetric matrices, while (1.4) sums the variations of the entries; the two are within factors depending only on $d$, so they define the same space with equivalent norms. Since $\Phi$ is symmetric, $\sum_{ij}u_i\partial_j\Phi_{ij}=\sum_{ij}\tfrac12(u_i\partial_j\Phi_{ij}+u_j\partial_i\Phi_{ij})$, so only the symmetric gradient is tested.

Tests are $C^\infty$, as in the distributional definition and in the weak derivatives of the Sobolev chapter, rather than the $C^1$ tests of [[Bounded-Variation]]. As there, `ENNReal.ofReal` truncates each pairing at zero, which doesn't change the supremum because the test class is closed under negation and contains zero. Each pairing's integrand is integrable when $u\in L^1(\Omega)$, since the tests are bounded with compact support; for other $u$ a pairing with a nonintegrable integrand is $0$, the value of Lean's `integral` there, as the Statement says. No integrability is inferred from a displayed value. Functions are ambient representatives, ignored outside $\Omega$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.BoundedVariation.MemBD`, in `AnalysisBase.Spec.BoundedVariation.Deformation`

```lean
AnalysisBase.BoundedVariation.MemBD {d : ℕ} (Ω : Set (AnalysisBase.BoundedVariation.E d))
  (u : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d) : Prop
```

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
