---
type: "definition"
title: "Mesh Shape Regularity"
summary: "Shape-regularity of one periodic simplicial mesh of [0, 1]^d with parameter delta > 0: every cell contains a closed Euclidean ball of radius diam / delta."
tags: ["analysis", "finite-elements", "meshes", "definition"]
aliases: ["Shape-Regular Mesh"]
lean: ["NumericsBase.FiniteElements.Mesh.IsShapeRegular"]
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

A [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates) is shape-regular with parameter $\delta \in \mathbb{R}$ if $\delta > 0$ and for every cell index $i$, there exists a center $c \in \mathbb{R}^d$ such that every point $y \in \mathbb{R}^d$ whose [[Coordinate-Euclidean-Norm]] distance to $c$ is at most the [[Mesh-Cell-Diameter]] divided by $\delta$, i.e., $\lvert y - c \rvert \le h_{K_i} / \delta$, belongs to the [[Mesh-Cell]] $K_i$. That is, every cell contains a closed Euclidean ball of radius $h_{K_i} / \delta$. No mesh is shape-regular with a parameter $\delta \le 0$.

## Why it matters

Shape-regularity prevents cells from degenerating as $h \to 0$ and controls the conditioning of affine reference-element mappings in finite-element error estimates.

## Proof idea

Defined as `0 < δ ∧ ∀ i, ∃ c : Fin d → ℝ, ∀ y : Fin d → ℝ, euclideanNorm (y - c) ≤ T.diam i / δ → y ∈ T.cell i`.

## Fidelity

**Setting, narrower than the source's.** The definition applies only to the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices whose union is exactly $[0, 1]^d$, with pairwise disjoint interiors, conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) work with affine meshes of an arbitrary Lipschitz domain, $d \ge 1$ (Definitions 8.4 and 8.6, pp. 91–92), with no periodicity.

**What the source defines.** Ern and Guermond, Definition 11.2 (p. 124), call a *sequence* of affine meshes $(\mathcal{T}_h)_{h \in \mathcal{H}}$ shape-regular if there is $\sigma$ with $h_K / \rho_K \le \sigma$ for every cell $K$ of every mesh, where $\rho_K$ is the *diameter* of the largest ball inscribed in $K$ (p. 123). The project's definition differs in three ways.

- It is a property of one mesh with a given parameter. Uniformity over a sequence is expressed by fixing one $\delta$ before quantifying over the meshes, as the library does (for instance `exists_mem_P1W1p_eventually_norm_sub_lt` assumes `∀ k, (T k).IsShapeRegular δ`).
- It uses the *radius* of the inscribed ball. Since a cell is compact and contains the closed ball whenever it contains the open one, $T$ is shape-regular with parameter $\delta$ exactly when every cell satisfies $h_K / \rho_K \le \delta / 2$ in the source's notation. So the project's $\delta$ corresponds to $2\sigma$, not to $\sigma$.
- The definition itself requires $\delta > 0$, which the source's $\sigma$ satisfies since $h_K / \rho_K > 0$. Without it the ball condition would hold for every mesh when $\delta \le 0$, since the radius $h_{K_i} / \delta$ is then $0$ or negative. The positivity was added on 20 December 2026 (`docs/SPEC_CHANGES.md`), after the Codex audit of 28 November 2026 (`reviews/Mesh-Shape-Regularity.comparison.md`) objected that the definition was trivial for $\delta \le 0$.

Vacuity check: for $d \ge 1$ the radius $h_{K_i} / \delta$ is positive. The Kuhn meshes satisfy the definition with $\delta = 2(d + 1)^2$ (`kuhnMesh_isShapeRegular`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.FiniteElements.Mesh.IsShapeRegular`, in `NumericsBase.Spec.FiniteElements.Mesh`

```lean
NumericsBase.FiniteElements.Mesh.IsShapeRegular {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d)
  (δ : ℝ) : Prop
```

## Lean dependencies

- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
