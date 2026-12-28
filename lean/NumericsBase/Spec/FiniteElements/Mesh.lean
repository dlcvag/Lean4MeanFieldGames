/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: periodic simplicial meshes on the unit cube

Definitions only. This file is part of the trusted specification layer.

Conforming periodic simplicial meshes of the closed unit cube `[0, 1]^d` in coordinate space
`Fin d → ℝ`, together with Euclidean cell diameters, global mesh size, and shape-regularity.

The definitions are the standard periodic simplicial mesh definitions, following the classical
simplicial mesh framework of Ern and Guermond, *Finite Elements I* (2021), Chapters 7, 8, and 11,
adapted to `[0, 1]^d` with periodic face matching expressed through integer lattice translates.

Coordinate space `Fin d → ℝ` carries Mathlib's supremum norm, so metric quantities of the mesh are
written explicitly with `euclideanNorm`.

## Main definitions

* `NumericsBase.FiniteElements.euclideanNorm`, `NumericsBase.FiniteElements.simplexHull` and
  `NumericsBase.FiniteElements.shift`.
* `NumericsBase.FiniteElements.Mesh`, with `Mesh.cell`, `Mesh.diam`, `Mesh.size` and
  `Mesh.IsShapeRegular`.
-/

set_option autoImplicit false

namespace NumericsBase.FiniteElements

noncomputable section

/-- The Euclidean norm `|p| = √(p · p)` on coordinate space `Fin d → ℝ`. This is distinct from
`‖p‖`, which on `Fin d → ℝ` is Mathlib's supremum norm. -/
def euclideanNorm {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  Real.sqrt (dotProduct p p)

/-- The closed `d`-simplex in `Fin d → ℝ` spanned by `d + 1` vertices. -/
abbrev simplexHull {d : ℕ} (v : Fin (d + 1) → Fin d → ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range v)

/-- Translation on `Fin d → ℝ` by an integer lattice vector `k : Fin d → ℤ`. -/
def shift {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) : Fin d → ℝ :=
  x + fun i => (k i : ℝ)

/-- A conforming periodic simplicial mesh of the closed unit cube `[0, 1]^d`. Each cell is the
convex hull of `d + 1` affinely independent vertices in `Fin d → ℝ`; the cells cover `[0, 1]^d`
with pairwise disjoint interiors, and the frontier intersection of any two distinct cells, or of a
cell and a nonzero integer translate of a cell, is the convex hull of a subset of the first cell's
vertices. -/
structure Mesh (d : ℕ) where
  /-- The number of simplicial cells in the mesh. -/
  card : ℕ
  /-- The `d + 1` vertices of each cell. -/
  vertex : Fin card → Fin (d + 1) → Fin d → ℝ
  /-- Each cell has affinely independent vertices, so it is a nondegenerate `d`-simplex. -/
  affineIndependent : ∀ i, AffineIndependent ℝ (vertex i)
  /-- The closed simplices cover the closed unit cube `[0, 1]^d`. -/
  cover : (⋃ i, simplexHull (vertex i)) = Set.Icc (0 : Fin d → ℝ) 1
  /-- Distinct cells have disjoint interiors. -/
  interior_disjoint : ∀ i j, i ≠ j →
    Disjoint (interior (simplexHull (vertex i))) (interior (simplexHull (vertex j)))
  /-- Periodic face-to-face conformity across interior interfaces and opposite cube faces. -/
  conforming : ∀ (i j : Fin card) (k : Fin d → ℤ), (i ≠ j ∨ k ≠ 0) →
    ∃ S : Set (Fin (d + 1)),
      frontier (simplexHull (vertex i)) ∩ frontier (shift k '' simplexHull (vertex j))
        = convexHull ℝ (vertex i '' S)

/-- The `i`-th closed simplicial cell `K_i` of the mesh `T`. -/
def Mesh.cell {d : ℕ} (T : Mesh d) (i : Fin T.card) : Set (Fin d → ℝ) :=
  simplexHull (T.vertex i)

/-- The Euclidean diameter `h_K` of the `i`-th cell, defined as the maximum Euclidean distance
between two of its vertices. -/
def Mesh.diam {d : ℕ} (T : Mesh d) (i : Fin T.card) : ℝ :=
  ⨆ ab : Fin (d + 1) × Fin (d + 1), euclideanNorm (T.vertex i ab.1 - T.vertex i ab.2)

/-- The global mesh size `h = sup_i h_{K_i}`. -/
def Mesh.size {d : ℕ} (T : Mesh d) : ℝ :=
  ⨆ i, T.diam i

/-- Shape-regularity with parameter `δ`: the parameter is positive, and every cell `K_i`
contains a closed Euclidean ball of radius `T.diam i / δ`. -/
def Mesh.IsShapeRegular {d : ℕ} (T : Mesh d) (δ : ℝ) : Prop :=
  0 < δ ∧
    ∀ i, ∃ c : Fin d → ℝ, ∀ y : Fin d → ℝ, euclideanNorm (y - c) ≤ T.diam i / δ → y ∈ T.cell i

end

end NumericsBase.FiniteElements
