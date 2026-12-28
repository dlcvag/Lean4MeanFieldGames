/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Spec.FiniteElements.Mesh

/-!
# Periodic simplicial meshes on the unit cube

Conforming periodic simplicial meshes of the closed unit cube `[0, 1]^d` in coordinate space
`Fin d → ℝ`, together with Euclidean cell diameters, global mesh size, and shape-regularity.

The definitions (`euclideanNorm`, `simplexHull`, `shift`, `Mesh`, `Mesh.cell`, `Mesh.diam`,
`Mesh.size` and `Mesh.IsShapeRegular`) are stated in `NumericsBase.Spec.FiniteElements.Mesh`,
which this module re-exports, so that they can be reviewed in the specification layer.
-/
