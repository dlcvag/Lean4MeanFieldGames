/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Coordinate boxes in `ℝⁿ`

Definitions used by the statement of the Brunn–Minkowski inequality for finite unions of boxes,
`AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion`. They involve no proof.

* `AnalysisBase.GeometricMeasure.CoordBox n`: a compact coordinate box `∏ᵢ [loᵢ, hiᵢ]` in
  `Fin n → ℝ` with every side of positive length.
* `CoordBox.set`, `CoordBox.int`, `CoordBox.vol`: the closed box, the open box and the volume.
* `AnalysisBase.GeometricMeasure.boxUnion`, `AnalysisBase.GeometricMeasure.totalVol`: the union of
  a list of boxes and the sum of their volumes.
-/

open Set

noncomputable section

namespace AnalysisBase.GeometricMeasure

/-- A nondegenerate compact coordinate box `∏ᵢ [loᵢ, hiᵢ]` in `ℝⁿ`, given by its corners. -/
structure CoordBox (n : ℕ) where
  /-- The lower corner. -/
  lo : Fin n → ℝ
  /-- The upper corner. -/
  hi : Fin n → ℝ
  /-- Every side has positive length. -/
  lt : ∀ i, lo i < hi i

namespace CoordBox

variable {n : ℕ}

/-- The closed box `∏ᵢ [loᵢ, hiᵢ]`. -/
def set (B : CoordBox n) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Icc (B.lo i) (B.hi i)

/-- The open box `∏ᵢ (loᵢ, hiᵢ)`, the interior of `B.set`. -/
def int (B : CoordBox n) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Ioo (B.lo i) (B.hi i)

/-- The volume `∏ᵢ (hiᵢ - loᵢ)` of a box, as a real number. -/
def vol (B : CoordBox n) : ℝ :=
  ∏ i : Fin n, (B.hi i - B.lo i)

end CoordBox

/-- The union of the closed boxes of a list. -/
def boxUnion {n : ℕ} (L : List (CoordBox n)) : Set (Fin n → ℝ) :=
  ⋃ B ∈ L, B.set

/-- The sum of the volumes of the boxes of a list. -/
def totalVol {n : ℕ} (L : List (CoordBox n)) : ℝ :=
  (L.map CoordBox.vol).sum

end AnalysisBase.GeometricMeasure
