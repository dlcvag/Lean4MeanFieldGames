/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPeriodicExt
import AnalysisBase.BoundedVariation.BoxBVLinear
import AnalysisBase.BoundedVariation.CylinderMeasureLimit

/-!
# The even periodic extension of a `HasBoxBV` function is anisotropic BV on the torus cylinder

The test functions of the periodic library are `C¹` on `ℝ × ℝᴺ` with integer periods in space.
For a cell `s ∈ rightSigns N` the *pull back* of such a test `φ` is the `C¹` function
`Ψₛ(t, y) = φ(t, (y ↦ cubeAffineInv (Φₛ y)))` of the box cylinder, and

* `φ.toCylinder ∘ Θₛ = Ψₛ`, `φ.timeDeriv ∘ Θₛ = ∂ₜΨₛ`,
* `∂ᵢΨₛ = (σᵢˢ / 2 (bᵢ - aᵢ)) · φ.spaceDeriv i ∘ Θₛ`.

The time Green identity of the box for `Ψₛ` (tests vanishing at both time faces) summed over the
cells is the time identity of `HasAnisotropicBV`. The space Green identity of the box, weighted by
the signs and summed, has on the right the lateral traces against `∑ₛ σᵢˢ Ψₛ`, which vanishes on
the faces `yᵢ = aᵢ`, `yᵢ = bᵢ` (`halfTest_eq_zero`): the lateral terms cancel.

Main result: `HasBoxBV.hasAnisotropicBV_ext`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.BoxFoldSobolev
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ}

/-! ### Pull back of a test along a cell -/

/-- The Euclidean point over `y` through the cell `s`. -/
def cellPt (a b : Fin N → ℝ) (s : Fin N → SignType) (y : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (cubeAffineInv a b (boxCellMap a b s y))

/-- The cell embedding of the cylinder into `ℝ × ℝᴺ`. -/
def cellEmb (a b : Fin N → ℝ) (s : Fin N → SignType) (z : ℝ × (Fin N → ℝ)) :
    ℝ × EuclideanSpace ℝ (Fin N) :=
  (z.1, cellPt a b s z.2)

/-- The pull back of a function on `ℝ × ℝᴺ` along the cell embedding. -/
def testPull (a b : Fin N → ℝ) (s : Fin N → SignType)
    (φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (z : ℝ × (Fin N → ℝ)) : ℝ :=
  φ (cellEmb a b s z)

theorem contDiff_cellPt (s : Fin N → SignType) : ContDiff ℝ ∞ (cellPt a b s) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_cubeAffineInv.comp (contDiff_boxCellMap s))

theorem contDiff_cellEmb (s : Fin N → SignType) : ContDiff ℝ ∞ (cellEmb a b s) :=
  contDiff_fst.prodMk ((contDiff_cellPt s).comp contDiff_snd)

theorem contDiff_testPull {φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (s : Fin N → SignType) : ContDiff ℝ 1 (testPull a b s φ) :=
  hφ.comp ((contDiff_cellEmb s).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))

/-- The derivative of a real function along a line, at the base point. -/
theorem hasDerivAt_line_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

/-- Directional derivative of a pull back, when the cell embedding is affine along the line. -/
theorem fderiv_testPull_eq {φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (s : Fin N → SignType) (z v : ℝ × (Fin N → ℝ)) (w : ℝ × EuclideanSpace ℝ (Fin N))
    (hE : ∀ r : ℝ, cellEmb a b s (z + r • v) = cellEmb a b s z + r • w) :
    fderiv ℝ (testPull a b s φ) z v = fderiv ℝ φ (cellEmb a b s z) w := by
  have h1 := hasDerivAt_line_gen ((contDiff_testPull (a := a) (b := b) hφ s).differentiable
    one_ne_zero z) v
  have h2 := hasDerivAt_line_gen (hφ.differentiable one_ne_zero (cellEmb a b s z)) w
  have : (fun r : ℝ => testPull a b s φ (z + r • v)) =
      fun r => φ (cellEmb a b s z + r • w) := by
    funext r; simp only [testPull, hE r]
  rw [this] at h1
  exact h1.unique h2

theorem fderiv_testPull_time {φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (s : Fin N → SignType) (z : ℝ × (Fin N → ℝ)) :
    fderiv ℝ (testPull a b s φ) z (1, 0) = fderiv ℝ φ (cellEmb a b s z) (1, 0) := by
  refine fderiv_testPull_eq hφ s z _ _ fun r => ?_
  refine Prod.ext ?_ ?_ <;> simp [cellEmb]

theorem cubeAffineInv_add_smul_single (hlt : ∀ i, a i < b i) (x : Fin N → ℝ) (c : ℝ) (j : Fin N) :
    cubeAffineInv a b (x + c • Pi.single j 1) =
      cubeAffineInv a b x + (c / (2 * (b j - a j))) • Pi.single j 1 := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [cubeAffineInv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  · simp [cubeAffineInv, hk]

theorem fderiv_testPull_space (hlt : ∀ i, a i < b i) {φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (s : Fin N → SignType) (z : ℝ × (Fin N → ℝ)) (j : Fin N) :
    fderiv ℝ (testPull a b s φ) z (0, Pi.single j 1) =
      (boxCellSign s j / (2 * (b j - a j))) *
        fderiv ℝ φ (cellEmb a b s z) (0, EuclideanSpace.single j 1) := by
  have h := fderiv_testPull_eq (a := a) (b := b) hφ s z (0, Pi.single j 1)
    ((0 : ℝ), (boxCellSign s j / (2 * (b j - a j))) • EuclideanSpace.single j (1 : ℝ)) (fun r => by
      refine Prod.ext (by simp [cellEmb]) ?_
      simp only [cellEmb, cellPt, Prod.snd_add, Prod.smul_snd, Prod.smul_mk, smul_zero]
      rw [boxCellMap_add_smul_single, cubeAffineInv_add_smul_single hlt, smul_smul]
      ext k
      by_cases hk : k = j
      · subst hk; simp [EuclideanSpace.single, PiLp.single_apply]; ring
      · simp [EuclideanSpace.single, PiLp.single_apply, hk])
  rw [h]
  have : ((0 : ℝ), (boxCellSign s j / (2 * (b j - a j))) • EuclideanSpace.single j (1 : ℝ)) =
      (boxCellSign s j / (2 * (b j - a j))) • ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) := by
    simp
  rw [this, map_smul, smul_eq_mul]

/-! ### The test, its derivatives and the extension on a cell -/

theorem toCylinder_cell (φ : C1PeriodicTest N) (s : Fin N → SignType) (z : ℝ × (Fin N → ℝ)) :
    φ.toCylinder (boxCylCellQuot a b s z) = testPull a b s φ z :=
  φ.toCylinder_lift z.1 (cellPt a b s z.2)

theorem timeDeriv_cell (φ : C1PeriodicTest N) (s : Fin N → SignType) (z : ℝ × (Fin N → ℝ)) :
    φ.timeDeriv (boxCylCellQuot a b s z) = fderiv ℝ (testPull a b s φ) z (1, 0) := by
  rw [fderiv_testPull_time φ.contDiff]
  exact φ.timeDeriv_lift z.1 (cellPt a b s z.2)

theorem spaceDeriv_cell (φ : C1PeriodicTest N) (s : Fin N → SignType) (z : ℝ × (Fin N → ℝ))
    (j : Fin N) :
    φ.spaceDeriv j (boxCylCellQuot a b s z) =
      fderiv ℝ φ (cellEmb a b s z) (0, EuclideanSpace.single j 1) :=
  φ.spaceDeriv_lift z.1 (cellPt a b s z.2) j

/-- The space derivative of a test on a cell, in terms of the derivative of the pull back. -/
theorem spaceDeriv_cell_eq (hlt : ∀ i, a i < b i) (φ : C1PeriodicTest N)
    (s : Fin N → SignType) (z : ℝ × (Fin N → ℝ)) (j : Fin N) :
    φ.spaceDeriv j (boxCylCellQuot a b s z) =
      2 * (b j - a j) * (boxCellSign s j *
        fderiv ℝ (testPull a b s φ) z (0, Pi.single j 1)) := by
  rw [spaceDeriv_cell, fderiv_testPull_space hlt φ.contDiff]
  have hP : 2 * (b j - a j) ≠ 0 := by linarith [hlt j]
  have h2 := boxCellSign_mul_self s j
  calc _ = (boxCellSign s j * boxCellSign s j) * ((2 * (b j - a j)) / (2 * (b j - a j))) *
        fderiv ℝ φ (cellEmb a b s z) (0, EuclideanSpace.single j 1) := by
        rw [h2, div_self hP]; ring
    _ = _ := by ring

end

end AnalysisBase.BoundedVariation
