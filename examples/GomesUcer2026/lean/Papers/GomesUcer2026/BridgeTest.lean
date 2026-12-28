/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinder
import AnalysisBase.Sobolev.Cylinder
import Papers.GomesUcer2026.Spec.Definitions

/-!
# Test functions: the challenge's `TestFunction` against the library's `C1PeriodicTest`

A challenge test function is a `C¹` function on `ℝ × (Fin d → ℝ)` periodic in space. Composed
with `WithLp.ofLp` on the space factor it is a library `C1PeriodicTest` (`chalTest`), with the
same values on the cylinder (`chalTest_toCylinder`) and the same time and spatial derivatives
(`chalTest_timeDeriv`, `chalTest_spaceDeriv`). Periodicity is what makes the values and
derivatives independent of the choice of section. Piece D2/D4 of `docs/proposals/GU-BRIDGE.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder

variable {d : ℕ}

/-- Two points of coordinate space with the same image in the torus differ by an integer
vector. -/
theorem exists_int_of_cubeQ_eq {x y : Fin d → ℝ} (h : cubeQ d x = cubeQ d y) :
    ∃ k : Fin d → ℤ, y = x + fun i => (k i : ℝ) := by
  have hk : ∀ i : Fin d, ∃ k : ℤ, (k : ℝ) = y i - x i := by
    intro i
    have hi : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact (congrFun h i).symm
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
  choose k hk using hk
  refine ⟨k, ?_⟩
  funext i
  simp only [Pi.add_apply]
  linarith [hk i]

/-- A function of `(t,x)` periodic in `x` takes equal values at points with the same image in
the torus. -/
theorem periodic_eq_of_cubeQ_eq {X : Type*} {φ : ℝ × (Fin d → ℝ) → X}
    (hφ : IsPeriodicInSpace φ) (t : ℝ) {x y : Fin d → ℝ} (h : cubeQ d x = cubeQ d y) :
    φ (t, y) = φ (t, x) := by
  obtain ⟨k, hk⟩ := exists_int_of_cubeQ_eq h
  rw [hk]
  exact hφ k t x

/-- The coordinate change `EuclideanSpace → Fin d → ℝ` as a continuous linear equivalence. -/
def eqCube (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

/-- The coordinate change `ℝ × EuclideanSpace → ℝ × (Fin d → ℝ)`. -/
def isoCube (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (ℝ × (Fin d → ℝ)) :=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) (eqCube d)

theorem isoCube_apply (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    isoCube d p = (p.1, WithLp.ofLp p.2) := rfl

/-- The challenge's test function as a library test function. -/
def chalTest (φ : TestFunction d) : C1PeriodicTest d where
  toFun := fun p => φ.toFun (p.1, WithLp.ofLp p.2)
  contDiff := φ.contDiff.comp (isoCube d).contDiff
  periodic := fun t => (periodic_pi_iff fun y => φ.toFun (t, y)).2 fun k x => φ.periodic k t x

theorem chalTest_apply (φ : TestFunction d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chalTest φ (t, x) = φ.toFun (t, WithLp.ofLp x) := rfl

theorem cubeQ_ofLp_torusSection (d : ℕ) (x : UnitAddTorus (Fin d)) :
    cubeQ d (WithLp.ofLp (torusSection d x)) = x :=
  (cellEquiv d).symm_apply_apply x

/-- The values of `chalTest φ` on the cylinder are those of `φ` read through the section. -/
theorem chalTest_toCylinder (φ : TestFunction d) (w : ℝ × UnitAddTorus (Fin d)) :
    (chalTest φ).toCylinder w = φ.toFun (cylSecIco d w) := by
  change φ.toFun (w.1, WithLp.ofLp (torusSection d w.2)) = φ.toFun (w.1, cubeSecIco d w.2)
  exact periodic_eq_of_cubeQ_eq φ.periodic w.1
    (by rw [cubeQ_ofLp_torusSection, cubeQ_cubeSecIco])

/-- Periodic extension recovers the test function. -/
theorem chalTest_toCylinder_cylQ (φ : TestFunction d) (z : ℝ × (Fin d → ℝ)) :
    (chalTest φ).toCylinder (cylQ d z) = φ.toFun z := by
  rw [chalTest_toCylinder]
  refine periodic_eq_of_cubeQ_eq φ.periodic z.1 ?_
  exact (cubeQ_cubeSecIco d (cubeQ d z.2)).symm

/-- The derivative of a test function is periodic in space. -/
theorem fderiv_periodic (φ : TestFunction d) (t : ℝ) {x y : Fin d → ℝ}
    (h : cubeQ d x = cubeQ d y) : fderiv ℝ φ.toFun (t, y) = fderiv ℝ φ.toFun (t, x) := by
  obtain ⟨k, hk⟩ := exists_int_of_cubeQ_eq h
  have hfun : (fun p : ℝ × (Fin d → ℝ) => φ.toFun (p + (0, fun i => (k i : ℝ)))) = φ.toFun :=
    funext fun p => by
      rw [show p + (0, fun i => (k i : ℝ)) = (p.1, p.2 + fun i => (k i : ℝ)) from
        Prod.ext (add_zero _) rfl]
      exact φ.periodic k p.1 p.2
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := φ.toFun) (x := (t, x)) (0, fun i => (k i : ℝ))
  rw [hfun] at this
  rw [hk]
  rw [this]
  congr 1
  ext <;> simp

theorem fderiv_chalTest (φ : TestFunction d) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (chalTest φ).toFun p =
      (fderiv ℝ φ.toFun (isoCube d p)).comp
        (((isoCube d : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (ℝ × (Fin d → ℝ))) :
          (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × (Fin d → ℝ)))) :=
  (isoCube d).comp_right_fderiv (f := φ.toFun)

theorem chalTest_timeDeriv (φ : TestFunction d) (z : ℝ × UnitAddTorus (Fin d)) :
    (chalTest φ).timeDeriv z = φ.timeDeriv (cylSecIco d z) := by
  unfold C1PeriodicTest.timeDeriv TestFunction.timeDeriv
  rw [fderiv_chalTest]
  have h1 : isoCube d (cylinderSection d z) = (z.1, WithLp.ofLp (torusSection d z.2)) := rfl
  rw [h1]
  have h2 : fderiv ℝ φ.toFun (z.1, WithLp.ofLp (torusSection d z.2)) =
      fderiv ℝ φ.toFun (cylSecIco d z) := by
    rw [cylSecIco_apply]
    exact fderiv_periodic φ z.1 (by rw [cubeQ_ofLp_torusSection, cubeQ_cubeSecIco])
  rw [h2]
  rfl

theorem chalTest_spaceDeriv (φ : TestFunction d) (i : Fin d) (z : ℝ × UnitAddTorus (Fin d)) :
    (chalTest φ).spaceDeriv i z = φ.spaceGradient (cylSecIco d z) i := by
  unfold C1PeriodicTest.spaceDeriv TestFunction.spaceGradient
  rw [fderiv_chalTest]
  have h1 : isoCube d (cylinderSection d z) = (z.1, WithLp.ofLp (torusSection d z.2)) := rfl
  rw [h1]
  have h2 : fderiv ℝ φ.toFun (z.1, WithLp.ofLp (torusSection d z.2)) =
      fderiv ℝ φ.toFun (cylSecIco d z) := by
    rw [cylSecIco_apply]
    exact fderiv_periodic φ z.1 (by rw [cubeQ_ofLp_torusSection, cubeQ_cubeSecIco])
  rw [h2]
  simp [isoCube_apply]

theorem fderiv_cylSecIco_cylQ (φ : TestFunction d) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ φ.toFun (cylSecIco d (cylQ d z)) = fderiv ℝ φ.toFun z :=
  fderiv_periodic φ z.1 (x := z.2) (y := cubeSecIco d (cubeQ d z.2))
    (cubeQ_cubeSecIco d (cubeQ d z.2)).symm

theorem chalTest_timeDeriv_cylQ (φ : TestFunction d) (z : ℝ × (Fin d → ℝ)) :
    (chalTest φ).timeDeriv (cylQ d z) = φ.timeDeriv z := by
  rw [chalTest_timeDeriv]
  unfold TestFunction.timeDeriv
  rw [fderiv_cylSecIco_cylQ]

theorem chalTest_spaceDeriv_cylQ (φ : TestFunction d) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    (chalTest φ).spaceDeriv i (cylQ d z) = φ.spaceGradient z i := by
  rw [chalTest_spaceDeriv]
  unfold TestFunction.spaceGradient
  rw [fderiv_cylSecIco_cylQ]

end

end Papers.GomesUcer2026
