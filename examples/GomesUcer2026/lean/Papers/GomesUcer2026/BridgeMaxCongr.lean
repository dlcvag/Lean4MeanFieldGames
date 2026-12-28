/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinder
import Papers.GomesUcer2026.Spec.Definitions

/-!
# Representatives: what the challenge's classes do not see

The challenge's functions `u`, `m` are bare functions on `ℝ × ℝ^d`; only their values on the cell
count. This file records the two ways in which this is used by the bridge
(`docs/proposals/GU-BRIDGE-4.md`, Section 3):

* `u` enters `IsBVCylinder`, `IsMFGSolution` and `IsRegularMFGPair` only through integrals over
  the cylinder, so these are invariant under `u =ᵐ u'` (`isBVCylinder_congr_ae`,
  `isMFGSolution_congr_u`);
* `m` enters `SolutionRegularity` through its values at points of `ℝ × [0,1)^d` (the shifted
  points have their second coordinate in `[0,1)^d`) and on the cell, so
  `SolutionRegularity` is invariant under changing `m` outside `ℝ × [0,1)^d`
  (`solutionRegularity_congr_m`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-- Two functions equal on `ℝ × [0,1)^d` are equal almost everywhere on the cylinder. -/
theorem ae_eq_of_eq_on_slab {T : ℝ} {f g : STField d} (h : ∀ z : SpaceTime d, z.2 ∈ UnitCube d →
    f z = g z) : f =ᵐ[cylMeasure T d] g := by
  have hS : MeasurableSet (cylinder T d) := measurableSet_Ioo.prod (measurableSet_cubeIco d)
  filter_upwards [ae_restrict_mem hS] with z hz
  exact h z hz.2

/-- `cylSecIco (cylQ z) = z` for `z` in the slab `ℝ × [0,1)^d`. -/
theorem cylSecIco_cylQ_of_snd_mem {z : ℝ × (Fin d → ℝ)} (hz : z.2 ∈ cubeIco d) :
    cylSecIco d (cylQ d z) = z := by
  simp [cylQ_apply, cylSecIco_apply, cubeSecIco_cubeQ_of_mem hz]

/-- **`IsBVCylinder` does not depend on the representative of `u`.** -/
theorem isBVCylinder_congr_ae {T : ℝ} {u u' : STField d} {Du : STGradient d}
    {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d} (h : IsBVCylinder T u Du ν u0 uEnd)
    (hu : u =ᵐ[cylMeasure T d] u') : IsBVCylinder T u' Du ν u0 uEnd := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1.congr hu, h2, fun φ i => ?_, h4, h5, h6, fun φ => ?_⟩
  · rw [h3 φ i]
    congr 1
    exact integral_congr_ae (hu.mono fun z hz => by simp only [hz])
  · refine (integral_congr_ae (hu.mono fun z hz => ?_)).symm.trans (h7 φ)
    simp only [hz]

/-- **`IsMFGSolution` does not depend on the representative of `u`**: `u` occurs only in
`value_bv`. -/
theorem isMFGSolution_congr_u {T : ℝ} {H : SpaceTime d → Point d → ℝ → ℝ}
    {DpH : SpaceTime d → Point d → ℝ → Point d} {m₀ uT : Field d} {m u u' : STField d}
    {Du : STGradient d} {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d}
    (h : IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd) (hu : u =ᵐ[cylMeasure T d] u') :
    IsMFGSolution T H DpH m₀ uT m u' Du ν u0 uEnd :=
  { h with value_bv := isBVCylinder_congr_ae h.value_bv hu }

/-- **`SolutionRegularity` depends on `m` only through its values on `ℝ × [0,1)^d`.** -/
theorem solutionRegularity_congr_m {T α β : ℝ} {m m' : STField d} {Du : STGradient d}
    {ν : SignedMeasure (SpaceTime d)} (h : SolutionRegularity T α β m Du ν)
    (hm : ∀ z : SpaceTime d, z.2 ∈ UnitCube d → m z = m' z) :
    SolutionRegularity T α β m' Du ν := by
  obtain ⟨h1, h2, h3, h4, K, hK⟩ := h
  refine ⟨h1.ae_eq (ae_eq_of_eq_on_slab hm), h2, h3, h4, K, ?_⟩
  have hfun : shiftedEnergy α m' Du = shiftedEnergy α m Du := by
    funext s y z
    have hy : (fun i => Int.fract (z.2 i - y i)) ∈ UnitCube d := by
      intro i _
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    simp only [shiftedEnergy, ← hm (z.1 - s, fun i => Int.fract (z.2 i - y i)) hy]
  rw [hfun]
  exact hK

end

end Papers.GomesUcer2026
