/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevPeriodic

/-!
# The periodic even extension rescaled to the unit cube

The affine map `cubeAffine a b z = a + 2 (b - a) z` (coordinatewise) sends the unit cube
`[0,1)^N` onto the fundamental domain `periodDomain a b`, multiplying volumes by
`periodVol a b = ∏ 2 (bᵢ - aᵢ)`. This file transfers integrals, `L^q` norms and membership
in `L^q` along it, and rescales the weak equation of `BoxSobolevPeriodic` to the unit cube: for
`φ₀` smooth with integer periods,

`∫_{[0,1)^N} 2(bᵢ-aᵢ) σᵢ (gᵢ ∘ fold ∘ T) φ₀ = - ∫_{[0,1)^N} (f ∘ fold ∘ T) ∂ᵢφ₀`,

which is the cube formulation of the weak derivative on the torus
(`Torus.hasWeakDeriv_cubeToTorus_iff`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.BoxSobolev AnalysisBase.Sobolev.BoxFoldSobolev

namespace AnalysisBase.Sobolev.BoxSobolevPeriodic

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ}

/-- The half-open unit cube `[0,1)^N`. -/
abbrev unitCube (N : ℕ) : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N => Set.Ico (0 : ℝ) 1

/-- The affine map from the unit cube to the fundamental domain:
`z ↦ a + 2 (b - a) z`, coordinatewise. -/
def cubeAffine (a b : Fin N → ℝ) (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i => a i + 2 * (b i - a i) * z i

/-- Its inverse. -/
def cubeAffineInv (a b : Fin N → ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => (x i - a i) / (2 * (b i - a i))

/-- The volume of the fundamental domain, `∏ 2 (bᵢ - aᵢ)`. -/
def periodVol (a b : Fin N → ℝ) : ℝ := ∏ i, 2 * (b i - a i)

theorem periodVol_pos (hlt : ∀ i, a i < b i) : 0 < periodVol a b :=
  Finset.prod_pos fun i _ => by linarith [hlt i]

theorem continuous_cubeAffine : Continuous (cubeAffine a b) := by
  unfold cubeAffine; fun_prop

theorem contDiff_cubeAffine : ContDiff ℝ ∞ (cubeAffine a b) :=
  contDiff_pi.2 fun k => by
    unfold cubeAffine
    exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin N => ℝ) k))

theorem contDiff_cubeAffineInv : ContDiff ℝ ∞ (cubeAffineInv a b) :=
  contDiff_pi.2 fun k => by
    unfold cubeAffineInv
    exact ((contDiff_apply ℝ (fun _ : Fin N => ℝ) k).sub contDiff_const).div_const _

theorem cubeAffineInv_cubeAffine (hlt : ∀ i, a i < b i) (z : Fin N → ℝ) :
    cubeAffineInv a b (cubeAffine a b z) = z := by
  funext i
  have : 2 * (b i - a i) ≠ 0 := by linarith [hlt i]
  have h2 : b i - a i ≠ 0 := by linarith [hlt i]
  simp only [cubeAffineInv, cubeAffine]
  field_simp
  ring

theorem injective_cubeAffine (hlt : ∀ i, a i < b i) : Function.Injective (cubeAffine a b) :=
  fun z z' h => by
    rw [← cubeAffineInv_cubeAffine hlt z, ← cubeAffineInv_cubeAffine hlt z', h]

theorem measurableEmbedding_cubeAffine (hlt : ∀ i, a i < b i) :
    MeasurableEmbedding (cubeAffine a b) :=
  continuous_cubeAffine.measurable.measurableEmbedding (injective_cubeAffine hlt)

/-- The linear part of `cubeAffine`. -/
def diagLin (a b : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  Matrix.toLin' (Matrix.diagonal fun i => 2 * (b i - a i))

theorem diagLin_apply (z : Fin N → ℝ) : diagLin a b z = fun i => 2 * (b i - a i) * z i := by
  funext i
  simp [diagLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

theorem det_diagLin : LinearMap.det (diagLin a b) = periodVol a b := by
  simp [diagLin, LinearMap.det_toLin', Matrix.det_diagonal, periodVol]

theorem map_cubeAffine_volume (hlt : ∀ i, a i < b i) :
    Measure.map (cubeAffine a b) volume = ENNReal.ofReal (periodVol a b)⁻¹ • volume := by
  have hd : LinearMap.det (diagLin a b) ≠ 0 := by
    rw [det_diagLin]; exact (periodVol_pos hlt).ne'
  have h1 := Real.map_linearMap_volume_pi_eq_smul_volume_pi hd
  have hc : cubeAffine a b = (fun x => a + x) ∘ (diagLin a b) := by
    funext z i
    simp [cubeAffine, diagLin_apply]
  have hm1 : Measurable (diagLin a b) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hm2 : Measurable (fun x : Fin N → ℝ => a + x) := measurable_const_add a
  rw [hc, ← Measure.map_map hm2 hm1, h1, Measure.map_smul, map_add_left_eq_self, det_diagLin,
    abs_of_pos (inv_pos.2 (periodVol_pos hlt))]
  exact hm2.aemeasurable

theorem cubeAffine_preimage_periodDomain (hlt : ∀ i, a i < b i) :
    cubeAffine a b ⁻¹' periodDomain a b = unitCube N := by
  ext z
  simp only [mem_preimage, periodDomain, Set.mem_univ_pi, mem_Ico, cubeAffine]
  refine forall_congr' fun i => ?_
  have hp : 0 < b i - a i := by linarith [hlt i]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hz
      push Not at hz
      nlinarith [mul_pos hp (neg_pos.2 hz)]
    · by_contra hz
      push Not at hz
      nlinarith [mul_nonneg hp.le (sub_nonneg.2 hz)]
  · rintro ⟨h1, h2⟩
    constructor
    · nlinarith [mul_nonneg hp.le h1]
    · nlinarith [mul_pos hp (sub_pos.2 h2)]

theorem map_cubeAffine_restrict (hlt : ∀ i, a i < b i) :
    Measure.map (cubeAffine a b) (volume.restrict (unitCube N)) =
      ENNReal.ofReal (periodVol a b)⁻¹ • volume.restrict (periodDomain a b) := by
  rw [← cubeAffine_preimage_periodDomain hlt,
    ← Measure.restrict_map continuous_cubeAffine.measurable measurableSet_periodDomain,
    map_cubeAffine_volume hlt, Measure.restrict_smul]

theorem restrict_periodDomain_eq_smul_map (hlt : ∀ i, a i < b i) :
    volume.restrict (periodDomain a b) =
      ENNReal.ofReal (periodVol a b) •
        Measure.map (cubeAffine a b) (volume.restrict (unitCube N)) := by
  rw [map_cubeAffine_restrict hlt, smul_smul, ← ENNReal.ofReal_mul (periodVol_pos hlt).le,
    mul_inv_cancel₀ (periodVol_pos hlt).ne', ENNReal.ofReal_one, one_smul]

/-- **Change of variables from the unit cube to the fundamental domain.** -/
theorem integral_cube_comp (hlt : ∀ i, a i < b i) (H : (Fin N → ℝ) → ℝ) :
    ∫ z in unitCube N, H (cubeAffine a b z) =
      (periodVol a b)⁻¹ * ∫ x in periodDomain a b, H x := by
  rw [← (measurableEmbedding_cubeAffine hlt).integral_map, map_cubeAffine_restrict hlt,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (periodVol_pos hlt).le)]
  rfl

/-- `L^q` norms along the rescaling: unit cube to fundamental domain. -/
theorem eLpNorm_cube_comp (hlt : ∀ i, a i < b i) (H : (Fin N → ℝ) → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun z => H (cubeAffine a b z)) q (volume.restrict (unitCube N)) =
      ENNReal.ofReal (periodVol a b)⁻¹ ^ (1 / q).toReal *
        eLpNorm H q (volume.restrict (periodDomain a b)) := by
  have h := (measurableEmbedding_cubeAffine hlt).eLpNorm_map_measure (g := H) (p := q)
    (μ := volume.restrict (unitCube N))
  rw [map_cubeAffine_restrict hlt, eLpNorm_smul_measure_of_ne_zero
    (by simpa using (periodVol_pos hlt))] at h
  exact h.symm

/-- `L^q` norms along the rescaling: fundamental domain to unit cube. -/
theorem eLpNorm_periodDomain_eq (hlt : ∀ i, a i < b i) (H : (Fin N → ℝ) → ℝ) (q : ℝ≥0∞) :
    eLpNorm H q (volume.restrict (periodDomain a b)) =
      ENNReal.ofReal (periodVol a b) ^ (1 / q).toReal *
        eLpNorm (fun z => H (cubeAffine a b z)) q (volume.restrict (unitCube N)) := by
  have h := (measurableEmbedding_cubeAffine hlt).eLpNorm_map_measure (g := H) (p := q)
    (μ := volume.restrict (unitCube N))
  rw [restrict_periodDomain_eq_smul_map hlt, eLpNorm_smul_measure_of_ne_zero
    (by simpa using (periodVol_pos hlt)), h]
  rfl

/-- Membership in `L^q` along the rescaling. -/
theorem memLp_cube_comp (hlt : ∀ i, a i < b i) {H : (Fin N → ℝ) → ℝ} {q : ℝ≥0∞}
    (hH : MemLp H q (volume.restrict (periodDomain a b))) :
    MemLp (fun z => H (cubeAffine a b z)) q (volume.restrict (unitCube N)) := by
  have h : MemLp H q (Measure.map (cubeAffine a b) (volume.restrict (unitCube N))) := by
    rw [map_cubeAffine_restrict hlt]
    exact hH.smul_measure (by simp)
  exact ((measurableEmbedding_cubeAffine hlt).memLp_map_measure_iff).1 h

/-! ### The chain rule for the rescaling and the weak equation on the unit cube -/

/-- The derivative of a function composed with the rescaling. -/
theorem fderiv_comp_cubeAffine_single {φ : (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (z : Fin N → ℝ) (i : Fin N) :
    fderiv ℝ (fun z => φ (cubeAffine a b z)) z (Pi.single i 1) =
      2 * (b i - a i) * fderiv ℝ φ (cubeAffine a b z) (Pi.single i 1) := by
  have hd : DifferentiableAt ℝ (fun z => φ (cubeAffine a b z)) z :=
    (hφ.comp contDiff_cubeAffine).differentiable (by simp) z
  have h1 := hasDerivAt_line hd (Pi.single i 1)
  have heq : (fun t : ℝ => φ (cubeAffine a b (z + t • Pi.single i 1))) = fun t =>
      (fun u : ℝ => φ (cubeAffine a b z + u • Pi.single i 1)) (2 * (b i - a i) * t) := by
    funext t
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [cubeAffine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    · simp [cubeAffine, hk]
  rw [heq] at h1
  have h2 : HasDerivAt (fun u : ℝ => φ (cubeAffine a b z + u • Pi.single i 1))
      (fderiv ℝ φ (cubeAffine a b z) (Pi.single i 1)) (2 * (b i - a i) * 0) := by
    rw [mul_zero]
    exact hasDerivAt_line (hφ.differentiable (by simp) _) _
  have h3 := h2.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (b i - a i)))
  have := h1.unique h3
  rw [this]; simp [mul_comm]

/-- A function on `ℝ^N`, smooth with integer periods, is the rescaling of a smooth function with
period `2 (bᵢ - aᵢ)` in the direction `eᵢ`. -/
theorem exists_rescaled_test (hlt : ∀ i, a i < b i) {φ₀ : (Fin N → ℝ) → ℝ}
    (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hper : ∀ (k : Fin N → ℤ) x, φ₀ (x + fun j => (k j : ℝ)) = φ₀ x) (i : Fin N) :
    ∃ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z, φ₀ z = φ (cubeAffine a b z)) ∧
      ∀ x, φ (x + (2 * (b i - a i)) • Pi.single i 1) = φ x := by
  refine ⟨fun x => φ₀ (cubeAffineInv a b x), hφ₀.comp contDiff_cubeAffineInv, fun z => ?_, ?_⟩
  · simp [cubeAffineInv_cubeAffine hlt]
  · intro x
    have hne : 2 * (b i - a i) ≠ 0 := by linarith [hlt i]
    have hne' : ∀ j, b j - a j ≠ 0 := fun j => by linarith [hlt j]
    have : cubeAffineInv a b (x + (2 * (b i - a i)) • Pi.single i 1) =
        cubeAffineInv a b x + fun j => (((Pi.single i 1 : Fin N → ℤ) j : ℤ) : ℝ) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [cubeAffineInv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one, Int.cast_one]
        have := hne' j
        field_simp
        ring
      · simp [cubeAffineInv, hj]
    simp only [this]
    exact hper _ _

/-- **The weak equation of the folded function on the unit cube**, for smooth test functions with
integer periods: the cube form of the weak derivative on the torus. -/
theorem weak_deriv_cube (hlt : ∀ i, a i < b i) {i : Fin N} {f g : (Fin N → ℝ) → ℝ}
    (h : HasBoxWeakDeriv a b i f g) {φ₀ : (Fin N → ℝ) → ℝ} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hper : ∀ (k : Fin N → ℤ) x, φ₀ (x + fun j => (k j : ℝ)) = φ₀ x) :
    ∫ z in unitCube N, (2 * (b i - a i) *
        (boxFoldSign a b (cubeAffine a b z) i * g (boxFold a b (cubeAffine a b z)))) * φ₀ z =
      -∫ z in unitCube N, f (boxFold a b (cubeAffine a b z)) *
        fderiv ℝ φ₀ z (Pi.single i 1) := by
  obtain ⟨φ, hφ, e0, hperφ⟩ := exists_rescaled_test hlt hφ₀ hper i
  have e0' : φ₀ = fun z => φ (cubeAffine a b z) := funext e0
  have hderiv : ∀ z, fderiv ℝ φ₀ z (Pi.single i 1) =
      2 * (b i - a i) * fderiv ℝ φ (cubeAffine a b z) (Pi.single i 1) := fun z => by
    rw [e0']; exact fderiv_comp_cubeAffine_single hφ z i
  have hL : ∫ z in unitCube N, (2 * (b i - a i) *
        (boxFoldSign a b (cubeAffine a b z) i * g (boxFold a b (cubeAffine a b z)))) * φ₀ z =
      (periodVol a b)⁻¹ * ∫ x in periodDomain a b, 2 * (b i - a i) *
        (boxFoldSign a b x i * g (boxFold a b x) * φ x) :=
    (integral_congr_ae (Eventually.of_forall fun z => by
      simp only [e0 z]; ring)).trans
      (integral_cube_comp hlt (fun x => 2 * (b i - a i) *
        (boxFoldSign a b x i * g (boxFold a b x) * φ x)))
  have hR : ∫ z in unitCube N, f (boxFold a b (cubeAffine a b z)) *
        fderiv ℝ φ₀ z (Pi.single i 1) =
      (periodVol a b)⁻¹ * ∫ x in periodDomain a b, 2 * (b i - a i) *
        (f (boxFold a b x) * fderiv ℝ φ x (Pi.single i 1)) :=
    (integral_congr_ae (Eventually.of_forall fun z => by
      simp only [hderiv z]; ring)).trans
      (integral_cube_comp hlt (fun x => 2 * (b i - a i) *
        (f (boxFold a b x) * fderiv ℝ φ x (Pi.single i 1))))
  rw [hL, hR, integral_const_mul, integral_const_mul,
    weak_deriv_periodDomain hlt h hφ hperφ]
  ring

end

end AnalysisBase.Sobolev.BoxSobolevPeriodic
