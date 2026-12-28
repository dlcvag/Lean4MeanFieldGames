/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPeriodicGreen

/-!
# The even periodic extension of a `HasBoxBV` function: `HasAnisotropicBV`

* `HasBoxBV.ext_time`: the time identity of the extension, for periodic `C¹` tests vanishing at
  both time faces (the sum over the cells of the box time identity).
* `HasBoxBV.ext_space`: the weak spatial derivative of the extension is `boxExtGrad`; the lateral
  terms cancel (`lateral_cancel`).
* `HasBoxBV.hasAnisotropicBV_ext`: **the even periodic extension of a `HasBoxBV` function has the
  anisotropic BV structure of the periodic-cylinder library**, with value `boxExt a b u`,
  gradient `boxExtGrad a b g`, time measure `boxExtSigned a b τ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.BoxFoldSobolev
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 uEnd : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ}

theorem measurable_boxFoldSign : Measurable (boxFoldSign a b) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold boxFoldSign foldSign1D
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (measurable_pi_apply i) measurable_const).union
    (measurableSet_lt measurable_const (measurable_pi_apply i))

theorem abs_boxFoldSign_le (x : Fin N → ℝ) (i : Fin N) : ‖boxFoldSign a b x i‖ ≤ 1 := by
  unfold boxFoldSign foldSign1D
  split_ifs <;> simp

theorem ae_mem_cell {T : ℝ} (P : ℝ × (Fin N → ℝ) → Prop)
    (hP : ∀ z, z ∈ boxCylinder a b T → P z) : ∀ᵐ z ∂boxCylinderMeasure a b T, P z := by
  filter_upwards [ae_restrict_mem (measurableSet_boxCylinder a b T)] with z hz using hP z hz

/-! ### The extended gradient is integrable -/

theorem integrable_boxExtGrad_apply (hlt : ∀ i, a i < b i)
    (hg : ∀ i, Integrable (fun z => g z i) (boxCylinderMeasure a b T)) (i : Fin N) :
    Integrable (fun z => boxExtGrad a b g z i) (cylinderMeasure N T) := by
  have h1 := integrable_boxExt hlt (hg i)
  have hs : Measurable fun z : ℝ × UnitAddTorus (Fin N) =>
      boxFoldSign a b (cubeAffine a b (cubeSecIco N z.2)) i :=
    (measurable_pi_apply i).comp (measurable_boxFoldSign.comp (continuous_cubeAffine.measurable.comp
      ((measurableEmbedding_cubeSecIco N).measurable.comp measurable_snd)))
  have h2 := (h1.mul_bdd (c := 1) hs.aestronglyMeasurable
    (Eventually.of_forall fun z => abs_boxFoldSign_le _ i)).const_mul (2 * (b i - a i))
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp only [boxExtGrad, boxExt, boxExtMap]
  ring

theorem integrable_boxExtGrad (hlt : ∀ i, a i < b i)
    (hg : ∀ i, Integrable (fun z => g z i) (boxCylinderMeasure a b T)) :
    Integrable (boxExtGrad a b g) (cylinderMeasure N T) := by
  rw [← memLp_one_iff_integrable, memLp_piLp_iff]
  exact fun i => memLp_one_iff_integrable.2 (integrable_boxExtGrad_apply hlt hg i)

/-! ### The extended time measure is carried by the open cylinder -/

theorem boxExtSigned_carried (hlt : ∀ i, a i < b i)
    (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    (boxExtSigned a b τ).variation (openCylinder N T)ᶜ = 0 := by
  have hvar : τ.variation = τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have h0 : (τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart)
      (boxCylinder a b T)ᶜ = 0 := by
    rw [← hvar]; exact h.variation_compl_eq_zero
  rw [Measure.add_apply, add_eq_zero] at h0
  obtain ⟨hp, hn⟩ := h0
  have hS : MeasurableSet (openCylinder N T)ᶜ := measurableSet_openCylinder_compl N T
  have key : ∀ ν : Measure (ℝ × (Fin N → ℝ)), ν (boxCylinder a b T)ᶜ = 0 →
      boxExtPos a b ν (openCylinder N T)ᶜ = 0 := fun ν hν => by
    rw [boxExtPos_apply ν hS]
    have : ∀ s ∈ rightSigns N, ν (boxCylCellQuot a b s ⁻¹' (openCylinder N T)ᶜ) = 0 :=
      fun s _ => measure_mono_null (show boxCylCellQuot a b s ⁻¹' (openCylinder N T)ᶜ ⊆
        (boxCylinder a b T)ᶜ from fun z hz hz' => hz (by
          simp only [boxCylCellQuot, openCylinder, mem_prod, mem_univ, and_true]
          exact hz'.1)) hν
    rw [Finset.sum_eq_zero this, mul_zero]
  exact variation_diffSigned_eq_zero (key _ hp) (key _ hn)

/-! ### The time identity -/

/-- The time identity of the extension, for periodic `C¹` tests vanishing at both time faces. -/
theorem HasBoxBV.ext_time (hlt : ∀ i, a i < b i) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (φ : C1PeriodicTest N) (hφ : φ.InteriorTime T) :
    (boxExtSigned a b τ).Integrable φ.toCylinder ∧
      Integrable (fun z => boxExt a b u z * φ.timeDeriv z) (cylinderMeasure N T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•(boxExtSigned a b τ)) =
        -(∫ z, boxExt a b u z * φ.timeDeriv z ∂cylinderMeasure N T) := by
  have hτ : ∀ s ∈ rightSigns N, τ.Integrable (fun z => φ.toCylinder (boxCylCellQuot a b s z)) :=
    fun s _ => by
      simp only [toCylinder_cell]
      exact h.integrable_test (contDiff_testPull φ.contDiff s).continuous
  obtain ⟨hI, hL⟩ := integral_boxExtSigned hlt τ (continuous_toCylinder φ) hτ
  have hint : Integrable (fun z => boxExt a b u z * φ.timeDeriv z) (cylinderMeasure N T) :=
    integrable_mul_test (integrable_boxExt hlt h.integrable_u) (φ.timeDeriv_memLp_top T)
  refine ⟨hI, hint, ?_⟩
  rw [hL, integral_cylinder_eq_sum hlt hint, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have h0 : ∀ x, testPull a b s φ (0, x) = 0 := fun x => hφ.1 _
  have hT : ∀ x, testPull a b s φ (T, x) = 0 := fun x => hφ.2 _
  have key := h.time_weak (contDiff_testPull φ.contDiff s) h0 hT
  simp only [toCylinder_cell]
  have : ∫ z, boxExt a b u (boxCylCellQuot a b s z) * φ.timeDeriv (boxCylCellQuot a b s z)
      ∂boxCylinderMeasure a b T = ∫ z, u z * fderiv ℝ (testPull a b s φ) z (1, 0)
      ∂boxCylinderMeasure a b T := by
    refine integral_congr_ae (ae_mem_cell _ fun z hz => ?_)
    beta_reduce
    rw [boxExt_cell hlt u hs hz.2, timeDeriv_cell]
  rw [this, key, neg_neg]

/-! ### The lateral terms cancel -/

/-- **The lateral terms cancel by evenness**: the sign-weighted sum over the cells of the lateral
integrals of the pull backs vanishes. -/
theorem lateral_cancel (hlt : ∀ i, a i < b i) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (φ : C1PeriodicTest N) (i : Fin N) :
    ∑ s ∈ rightSigns N, boxCellSign s i *
      ((∫ z, uLat z * testPull a b s φ z ∂boxLateralFaceMeasure a b T i true) -
        ∫ z, uLat z * testPull a b s φ z ∂boxLateralFaceMeasure a b T i false) = 0 := by
  have hab : a ≤ b := fun j => (hlt j).le
  have hper : ∀ t : ℝ, ∀ x : Fin N → ℝ,
      (fun y => φ (t, WithLp.toLp 2 (cubeAffineInv a b y))) (x + (2 * (b i - a i)) • Pi.single i 1)
        = (fun y => φ (t, WithLp.toLp 2 (cubeAffineInv a b y))) x := fun t x => by
    have hP : 2 * (b i - a i) ≠ 0 := by linarith [hlt i]
    have h1 := cubeAffineInv_add_smul_single hlt x (2 * (b i - a i)) i
    rw [div_self hP, one_smul] at h1
    simp only [h1]
    have h2 := (φ.periodic t) (Pi.single i 1) (WithLp.toLp 2 (cubeAffineInv a b x))
    convert h2 using 3
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hvan : ∀ upper : Bool, ∫ z, uLat z * (∑ s ∈ rightSigns N,
      boxCellSign s i * testPull a b s φ z) ∂boxLateralFaceMeasure a b T i upper = 0 := fun upper =>
    boxBV_integral_lateralFace_eq_zero a b T i upper uLat _ fun z hz => by
      have := halfTest_eq_zero (a := a) (b := b)
        (φ := fun y => φ (z.1, WithLp.toLp 2 (cubeAffineInv a b y))) i (hper z.1) (y := z.2)
        (by cases upper <;> simp_all)
      simpa [halfTest, testPull, cellEmb, cellPt] using this
  have hint : ∀ (upper : Bool) (s : Fin N → SignType), Integrable
      (fun z => uLat z * testPull a b s φ z) (boxLateralFaceMeasure a b T i upper) :=
    fun upper s => boxBV_integrable_face_mul_continuous hab T i upper
      (h.integrable_uLat_face i upper) (contDiff_testPull φ.contDiff s).continuous
  have hsum : ∀ upper : Bool, ∑ s ∈ rightSigns N, boxCellSign s i *
      ∫ z, uLat z * testPull a b s φ z ∂boxLateralFaceMeasure a b T i upper = 0 := fun upper => by
    have e : ∀ z, uLat z * (∑ s ∈ rightSigns N, boxCellSign s i * testPull a b s φ z) =
        ∑ s ∈ rightSigns N, boxCellSign s i * (uLat z * testPull a b s φ z) := fun z => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    have := hvan upper
    simp_rw [e] at this
    rw [integral_finsetSum _ (fun s _ => (hint upper s).const_mul _)] at this
    simpa [integral_const_mul] using this
  simp only [mul_sub, Finset.sum_sub_distrib, hsum true, hsum false, sub_zero]

/-! ### The spatial identity -/

/-- **The weak spatial derivative of the extension** is `boxExtGrad`, against every periodic
`C¹` test (no condition at the time faces). -/
theorem HasBoxBV.ext_space (hlt : ∀ i, a i < b i) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (i : Fin N) :
    HasWeakSpaceDeriv (T := T) i (boxExt a b u) (fun z => boxExtGrad a b g z i) := by
  have hu := integrable_boxExt hlt h.integrable_u
  have hgi := integrable_boxExtGrad_apply hlt h.integrable_g i
  refine ⟨hu, hgi, fun φ => ?_⟩
  have hI1 : Integrable (fun z => boxExtGrad a b g z i * φ.toCylinder z) (cylinderMeasure N T) :=
    integrable_mul_test hgi (φ.toCylinder_memLp_top T)
  have hI2 : Integrable (fun z => boxExt a b u z * φ.spaceDeriv i z) (cylinderMeasure N T) :=
    integrable_mul_test hu (φ.spaceDeriv_memLp_top T i)
  rw [integral_cylinder_eq_sum hlt hI1, integral_cylinder_eq_sum hlt hI2, ← mul_neg]
  congr 1
  have c1 : ∀ s ∈ rightSigns N, ∫ z, boxExtGrad a b g (boxCylCellQuot a b s z) i *
      φ.toCylinder (boxCylCellQuot a b s z) ∂boxCylinderMeasure a b T =
      2 * (b i - a i) * (boxCellSign s i * ∫ z, g z i * testPull a b s φ z
        ∂boxCylinderMeasure a b T) := fun s hs => by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_mem_cell _ fun z hz => ?_)
    beta_reduce
    rw [boxExtGrad_cell hlt g hs hz.2, toCylinder_cell]
    ring
  have c2 : ∀ s ∈ rightSigns N, ∫ z, boxExt a b u (boxCylCellQuot a b s z) *
      φ.spaceDeriv i (boxCylCellQuot a b s z) ∂boxCylinderMeasure a b T =
      2 * (b i - a i) * (boxCellSign s i * ∫ z, u z *
        fderiv ℝ (testPull a b s φ) z (0, Pi.single i 1) ∂boxCylinderMeasure a b T) :=
    fun s hs => by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_mem_cell _ fun z hz => ?_)
    beta_reduce
    rw [boxExt_cell hlt u hs hz.2, spaceDeriv_cell_eq hlt φ s z i]
    ring
  rw [Finset.sum_congr rfl c1, Finset.sum_congr rfl c2]
  have hgs : ∀ s ∈ rightSigns N, (∫ z, g z i * testPull a b s φ z ∂boxCylinderMeasure a b T) +
      (∫ z, u z * fderiv ℝ (testPull a b s φ) z (0, Pi.single i 1) ∂boxCylinderMeasure a b T) =
      (∫ z, uLat z * testPull a b s φ z ∂boxLateralFaceMeasure a b T i true) -
        ∫ z, uLat z * testPull a b s φ z ∂boxLateralFaceMeasure a b T i false := fun s _ => by
    have hΨ := contDiff_testPull (a := a) (b := b) φ.contDiff s
    have := h.green_space (testPull a b s φ) hΨ i
    rw [integral_add (h.integrable_u_mul_fderiv hΨ _)
      (boxBV_integrable_mul_continuous a b T (h.integrable_g i) hΨ.continuous)] at this
    linarith
  have hz := lateral_cancel hlt h φ i
  have key : ∑ s ∈ rightSigns N, 2 * (b i - a i) * (boxCellSign s i *
        ∫ z, g z i * testPull a b s φ z ∂boxCylinderMeasure a b T) +
      ∑ s ∈ rightSigns N, 2 * (b i - a i) * (boxCellSign s i * ∫ z, u z *
        fderiv ℝ (testPull a b s φ) z (0, Pi.single i 1) ∂boxCylinderMeasure a b T) = 0 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ s ∈ rightSigns N, 2 * (b i - a i) * (boxCellSign s i *
        ∫ z, g z i * testPull a b s φ z ∂boxCylinderMeasure a b T) +
        2 * (b i - a i) * (boxCellSign s i * ∫ z, u z *
        fderiv ℝ (testPull a b s φ) z (0, Pi.single i 1) ∂boxCylinderMeasure a b T) =
        2 * (b i - a i) * (boxCellSign s i *
          ((∫ z, uLat z * testPull a b s φ z ∂boxLateralFaceMeasure a b T i true) -
            ∫ z, uLat z * testPull a b s φ z ∂boxLateralFaceMeasure a b T i false)) :=
      fun s hs => by rw [← hgs s hs]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hz, mul_zero]
  linarith

/-- **The even periodic extension of a `HasBoxBV` function is anisotropic BV on the torus
cylinder** (`HasAnisotropicBV` of the periodic-cylinder library), with value `boxExt a b u`,
gradient `boxExtGrad a b g` and time measure `boxExtSigned a b τ`. -/
theorem HasBoxBV.hasAnisotropicBV_ext (hlt : ∀ i, a i < b i) (hT : 0 < T)
    (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    HasAnisotropicBV T (boxExt a b u) (boxExtGrad a b g) (boxExtSigned a b τ) :=
  ⟨hT, integrable_boxExt hlt h.integrable_u, integrable_boxExtGrad hlt h.integrable_g,
    boxExtSigned_carried hlt h, fun φ hφ => h.ext_time hlt φ hφ, fun i => h.ext_space hlt i⟩

end

end AnalysisBase.BoundedVariation
