/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # Variation and smooth approximation

Lower semicontinuity follows directly from the test-field supremum, by continuity of each
compactly supported divergence pairing under local L¹ convergence. Integration by parts
bounds smooth variation by the gradient norm and gives smooth BV approximation in L¹.
The reverse smooth-variation inequality and strict approximation remain proposed targets.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

private theorem continuous_div {d : ℕ} {Ω : Set (E d)} (φ : UnitField d Ω) :
    Continuous (div φ.val) := by
  apply continuous_finsetSum
  intro i _
  have hi : ContDiff ℝ 1 (fun x => φ.val x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.regular
  exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem div_eq_zero_of_notMem_tsupport {d : ℕ} {Ω : Set (E d)}
    (φ : UnitField d Ω) {x : E d} (hx : x ∉ tsupport φ.val) : div φ.val x = 0 := by
  have houtside (i : Fin d) : x ∉ tsupport (fun y => φ.val y i) := by
    intro h
    exact hx ((tsupport_comp_subset (g := fun y : E d => y i) rfl φ.val) h)
  simp [div, coordDeriv, fderiv_of_notMem_tsupport ℝ (houtside _)]

private theorem integral_mul_div_eq_compact {d : ℕ} {Ω : Set (E d)}
    (φ : UnitField d Ω) (f : E d → ℝ) :
    (∫ x in Ω, f x * div φ.val x) =
      ∫ x in tsupport φ.val, f x * div φ.val x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro x hx
    simp [div_eq_zero_of_notMem_tsupport φ hx]
  · intro x hx
    have hx' : x ∉ tsupport φ.val := fun h => hx (φ.inside h)
    simp [div_eq_zero_of_notMem_tsupport φ hx']

private theorem tendsto_pairing {d : ℕ} {Ω : Set (E d)}
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, IntegrableOn (u n) Ω) (hv : LocallyIntegrableOn v Ω)
    (hconv : ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
      Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0))
    (φ : UnitField d Ω) :
    Tendsto (fun n => ∫ x in Ω, u n x * div φ.val x) atTop
      (𝓝 (∫ x in Ω, v x * div φ.val x)) := by
  simp_rw [integral_mul_div_eq_compact φ]
  let K := tsupport φ.val
  have hK : IsCompact K := φ.compact
  have hg : Continuous (div φ.val) := continuous_div φ
  have hvK : IntegrableOn v K := hv.integrableOn_compact_subset φ.inside hK
  have huK (n : ℕ) : IntegrableOn (u n) K := (hu n).mono_set φ.inside
  have hvp : IntegrableOn (fun x => v x * div φ.val x) K :=
    hvK.mul_continuousOn hg.continuousOn hK
  have hup (n : ℕ) : IntegrableOn (fun x => u n x * div φ.val x) K :=
    (huK n).mul_continuousOn hg.continuousOn hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  apply tendsto_integral_of_L1 _ hvp.aestronglyMeasurable (Eventually.of_forall hup)
  have heq (n : ℕ) :
      (∫⁻ x in K, ‖u n x * div φ.val x - v x * div φ.val x‖ₑ) ≤
        ‖C‖ₑ * eLpNorm (u n - v) 1 (volume.restrict K) := by
    rw [eLpNorm_one_eq_lintegral_enorm ((huK n).aestronglyMeasurable.sub
      hvK.aestronglyMeasurable), ← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [← sub_mul, enorm_mul, mul_comm]
    exact mul_le_mul' (enorm_le_iff_norm_le.mpr
      ((hC x hx).trans (le_abs_self C))) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.Tendsto.const_mul (hconv K hK φ.inside)
      (Or.inr (by simp) : (0 : ℝ≥0∞) ≠ 0 ∨ ‖C‖ₑ ≠ ⊤)))
    (fun _ => zero_le) heq

/-- Variation is lower semicontinuous under local L¹ convergence on an open set. -/
theorem variation_lowerSemicontinuous {d : ℕ} {Ω : Set (E d)} (_hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, MemBV Ω (u n)) (hv : LocallyIntegrableOn v Ω)
    (hconv : ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
      Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)) :
    variation Ω v ≤ Filter.liminf (fun n => variation Ω (u n)) atTop := by
  unfold variation
  apply iSup_le
  intro φ
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pairing (fun n => (hu n).1) hv hconv φ)
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup
    (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, u n x * div ψ.val x)) φ)

private theorem integrable_mul_test {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {f g : E d → ℝ} (hf : ContinuousOn f Ω)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ω) :
    Integrable (fun x => f x * g x) := by
  exact ((hf.mul hg.continuousOn).continuous_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hc.mul_left

private theorem integral_mul_div {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (φ : UnitField d Ω) :
    (∫ x in Ω, u x * div φ.val x) = -(∫ x in Ω, fderiv ℝ u x (φ.val x)) := by
  have hr (i : Fin d) : ContDiff ℝ 1 (fun x => φ.val x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.regular
  have hc (i : Fin d) : HasCompactSupport (fun x => φ.val x i) :=
    φ.compact.comp_left (g := fun x : E d => x i) rfl
  have hs (i : Fin d) : tsupport (fun x => φ.val x i) ⊆ Ω :=
    (tsupport_comp_subset (g := fun x : E d => x i) rfl φ.val).trans φ.inside
  have hds (i : Fin d) : tsupport (fun x => coordDeriv (fun y => φ.val y i) i x) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans (hs i)
  have hdc (i : Fin d) : Continuous (fun x => coordDeriv (fun y => φ.val y i) i x) :=
    ((hr i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdi (i : Fin d) : Integrable (fun x => u x * coordDeriv (fun y => φ.val y i) i x) :=
    integrable_mul_test hΩ hu.continuousOn (hdc i) ((hc i).fderiv_apply ℝ _) (hds i)
  have hui (i : Fin d) : Integrable (fun x => coordDeriv u i x * φ.val x i) :=
    integrable_mul_test hΩ
      ((hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const)
      (hr i).continuous (hc i) (hs i)
  have hip (i : Fin d) :
      (∫ x, u x * coordDeriv (fun y => φ.val y i) i x) =
        -(∫ x, coordDeriv u i x * φ.val x i) := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hui i) (hdi i)
      (integrable_mul_test hΩ hu.continuousOn (hr i).continuous (hc i) (hs i))
      (fun x hx => (hu.differentiableOn (by simp) x (hs i hx)).differentiableAt
        (hΩ.mem_nhds (hs i hx)))
      (fun x _ => (hr i).differentiable (by simp) x)
  have hsum (x : E d) :
      (∑ i, coordDeriv u i x * φ.val x i) = fderiv ℝ u x (φ.val x) := by
    have h := congrArg (fderiv ℝ u x) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (φ.val x))
    simpa [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      coordDeriv, mul_comm] using h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp_rw [div, Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => hdi i)]
      simp_rw [hip]
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hui i)]
      simp_rw [hsum]
    · intro x hx
      have hz : φ.val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (φ.inside h))
      simp [hz]
  · intro x hx
    have hz (i : Fin d) : coordDeriv (fun y => φ.val y i) i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hds i h))
    simp [div, hz]

/-- For a C¹ function, the divergence-test variation is bounded by its integrated gradient norm. -/
theorem variation_le_lintegral_fderiv_norm {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    variation Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
  refine iSup_le fun φ => ?_
  rw [integral_mul_div hΩ hu φ]
  calc
    ENNReal.ofReal (-(∫ x in Ω, fderiv ℝ u x (φ.val x))) ≤
        ‖∫ x in Ω, fderiv ℝ u x (φ.val x)‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    _ ≤ ∫⁻ x in Ω, ‖fderiv ℝ u x (φ.val x)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_left (φ.bound x) (norm_nonneg _)).trans_eq (mul_one _)))

private theorem memBV_of_contDiff_compact {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) : MemBV Ω u := by
  have hi : Integrable (fderiv ℝ u) :=
    (hu.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  exact ⟨(hu.continuous.integrable_of_hasCompactSupport hc).restrict,
    (variation_le_lintegral_fderiv_norm hΩ hu.contDiffOn).trans_lt
      ((hasFiniteIntegral_iff_norm _).mp hi.restrict.hasFiniteIntegral)⟩

/-- Smooth BV approximation in L¹, without an assertion about convergence of variation. -/
theorem smooth_l1_approximation {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    ∃ v : ℕ → E d → ℝ,
      (∀ n, MemBV Ω (v n) ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) Ω) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  have hmem : MemLp u 1 (volume.restrict Ω) := memLp_one_iff_integrable.mpr hu.1
  have happ : ∀ n : ℕ, ∃ v : E d → ℝ,
      HasCompactSupport v ∧ ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v ∧
        eLpNorm (u - v) 1 (volume.restrict Ω) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    exact hmem.exist_eLpNorm_sub_le (by simp) le_rfl (by positivity)
  choose v hcompact hsmooth herror using happ
  refine ⟨v, fun n => ⟨memBV_of_contDiff_compact hΩ
    ((hsmooth n).of_le (by simp)) (hcompact n), (hsmooth n).contDiffOn⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) tendsto_const_nhds ?_
    (fun _ => bot_le) ?_
  · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro n
    dsimp only
    rw [eLpNorm_sub_comm]
    exact herror n

end AnalysisBase.BoundedVariation
