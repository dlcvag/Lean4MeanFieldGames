/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.SmoothVariationLemmas
import AnalysisBase.BoundedVariation.CompactExhaustion
import AnalysisBase.Lp.KolmogorovRiesz

/-! # Translation estimates for BV compactness

This module was split from `AnalysisBase.BoundedVariation.BoxCompactness`. It holds the
supporting estimates for the compactness theorems for `BV` functions: the `L¹` bounds
`∫⁻ ‖u (x + h) - u x‖ ≤ d ‖h‖ · variation Ω u` for coordinate and vector translations, and the
total boundedness in `L¹` of cutoffs of a sequence with uniformly bounded norm and variation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

open SmoothVariationLemmas

noncomputable section

/-! ### Private copy of the divergence of a scalar multiple of a basis vector (batch B0) -/

/-- Private copy of `BV-B0`'s `div_scalar_single`. -/
private theorem div_scalar_single {d : ℕ} (φ : E d → ℝ) (i : Fin d) :
    div (fun x => φ x • EuclideanSpace.single i 1) = coordDeriv φ i := by
  classical
  funext x
  unfold div coordDeriv
  have hi (j : Fin d) :
      (fun y => (φ y • EuclideanSpace.single i (1 : ℝ)) j) =
        if i = j then φ else fun _ => 0 := by
    funext y
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  simp_rw [hi]
  simp only [apply_ite (fun f => fderiv ℝ f x)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · simp

/-! ### Interior coordinate-translation bound for BV functions -/

private theorem coordDeriv_neg_sub_const {d : ℕ} {ψ : E d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (v : E d) (i : Fin d) (y : E d) :
    coordDeriv (fun z => -ψ (z - v)) i y = -coordDeriv ψ i (y - v) := by
  have hd : DifferentiableAt ℝ ψ (y - v) := hψ.differentiable one_ne_zero (y - v)
  have hsub : HasFDerivAt (fun z : E d => z - v) (ContinuousLinearMap.id ℝ (E d)) y :=
    (hasFDerivAt_id y).sub_const v
  have h1 := (hd.hasFDerivAt.comp y hsub).fderiv
  simp only [ContinuousLinearMap.comp_id] at h1
  change fderiv ℝ (fun z => ψ (z - v)) y = fderiv ℝ ψ (y - v) at h1
  unfold coordDeriv
  rw [fderiv_fun_neg, neg_apply, h1]

private theorem integral_mul_coordDeriv_shift_le {d : ℕ} {Ω U' : Set (E d)}
    {u : E d → ℝ} (hu : MemBV Ω u) {i : Fin d} {s : ℝ}
    (hU' : ∀ x ∈ U', ∀ t ∈ uIcc 0 s, x + t • EuclideanSpace.single i 1 ∈ Ω)
    {ψ : E d → ℝ} (hψ_reg : ContDiff ℝ 1 ψ) (hψ_comp : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ U') (hψ_bd : ∀ x, ‖ψ x‖ ≤ 1)
    {t : ℝ} (ht : t ∈ uIcc 0 s) :
    ∫ y in Ω, u y * (-coordDeriv ψ i (y - t • EuclideanSpace.single i 1)) ≤
      (variation Ω u).toReal := by
  set v : E d := t • EuclideanSpace.single i (1 : ℝ)
  let φ : UnitField d Ω :=
    { val := fun y => (-ψ (y - v)) • EuclideanSpace.single i 1
      regular := ((hψ_reg.comp (contDiff_id.sub contDiff_const)).neg).smul contDiff_const
      compact :=
        ((hψ_comp.comp_homeomorph (Homeomorph.subRight v)).neg).smul_right
      inside := by
        intro y hy
        have hy1 : y ∈ tsupport (fun z => -ψ (z - v)) :=
          tsupport_smul_subset_left (fun z => -ψ (z - v))
            (fun _ => EuclideanSpace.single i (1 : ℝ)) hy
        rw [tsupport_fun_neg] at hy1
        have hy2 : y - v ∈ tsupport ψ := by
          change y ∈ (Homeomorph.subRight v) ⁻¹' tsupport ψ
          rwa [← tsupport_comp_eq_preimage ψ (Homeomorph.subRight v)]
        exact (by simpa [v] using hU' (y - v) (hψ_supp hy2) t ht)
      bound := fun y => by
        rw [norm_smul, norm_neg, PiLp.norm_single, norm_one, mul_one]
        exact hψ_bd (y - v) }
  have hle := le_iSup
    (fun ξ : UnitField d Ω => ENNReal.ofReal (∫ y in Ω, u y * div ξ.val y)) φ
  have hdiv : ∀ y, div φ.val y = -coordDeriv ψ i (y - v) := fun y => by
    change div (fun z => (-ψ (z - v)) • EuclideanSpace.single i 1) y = _
    rw [div_scalar_single, coordDeriv_neg_sub_const hψ_reg v i y]
  simp_rw [hdiv] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hu.2.ne).mp hle

private theorem norm_integral_mul_coordDeriv_shift_le {d : ℕ} {Ω U' : Set (E d)}
    {u : E d → ℝ} (hu : MemBV Ω u) {i : Fin d} {s : ℝ}
    (hU' : ∀ x ∈ U', ∀ t ∈ uIcc 0 s, x + t • EuclideanSpace.single i 1 ∈ Ω)
    {ψ : E d → ℝ} (hψ_reg : ContDiff ℝ 1 ψ) (hψ_comp : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ U') (hψ_bd : ∀ x, ‖ψ x‖ ≤ 1)
    {t : ℝ} (ht : t ∈ uIcc 0 s) :
    ‖∫ y in Ω, u y * (-coordDeriv ψ i (y - t • EuclideanSpace.single i 1))‖ ≤
      (variation Ω u).toReal := by
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, integral_mul_coordDeriv_shift_le hu hU' hψ_reg hψ_comp hψ_supp hψ_bd ht⟩
  have hneg := integral_mul_coordDeriv_shift_le hu hU' hψ_reg.neg hψ_comp.neg
    (by simpa only [tsupport_fun_neg] using hψ_supp)
    (fun x => by simpa using hψ_bd x) ht
  have heq : (∫ y in Ω, u y * (-coordDeriv (fun z => -ψ z) i (y - t • EuclideanSpace.single i 1))) =
      -(∫ y in Ω, u y * (-coordDeriv ψ i (y - t • EuclideanSpace.single i 1))) := by
    rw [← integral_neg]
    congr 1; ext y
    unfold coordDeriv
    rw [fderiv_fun_neg, neg_apply]
    ring
  linarith

private theorem hasDerivAt_sub_smul_single {d : ℕ} {ψ : E d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (y : E d) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ψ (y - r • EuclideanSpace.single i 1))
      (-coordDeriv ψ i (y - t • EuclideanSpace.single i 1)) t := by
  set e : E d := EuclideanSpace.single i 1
  have hd : DifferentiableAt ℝ ψ (y - t • e) := hψ.differentiable one_ne_zero (y - t • e)
  have h_lin : HasDerivAt (fun r : ℝ => y - r • e) (-e) t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_sub y
  have h_fderiv := hd.hasFDerivAt.comp t h_lin.hasFDerivAt
  have h_deriv := h_fderiv.hasDerivAt
  change HasDerivAt (fun r : ℝ => ψ (y - r • e))
    (((fderiv ℝ ψ (y - t • e)).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-e))) 1) t
    at h_deriv
  simpa [coordDeriv, e, map_neg] using h_deriv

private theorem integral_shift_sub_mul_le {d : ℕ} {Ω U' : Set (E d)}
    (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) {i : Fin d} {s : ℝ}
    (hU' : ∀ x ∈ U', ∀ t ∈ uIcc 0 s, x + t • EuclideanSpace.single i 1 ∈ Ω)
    {ψ : E d → ℝ} (hψ_reg : ContDiff ℝ 1 ψ) (hψ_comp : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ U') (hψ_bd : ∀ x, ‖ψ x‖ ≤ 1) :
    ∫ x in U', (u (x + s • EuclideanSpace.single i 1) - u x) * ψ x ≤
      |s| * (variation Ω u).toReal := by
  set e : E d := EuclideanSpace.single i 1
  have hd_cont : Continuous (coordDeriv ψ i) :=
    (hψ_reg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_comp : HasCompactSupport (coordDeriv ψ i) := hψ_comp.fderiv_apply ℝ e
  obtain ⟨M, hM⟩ := (hd_comp.isCompact_range hd_cont).isBounded.exists_norm_le
  set F : ℝ → E d → ℝ := fun t y => u y * (-coordDeriv ψ i (y - t • e))
  have hF_int : Integrable (uncurry F)
      ((volume.restrict (uIoc 0 s)).prod (volume.restrict Ω)) := by
    have : Fact (volume (uIoc 0 s) < ⊤) := ⟨measure_Ioc_lt_top⟩
    have h_meas : AEStronglyMeasurable (uncurry F)
        ((volume.restrict (uIoc 0 s)).prod (volume.restrict Ω)) := by
      have h_sub_cont : Continuous (fun p : ℝ × E d => -coordDeriv ψ i (p.2 - p.1 • e)) :=
        (hd_cont.comp (continuous_snd.sub (continuous_fst.smul continuous_const))).neg
      exact (hu.1.aestronglyMeasurable.comp_snd).mul h_sub_cont.aestronglyMeasurable
    have h_dom : Integrable (fun p : ℝ × E d => M * ‖u p.2‖)
        ((volume.restrict (uIoc 0 s)).prod (volume.restrict Ω)) :=
      (hu.1.norm.const_mul M).comp_snd (volume.restrict (uIoc 0 s))
    refine h_dom.mono' h_meas (Eventually.of_forall fun p => ?_)
    change ‖u p.2 * (-coordDeriv ψ i (p.2 - p.1 • e))‖ ≤ M * ‖u p.2‖
    rw [norm_mul, norm_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (mem_range_self _)) (norm_nonneg _)
  have h_ftc : ∀ y : E d,
      ∫ t in (0 : ℝ)..s, F t y = u y * (ψ (y - s • e) - ψ y) := fun y => by
    dsimp [F]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h_cont_t : Continuous (fun r : ℝ => -coordDeriv ψ i (y - r • e)) :=
      (hd_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).neg
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_sub_smul_single hψ_reg y i r)
      (h_cont_t.intervalIntegrable 0 s)
    simpa using h_eq
  have h_swap :
      (∫ y in Ω, u y * (ψ (y - s • e) - ψ y)) =
        ∫ t in (0 : ℝ)..s, ∫ y in Ω, F t y := by
    simp_rw [← h_ftc]
    exact (intervalIntegral_integral_swap hF_int).symm
  have h_rhs_le :
      (∫ y in Ω, u y * (ψ (y - s • e) - ψ y)) ≤ |s| * (variation Ω u).toReal := by
    rw [h_swap]
    calc (∫ t in (0 : ℝ)..s, ∫ y in Ω, F t y)
        ≤ ‖∫ t in (0 : ℝ)..s, ∫ y in Ω, F t y‖ := le_abs_self _
      _ ≤ (variation Ω u).toReal * |s - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          exact norm_integral_mul_coordDeriv_shift_le hu hU' hψ_reg hψ_comp hψ_supp hψ_bd
            (uIoc_subset_uIcc ht)
      _ = |s| * (variation Ω u).toReal := by rw [sub_zero, mul_comm]
  have h_lhs_eq :
      (∫ x in U', (u (x + s • e) - u x) * ψ x) =
        ∫ y in Ω, u y * (ψ (y - s • e) - ψ y) := by
    set u_ind : E d → ℝ := Ω.indicator u
    have hu_ind : Integrable u_ind volume := (integrable_indicator_iff hΩ.measurableSet).mpr hu.1
    have h_int1 : Integrable (fun y => u_ind y * ψ (y - s • e)) volume := by
      obtain ⟨Cψ, hCψ⟩ :=
        (hψ_comp.isCompact_range hψ_reg.continuous).isBounded.exists_norm_le
      have h_cont_s : Continuous (fun y => ψ (y - s • e)) :=
        hψ_reg.continuous.comp (continuous_id.sub continuous_const)
      simpa [mul_comm] using hu_ind.bdd_mul h_cont_s.aestronglyMeasurable
        (Eventually.of_forall fun y => hCψ _ (mem_range_self _))
    have h_int2 : Integrable (fun y => u_ind y * ψ y) volume := by
      obtain ⟨Cψ, hCψ⟩ :=
        (hψ_comp.isCompact_range hψ_reg.continuous).isBounded.exists_norm_le
      simpa [mul_comm] using hu_ind.bdd_mul hψ_reg.continuous.aestronglyMeasurable
        (Eventually.of_forall fun y => hCψ _ (mem_range_self _))
    have h_eq1 : (∫ x in U', (u (x + s • e) - u x) * ψ x) =
        ∫ x, (u_ind (x + s • e) * ψ x - u_ind x * ψ x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ U'
        · have hx0 : x ∈ Ω := by simpa using hU' x hx 0 left_mem_uIcc
          have hxs : x + s • e ∈ Ω := hU' x hx s right_mem_uIcc
          simp [u_ind, hx0, hxs, sub_mul]
        · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hψ_supp h)
          simp [hψ0]
      · intro x hx
        have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hψ_supp h)
        simp [hψ0]
    have h_eq2 : (∫ y in Ω, u y * (ψ (y - s • e) - ψ y)) =
        ∫ y, (u_ind y * ψ (y - s • e) - u_ind y * ψ y) := by
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Ω <;> simp [u_ind, hy, mul_sub]
    have h_shift : (∫ x, u_ind (x + s • e) * ψ x) = ∫ y, u_ind y * ψ (y - s • e) := by
      have h := integral_add_right_eq_self (μ := (volume : Measure (E d)))
        (fun y : E d => u_ind y * ψ (y - s • e)) (s • e)
      simpa using h
    have h_int1_sh : Integrable (fun x => u_ind (x + s • e) * ψ x) volume :=
      (h_int1.comp_add_right (s • e)).congr (Eventually.of_forall fun x => by simp)
    rw [h_eq1, h_eq2, integral_sub h_int1_sh h_int2, integral_sub h_int1 h_int2, h_shift]
  rwa [h_lhs_eq]

/-! ### Smooth sign approximation and L¹ translation bound on open sets -/

private def smoothSign (δ t : ℝ) : ℝ :=
  t / Real.sqrt (t ^ 2 + δ ^ 2)

private theorem contDiff_smoothSign {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothSign δ) := by
  unfold smoothSign
  refine contDiff_id.div ?_ ?_
  · exact (contDiff_id.pow 2 |>.add contDiff_const).sqrt fun t => by positivity
  · intro t; exact (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem norm_smoothSign_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ‖smoothSign δ t‖ ≤ 1 := by
  unfold smoothSign
  have hpos : 0 < Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

private theorem abs_sub_mul_smoothSign_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    |a| - a * smoothSign δ b ≤ 2 * |a - b| + δ := by
  set S : ℝ := Real.sqrt (b ^ 2 + δ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_le : S ≤ |b| + δ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |b| + δ)]
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ 2 * |b| * δ := by positivity
    nlinarith [sq_abs b]
  have hb_diff : |b| - b * smoothSign δ b ≤ δ := by
    change |b| - b * (b / S) ≤ δ
    have h1 : |b| - b * (b / S) = (|b| * S - b ^ 2) / S := by
      rw [sub_div, mul_div_cancel_right₀ _ hS_pos.ne']
      ring
    rw [h1, div_le_iff₀ hS_pos]
    have h_abs_le_S : |b| ≤ S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    nlinarith [abs_nonneg b, sq_abs b]
  have h_ab1 : |a| - |b| ≤ |a - b| := abs_sub_abs_le_abs_sub a b
  have h_ab2 : (b - a) * smoothSign δ b ≤ |a - b| := by
    calc (b - a) * smoothSign δ b ≤ |(b - a) * smoothSign δ b| := le_abs_self _
      _ = |a - b| * ‖smoothSign δ b‖ := by rw [abs_mul, abs_sub_comm, Real.norm_eq_abs]
      _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left (norm_smoothSign_le hδ b) (abs_nonneg _)
      _ = |a - b| := mul_one _
  linarith

/-- Integrability of `u (x + s e_i) - u x` on a set that stays in `Ω` along the shift. -/
theorem integrableOn_shift_sub {d : ℕ} {Ω U' : Set (E d)}
    (hΩ : IsOpen Ω) (hU'_meas : MeasurableSet U')
    {u : E d → ℝ} (hu : IntegrableOn u Ω) {i : Fin d} {s : ℝ}
    (hU' : ∀ x ∈ U', ∀ t ∈ uIcc 0 s, x + t • EuclideanSpace.single i 1 ∈ Ω) :
    IntegrableOn (fun x => u (x + s • EuclideanSpace.single i 1) - u x) U' := by
  set e : E d := EuclideanSpace.single i 1
  set u_ind : E d → ℝ := Ω.indicator u
  have hu_ind : Integrable u_ind volume := (integrable_indicator_iff hΩ.measurableSet).mpr hu
  have hu_sh : Integrable (fun x => u_ind (x + s • e)) volume :=
    hu_ind.comp_add_right (s • e)
  have h_sub : IntegrableOn (fun x => u_ind (x + s • e) - u_ind x) U' :=
    (hu_sh.sub hu_ind).integrableOn
  refine h_sub.congr_fun (fun x hx => ?_) hU'_meas
  have hx0 : x ∈ Ω := by simpa using hU' x hx 0 left_mem_uIcc
  have hxs : x + s • e ∈ Ω := hU' x hx s right_mem_uIcc
  simp [u_ind, hx0, hxs]

private theorem lintegral_shift_sub_compact_le {d : ℕ} {Ω U' K : Set (E d)}
    (hΩ : IsOpen Ω) (hU'_open : IsOpen U') (hK : IsCompact K) (hKU' : K ⊆ U')
    {u : E d → ℝ} (hu : MemBV Ω u) {i : Fin d} {s : ℝ}
    (hU' : ∀ x ∈ U', ∀ t ∈ uIcc 0 s, x + t • EuclideanSpace.single i 1 ∈ Ω) :
    (∫⁻ x in K, ‖u (x + s • EuclideanSpace.single i 1) - u x‖ₑ) ≤
      ENNReal.ofReal |s| * variation Ω u := by
  set e : E d := EuclideanSpace.single i 1
  set g : E d → ℝ := fun x => u (x + s • e) - u x
  have hg_U' : IntegrableOn g U' :=
    integrableOn_shift_sub hΩ hU'_open.measurableSet hu.1 hU'
  have hg_K : IntegrableOn g K := hg_U'.mono_set hKU'
  rw [← ofReal_integral_norm_eq_lintegral_enorm hg_K,
    ← ENNReal.ofReal_toReal hu.2.ne, ← ENNReal.ofReal_mul (abs_nonneg s)]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨χ, hχ_reg, hχ_comp, hχ_supp, hχ_01, hχ_K⟩ := smooth_compact_cutoff_one hK hU'_open hKU'
  have hχ_int : IntegrableOn χ U' :=
    (hχ_reg.continuous.integrable_of_hasCompactSupport hχ_comp).integrableOn
  set Vχ : ℝ := ∫ x in U', χ x
  have hVχ_nn : 0 ≤ Vχ :=
    setIntegral_nonneg hU'_open.measurableSet fun x _ => (hχ_01 x).1
  set δ : ℝ := (ε / 2) / (Vχ + 1)
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (by positivity)
  have hmem : MemLp g 1 (volume.restrict U') := memLp_one_iff_integrable.mpr hg_U'
  obtain ⟨f, hf_comp, hf_smooth, hf_err⟩ :=
    hmem.exist_eLpNorm_sub_le (by simp) le_rfl (by positivity : 0 < ε / 4)
  have hf_reg : ContDiff ℝ 1 f := hf_smooth.of_le (by simp)
  have hf_U' : IntegrableOn f U' :=
    (hf_reg.continuous.integrable_of_hasCompactSupport hf_comp).integrableOn
  set ψ : E d → ℝ := fun x => χ x * smoothSign δ (f x)
  have hψ_reg : ContDiff ℝ 1 ψ := hχ_reg.mul ((contDiff_smoothSign hδ_pos).comp hf_reg)
  have hψ_comp : HasCompactSupport ψ := hχ_comp.mul_right
  have hψ_supp : tsupport ψ ⊆ U' := tsupport_mul_subset_left.trans hχ_supp
  have hψ_bd : ∀ x, ‖ψ x‖ ≤ 1 := fun x => by
    change ‖χ x * smoothSign δ (f x)‖ ≤ 1
    rw [norm_mul, Real.norm_of_nonneg (hχ_01 x).1]
    exact (mul_le_mul_of_nonneg_left (norm_smoothSign_le hδ_pos (f x)) (hχ_01 x).1).trans
      (by linarith [(hχ_01 x).2])
  have h_pair_le : ∫ x in U', g x * ψ x ≤ |s| * (variation Ω u).toReal :=
    integral_shift_sub_mul_le hΩ hu hU' hψ_reg hψ_comp hψ_supp hψ_bd
  have h_χg_int : IntegrableOn (fun x => χ x * ‖g x‖) U' :=
    hg_U'.norm.bdd_mul hχ_reg.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hχ_01 x).1]; exact (hχ_01 x).2)
  have h_K_le_U' : (∫ x in K, ‖g x‖) ≤ ∫ x in U', χ x * ‖g x‖ := by
    have h_eq : (∫ x in K, ‖g x‖) = ∫ x in K, χ x * ‖g x‖ :=
      setIntegral_congr_fun hK.measurableSet fun x hx => by simp [hχ_K x hx]
    rw [h_eq]
    exact setIntegral_mono_set h_χg_int
      (Eventually.of_forall fun x => mul_nonneg (hχ_01 x).1 (norm_nonneg (g x)))
      hKU'.eventuallyLE
  have h_gψ_int : IntegrableOn (fun x => g x * ψ x) U' := by
    change Integrable (fun x => g x * ψ x) (volume.restrict U')
    simpa [mul_comm] using hg_U'.bdd_mul hψ_reg.continuous.aestronglyMeasurable
      (Eventually.of_forall hψ_bd)
  have h_gf_int : IntegrableOn (fun x => ‖g x - f x‖) U' := (hg_U'.sub hf_U').norm
  have h_pt : ∀ x, χ x * ‖g x‖ ≤ (g x * ψ x + 2 * ‖g x - f x‖) + δ * χ x := fun x => by
    have h1 := abs_sub_mul_smoothSign_le hδ_pos (g x) (f x)
    have h2 : χ x * (|g x| - g x * smoothSign δ (f x)) ≤
        χ x * (2 * |g x - f x| + δ) :=
      mul_le_mul_of_nonneg_left h1 (hχ_01 x).1
    have h3 : χ x * (2 * |g x - f x|) ≤ 1 * (2 * |g x - f x|) :=
      mul_le_mul_of_nonneg_right (hχ_01 x).2 (by positivity)
    simp only [ψ, Real.norm_eq_abs]
    linarith
  have h_U'_le : (∫ x in U', χ x * ‖g x‖) ≤
      (∫ x in U', g x * ψ x) + 2 * (∫ x in U', ‖g x - f x‖) + δ * Vχ := by
    have h_int_12 : IntegrableOn (fun x => g x * ψ x + 2 * ‖g x - f x‖) U' :=
      h_gψ_int.add (h_gf_int.const_mul 2)
    have h_int_3 : IntegrableOn (fun x => δ * χ x) U' := hχ_int.const_mul δ
    calc (∫ x in U', χ x * ‖g x‖)
        ≤ ∫ x in U', ((g x * ψ x + 2 * ‖g x - f x‖) + δ * χ x) :=
          integral_mono h_χg_int (h_int_12.add h_int_3) h_pt
      _ = (∫ x in U', (g x * ψ x + 2 * ‖g x - f x‖)) + ∫ x in U', δ * χ x :=
          integral_add h_int_12 h_int_3
      _ = (∫ x in U', g x * ψ x) + 2 * (∫ x in U', ‖g x - f x‖) + δ * Vχ := by
          rw [integral_add h_gψ_int (h_gf_int.const_mul 2), integral_const_mul,
            integral_const_mul]
  have h_gf_le : ∫ x in U', ‖g x - f x‖ ≤ ε / 4 := by
    have h_eq : ENNReal.ofReal (∫ x in U', ‖(g - f) x‖) =
        eLpNorm (g - f) 1 (volume.restrict U') := by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hg_U'.sub hf_U'),
        eLpNorm_one_eq_lintegral_enorm (hg_U'.sub hf_U').aestronglyMeasurable]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h_eq.trans_le hf_err)
  have h_δV : δ * Vχ ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- `L¹` translation bound on an open set: `∫⁻ ‖u (x + s e_i) - u x‖ ≤ |s| * variation Ω u`. -/
theorem lintegral_shift_sub_open_le {d : ℕ} {Ω U' : Set (E d)}
    (hΩ : IsOpen Ω) (hU'_open : IsOpen U')
    {u : E d → ℝ} (hu : MemBV Ω u) {i : Fin d} {s : ℝ}
    (hU' : ∀ x ∈ U', ∀ t ∈ uIcc 0 s, x + t • EuclideanSpace.single i 1 ∈ Ω) :
    (∫⁻ x in U', ‖u (x + s • EuclideanSpace.single i 1) - u x‖ₑ) ≤
      ENNReal.ofReal |s| * variation Ω u := by
  set g : E d → ℝ := fun x => u (x + s • EuclideanSpace.single i 1) - u x
  have hg_U' : IntegrableOn g U' :=
    integrableOn_shift_sub hΩ hU'_open.measurableSet hu.1 hU'
  set F : ℕ → E d → ℝ≥0∞ :=
    fun m => (openExhaustion U' m).indicator (fun x => ‖g x‖ₑ)
  have hF_meas : ∀ m, AEMeasurable (F m) volume := fun m => by
    have h_ind : AEStronglyMeasurable ((openExhaustion U' m).indicator g) volume :=
      (aestronglyMeasurable_indicator_iff (isCompact_openExhaustion U' m).measurableSet).mpr
        (hg_U'.mono_set (openExhaustion_subset U' m)).aestronglyMeasurable
    have h_eq : F m = fun x => ‖(openExhaustion U' m).indicator g x‖ₑ := by
      ext x; by_cases hx : x ∈ openExhaustion U' m <;> simp [F, hx]
    rw [h_eq]
    exact h_ind.enorm
  have hF_mono : Monotone F := fun m n hmn x =>
    indicator_le_indicator_of_subset (monotone_openExhaustion U' hmn) (fun _ => zero_le) x
  have h_supr : (fun x => ⨆ m, F m x) = U'.indicator (fun x => ‖g x‖ₑ) := by
    ext x
    by_cases hx : x ∈ U'
    · rw [← iUnion_openExhaustion hU'_open, mem_iUnion] at hx
      rcases hx with ⟨m₀, hm₀⟩
      have hx' : x ∈ U' := openExhaustion_subset U' m₀ hm₀
      rw [indicator_of_mem hx']
      refine le_antisymm (iSup_le fun m => indicator_le_self _ _ x) ?_
      refine le_iSup_of_le m₀ ?_
      dsimp [F]
      rw [indicator_of_mem hm₀]
    · have h_not : ∀ m, x ∉ openExhaustion U' m :=
        fun m hm => hx (openExhaustion_subset U' m hm)
      simp [F, hx, h_not]
  rw [← lintegral_indicator hU'_open.measurableSet, ← h_supr,
    lintegral_iSup' hF_meas (ae_of_all _ fun x m n hmn => hF_mono hmn x)]
  refine iSup_le fun m => ?_
  rw [lintegral_indicator (isCompact_openExhaustion U' m).measurableSet]
  exact lintegral_shift_sub_compact_le hΩ hU'_open (isCompact_openExhaustion U' m)
    (openExhaustion_subset U' m) hu hU'

/-! ### Full-vector translation bound and compact-subset total boundedness -/

private theorem abs_le_of_mem_uIcc_zero {s t : ℝ} (ht : t ∈ uIcc 0 s) : |t| ≤ |s| := by
  rw [mem_uIcc] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith

private theorem lintegral_shift_sub_finsetSum_le {d : ℕ} {Ω U' : Set (E d)}
    (hΩ : IsOpen Ω) (hU'_open : IsOpen U')
    {u : E d → ℝ} (hu : MemBV Ω u) (h : E d) (S : Finset (Fin d))
    {r : ℝ} (hr_sum : ∑ i ∈ S, |h i| ≤ r)
    (hU'_r : ∀ x ∈ U', ∀ z : E d, ‖z‖ ≤ r → x + z ∈ Ω) :
    (∫⁻ x in U', ‖u (x + ∑ i ∈ S, h i • EuclideanSpace.single i 1) - u x‖ₑ) ≤
      ∑ i ∈ S, ENNReal.ofReal |h i| * variation Ω u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hr_sum_in : |h i| + ∑ j ∈ S, |h j| ≤ r := by
      simpa [Finset.sum_insert hi] using hr_sum
    have hr_S : ∑ j ∈ S, |h j| ≤ r := by linarith [abs_nonneg (h i)]
    set e_i : E d := EuclideanSpace.single i 1
    set v : E d := ∑ j ∈ S, h j • EuclideanSpace.single j 1
    have hv_norm : ‖v‖ ≤ ∑ j ∈ S, |h j| := by
      calc ‖v‖ ≤ ∑ j ∈ S, ‖h j • (EuclideanSpace.single j 1 : E d)‖ := norm_sum_le _ _
        _ = ∑ j ∈ S, |h j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    set V' : Set (E d) := (fun y : E d => y - v) ⁻¹' U'
    have hV'_open : IsOpen V' := hU'_open.preimage (continuous_id.sub continuous_const)
    have hV'_in : ∀ y ∈ V', ∀ t ∈ uIcc 0 (h i), y + t • e_i ∈ Ω := by
      intro y hy t ht
      have h_eq : y + t • e_i = (y - v) + (v + t • e_i) := by abel
      rw [h_eq]
      refine hU'_r (y - v) hy (v + t • e_i) ?_
      have ht_norm : ‖t • e_i‖ = |t| := by
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      calc ‖v + t • e_i‖ ≤ ‖v‖ + ‖t • e_i‖ := norm_add_le _ _
        _ ≤ ∑ j ∈ S, |h j| + |t| := by rw [ht_norm]; exact add_le_add hv_norm le_rfl
        _ ≤ ∑ j ∈ S, |h j| + |h i| := add_le_add_right (abs_le_of_mem_uIcc_zero ht) _
        _ ≤ r := by linarith
    have h_step1 := lintegral_shift_sub_open_le hΩ hV'_open hu hV'_in
    have h_pre : (fun x : E d => x + v) ⁻¹' V' = U' := by
      ext x; simp [V']
    have h_tr_eq :
        (∫⁻ x in U', ‖u ((x + v) + h i • e_i) - u (x + v)‖ₑ) =
          ∫⁻ y in V', ‖u (y + h i • e_i) - u y‖ₑ := by
      rw [← h_pre]
      exact (measurePreserving_add_right volume v).setLIntegral_comp_preimage_emb
        (Homeomorph.addRight v).measurableEmbedding
        (fun y => ‖u (y + h i • e_i) - u y‖ₑ) V'
    have h_meas1 : AEMeasurable
        (fun x : E d => ‖u ((x + v) + h i • e_i) - u (x + v)‖ₑ) (volume.restrict U') := by
      have hg_V' : IntegrableOn (fun y => u (y + h i • e_i) - u y) V' :=
        integrableOn_shift_sub hΩ hV'_open.measurableSet hu.1 hV'_in
      have hg_U' : IntegrableOn (fun x => u ((x + v) + h i • e_i) - u (x + v)) U' := by
        rw [← h_pre, IntegrableOn]
        exact ((measurePreserving_add_right volume v).restrict_preimage_emb
          (Homeomorph.addRight v).measurableEmbedding V').integrable_comp_emb
          (Homeomorph.addRight v).measurableEmbedding |>.mpr hg_V'
      exact hg_U'.aestronglyMeasurable.enorm
    calc (∫⁻ x in U', ‖u (x + (h i • e_i + v)) - u x‖ₑ)
        ≤ ∫⁻ x in U', (‖u ((x + v) + h i • e_i) - u (x + v)‖ₑ + ‖u (x + v) - u x‖ₑ) := by
          refine lintegral_mono fun x => ?_
          have h_split : u (x + (h i • e_i + v)) - u x =
              (u ((x + v) + h i • e_i) - u (x + v)) + (u (x + v) - u x) := by
            rw [show x + (h i • e_i + v) = (x + v) + h i • e_i by abel]; ring
          rw [h_split]
          exact enorm_add_le _ _
      _ = (∫⁻ x in U', ‖u ((x + v) + h i • e_i) - u (x + v)‖ₑ) +
            ∫⁻ x in U', ‖u (x + v) - u x‖ₑ := lintegral_add_left' h_meas1 _
      _ ≤ ENNReal.ofReal |h i| * variation Ω u +
            ∑ j ∈ S, ENNReal.ofReal |h j| * variation Ω u := by
          rw [h_tr_eq]
          exact add_le_add h_step1 (ih hr_S)

private theorem lintegral_shift_sub_vector_le {d : ℕ} {Ω U' : Set (E d)}
    (hΩ : IsOpen Ω) (hU'_open : IsOpen U')
    {u : E d → ℝ} (hu : MemBV Ω u) (h : E d)
    (hU'_r : ∀ x ∈ U', ∀ z : E d, ‖z‖ ≤ (d : ℝ) * ‖h‖ → x + z ∈ Ω) :
    (∫⁻ x in U', ‖u (x + h) - u x‖ₑ) ≤
      ENNReal.ofReal ((d : ℝ) * ‖h‖) * variation Ω u := by
  have h_sum_eq : (∑ i : Fin d, h i • (EuclideanSpace.single i 1 : E d)) = h := by
    simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h
  have h_sum_norm : ∑ i : Fin d, |h i| ≤ (d : ℝ) * ‖h‖ := by
    calc ∑ i : Fin d, |h i| ≤ ∑ _i : Fin d, ‖h‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
      _ = (d : ℝ) * ‖h‖ := by simp
  conv_lhs => rw [← h_sum_eq]
  calc (∫⁻ x in U', ‖u (x + ∑ i : Fin d, h i • EuclideanSpace.single i 1) - u x‖ₑ)
      ≤ ∑ i : Fin d, ENNReal.ofReal |h i| * variation Ω u :=
        lintegral_shift_sub_finsetSum_le hΩ hU'_open hu h Finset.univ h_sum_norm hU'_r
    _ = (∑ i : Fin d, ENNReal.ofReal |h i|) * variation Ω u := (Finset.sum_mul _ _ _).symm
    _ ≤ ENNReal.ofReal ((d : ℝ) * ‖h‖) * variation Ω u := by
        gcongr
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal h_sum_norm

private theorem exists_lipschitz_of_contDiff_hasCompactSupport {d : ℕ} {χ : E d → ℝ}
    (hχ_reg : ContDiff ℝ 1 χ) (hχ_comp : HasCompactSupport χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E d, ‖χ x - χ y‖ ≤ L * ‖x - y‖ := by
  have hdf_cont : Continuous (fderiv ℝ χ) := hχ_reg.continuous_fderiv one_ne_zero
  have hdf_comp : HasCompactSupport (fderiv ℝ χ) := hχ_comp.fderiv ℝ
  obtain ⟨L, hL⟩ := hdf_comp.exists_bound_of_continuous hdf_cont
  refine ⟨max L 0, le_max_right _ _, fun x y => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hχ_reg.differentiable one_ne_zero) z)
    (fun z _ => (hL z).trans (le_max_left _ _))
    convex_univ (mem_univ y) (mem_univ x)

/-- A cutoff times an integrable function is in `L¹`. -/
theorem memLp_cutoff_mul {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {χ : E d → ℝ} (hχ_cont : Continuous χ) (hχ_supp : tsupport χ ⊆ Ω)
    (hχ_01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {u : E d → ℝ} (hu : IntegrableOn u Ω) :
    MemLp (fun x => χ x * u x) 1 volume := by
  rw [memLp_one_iff_integrable]
  have hu_ind : Integrable (Ω.indicator u) volume :=
    (integrable_indicator_iff hΩ.measurableSet).mpr hu
  have h_bdd : Integrable (fun x => χ x * Ω.indicator u x) volume :=
    hu_ind.bdd_mul hχ_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hχ_01 x).1]; exact (hχ_01 x).2)
  refine h_bdd.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ω
  · simp [hx]
  · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχ_supp h)
    simp [hχ0]

/-- The `L¹` norm of a cutoff times `u` is bounded by that of `u` on `Ω`. -/
theorem eLpNorm_cutoff_mul_le {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {χ : E d → ℝ} (hχ_cont : Continuous χ) (hχ_supp : tsupport χ ⊆ Ω)
    (hχ_01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {u : E d → ℝ} (hu : IntegrableOn u Ω) :
    eLpNorm (fun x => χ x * u x) 1 volume ≤ eLpNorm u 1 (volume.restrict Ω) := by
  have hf_mem := memLp_cutoff_mul hΩ hχ_cont hχ_supp hχ_01 hu
  rw [eLpNorm_one_eq_lintegral_enorm hf_mem.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable,
    ← lintegral_indicator hΩ.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Ω
  · simp only [indicator_of_mem hx, enorm_mul]
    calc ‖χ x‖ₑ * ‖u x‖ₑ ≤ 1 * ‖u x‖ₑ := by
          gcongr
          rw [Real.enorm_eq_ofReal (hχ_01 x).1, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hχ_01 x).2
      _ = ‖u x‖ₑ := one_mul _
  · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχ_supp h)
    simp [hx, hχ0]

/-- Cutoffs of a sequence with uniformly bounded `L¹` norm and variation are totally bounded
in `L¹`. -/
theorem totallyBounded_cutoff_mul {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {χ : E d → ℝ} (hχ_reg : ContDiff ℝ 1 χ) (hχ_comp : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ω) (hχ_01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {u : ℕ → E d → ℝ} (hu : ∀ k, MemBV Ω (u k))
    {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ k, eLpNorm (u k) 1 (volume.restrict Ω) + variation Ω (u k) ≤ ENNReal.ofReal C) :
    TotallyBounded (Set.range fun k =>
      (memLp_cutoff_mul hΩ hχ_reg.continuous hχ_supp hχ_01 (hu k).1).toLp
        (fun x => χ x * u k x)) := by
  set f : ℕ → E d → ℝ := fun k x => χ x * u k x
  have hf : ∀ k, MemLp (f k) 1 volume :=
    fun k => memLp_cutoff_mul hΩ hχ_reg.continuous hχ_supp hχ_01 (hu k).1
  have hu_lp : ∀ k, eLpNorm (u k) 1 (volume.restrict Ω) ≤ ENNReal.ofReal C :=
    fun k => le_self_add.trans (hC k)
  have hu_var : ∀ k, variation Ω (u k) ≤ ENNReal.ofReal C :=
    fun k => le_add_self.trans (hC k)
  rw [AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz ENNReal.one_ne_top hf]
  refine ⟨?_, ?_, ?_⟩
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Lp.norm_toLp]
    have h_le : eLpNorm (f k) 1 volume ≤ ENNReal.ofReal C :=
      (eLpNorm_cutoff_mul_le hΩ hχ_reg.continuous hχ_supp hχ_01 (hu k).1).trans (hu_lp k)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le).trans
      (ENNReal.toReal_ofReal hC_pos.le).le
  · intro ε hε
    obtain ⟨R₀, hR₀⟩ := hχ_comp.isCompact.isBounded.subset_closedBall (0 : E d)
    set R : ℝ := max R₀ 1
    refine ⟨R, lt_of_lt_of_le one_pos (le_max_right _ _), fun k => ?_⟩
    have h_zero : ∀ x ∈ (Metric.closedBall (0 : E d) R)ᶜ, f k x = 0 := fun x hx => by
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
        hx (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ hmem))
      simp [f, hχ0]
    have hae : f k =ᵐ[volume.restrict (Metric.closedBall (0 : E d) R)ᶜ] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
      exact h_zero x hx
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    exact ENNReal.ofReal_pos.mpr hε
  · intro ε hε
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
      hχ_comp.isCompact.exists_thickening_subset_open hΩ hχ_supp
    obtain ⟨L, hL_nn, hL_lip⟩ := exists_lipschitz_of_contDiff_hasCompactSupport hχ_reg hχ_comp
    set U' : Set (E d) := Metric.thickening (r₀ / 2) (tsupport χ)
    have hU'_open : IsOpen U' := Metric.isOpen_thickening
    have hU'_sub : U' ⊆ Ω :=
      (Metric.thickening_mono (by linarith : r₀ / 2 ≤ r₀) (tsupport χ)).trans hr₀_sub
    set M : ℝ := ((d : ℝ) + L + 1) * C
    have hM_pos : 0 < M := mul_pos (by positivity) hC_pos
    set δ : ℝ := min ((r₀ / 2) / ((d : ℝ) + 1)) ((ε / 2) / M)
    have hδ_pos : 0 < δ := lt_min (div_pos (half_pos hr₀_pos) (by positivity))
      (div_pos (half_pos hε) hM_pos)
    refine ⟨δ, hδ_pos, fun h hh k => ?_⟩
    have hh_r₀ : ((d : ℝ) + 1) * ‖h‖ < r₀ / 2 := by
      rw [mul_comm, ← lt_div_iff₀ (by positivity)]
      exact hh.trans_le (min_le_left _ _)
    have hh_half : ‖h‖ < r₀ / 2 := by
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have : 1 * ‖h‖ ≤ ((d : ℝ) + 1) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      linarith
    have hU'_z : ∀ x ∈ U', ∀ z : E d, ‖z‖ < r₀ / 2 → x + z ∈ Ω := by
      intro x hx z hz
      refine hr₀_sub ?_
      rw [Metric.mem_thickening_iff] at hx ⊢
      rcases hx with ⟨y, hy, hxy⟩
      refine ⟨y, hy, ?_⟩
      calc dist (x + z) y ≤ dist (x + z) x + dist x y := dist_triangle _ _ _
        _ = ‖z‖ + dist x y := by simp [dist_eq_norm]
        _ < r₀ / 2 + r₀ / 2 := add_lt_add hz hxy
        _ = r₀ := add_halves r₀
    have hU'_r : ∀ x ∈ U', ∀ z : E d, ‖z‖ ≤ (d : ℝ) * ‖h‖ → x + z ∈ Ω := fun x hx z hz =>
      hU'_z x hx z (hz.trans_lt (by
        have : (d : ℝ) * ‖h‖ ≤ ((d : ℝ) + 1) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
        linarith))
    have h_meas_diff : AEStronglyMeasurable (fun x => f k (x + h) - f k x) volume :=
      ((hf k).comp_measurePreserving
        (measurePreserving_add_right volume h)).aestronglyMeasurable.sub
        (hf k).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm h_meas_diff]
    have h_out : ∀ x ∉ U', f k (x + h) - f k x = 0 := fun x hx => by
      have hx_not : x ∉ tsupport χ :=
        fun hmem => hx (Metric.self_subset_thickening (half_pos hr₀_pos) (tsupport χ) hmem)
      have hxh_not : x + h ∉ tsupport χ := fun hmem => hx <| by
        rw [Metric.mem_thickening_iff]
        refine ⟨x + h, hmem, ?_⟩
        simpa [dist_eq_norm] using hh_half
      simp [f, image_eq_zero_of_notMem_tsupport hx_not,
        image_eq_zero_of_notMem_tsupport hxh_not]
    have h_ind_eq : (fun x => ‖f k (x + h) - f k x‖ₑ) =
        U'.indicator (fun x => ‖f k (x + h) - f k x‖ₑ) := by
      ext x; by_cases hx : x ∈ U' <;> simp [hx, h_out x]
    rw [h_ind_eq, lintegral_indicator hU'_open.measurableSet]
    have h_pt : ∀ x, ‖f k (x + h) - f k x‖ₑ ≤
        ‖u k (x + h) - u k x‖ₑ + ENNReal.ofReal (L * ‖h‖) * ‖u k x‖ₑ := fun x => by
      have h_split : f k (x + h) - f k x =
          χ (x + h) * (u k (x + h) - u k x) + (χ (x + h) - χ x) * u k x := by
        dsimp [f]; ring
      have h1 : ‖χ (x + h) * (u k (x + h) - u k x)‖ ≤ ‖u k (x + h) - u k x‖ := by
        rw [norm_mul, Real.norm_of_nonneg (hχ_01 (x + h)).1]
        exact (mul_le_mul_of_nonneg_right (hχ_01 (x + h)).2 (norm_nonneg _)).trans (one_mul _).le
      have h2 : ‖χ (x + h) - χ x‖ ≤ L * ‖h‖ := by
        simpa using hL_lip (x + h) x
      calc ‖f k (x + h) - f k x‖ₑ
          ≤ ‖χ (x + h) * (u k (x + h) - u k x)‖ₑ + ‖(χ (x + h) - χ x) * u k x‖ₑ := by
            rw [h_split]; exact enorm_add_le _ _
        _ ≤ ‖u k (x + h) - u k x‖ₑ + ENNReal.ofReal (L * ‖h‖) * ‖u k x‖ₑ := by
            refine add_le_add (enorm_le_iff_norm_le.mpr h1) ?_
            rw [enorm_mul]
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal h2
    have h_meas_u : AEMeasurable (fun x => ‖u k (x + h) - u k x‖ₑ) (volume.restrict U') := by
      have hu_ind : Integrable (Ω.indicator (u k)) volume :=
        (integrable_indicator_iff hΩ.measurableSet).mpr (hu k).1
      have h_sub : IntegrableOn (fun x => Ω.indicator (u k) (x + h) - Ω.indicator (u k) x) U' :=
        ((hu_ind.comp_add_right h).sub hu_ind).integrableOn
      have h_congr : IntegrableOn (fun x => u k (x + h) - u k x) U' := by
        refine h_sub.congr_fun (fun x hx => ?_) hU'_open.measurableSet
        simp [hU'_sub hx, hU'_z x hx h hh_half]
      exact h_congr.aestronglyMeasurable.enorm
    have h_u_norm : (∫⁻ x in U', ‖u k x‖ₑ) ≤ ENNReal.ofReal C := by
      calc (∫⁻ x in U', ‖u k x‖ₑ) ≤ ∫⁻ x in Ω, ‖u k x‖ₑ := lintegral_mono_set hU'_sub
        _ = eLpNorm (u k) 1 (volume.restrict Ω) :=
            (eLpNorm_one_eq_lintegral_enorm (hu k).1.aestronglyMeasurable).symm
        _ ≤ ENNReal.ofReal C := hu_lp k
    have h_main_le : (∫⁻ x in U', ‖f k (x + h) - f k x‖ₑ) ≤ ENNReal.ofReal (M * ‖h‖) := by
      calc (∫⁻ x in U', ‖f k (x + h) - f k x‖ₑ)
          ≤ ∫⁻ x in U', (‖u k (x + h) - u k x‖ₑ + ENNReal.ofReal (L * ‖h‖) * ‖u k x‖ₑ) :=
            lintegral_mono h_pt
        _ = (∫⁻ x in U', ‖u k (x + h) - u k x‖ₑ) +
              ENNReal.ofReal (L * ‖h‖) * ∫⁻ x in U', ‖u k x‖ₑ := by
            rw [lintegral_add_left' h_meas_u, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((d : ℝ) * ‖h‖) * ENNReal.ofReal C +
              ENNReal.ofReal (L * ‖h‖) * ENNReal.ofReal C := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left h_u_norm zero_le)
            exact (lintegral_shift_sub_vector_le hΩ hU'_open (hu k) h hU'_r).trans
              (mul_le_mul_of_nonneg_left (hu_var k) zero_le)
        _ ≤ ENNReal.ofReal (M * ‖h‖) := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [M]
            nlinarith [norm_nonneg h, hC_pos]
    refine h_main_le.trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hε]
    have hh_M : M * ‖h‖ < ε / 2 := by
      rw [mul_comm, ← lt_div_iff₀ hM_pos]
      exact hh.trans_le (min_le_right _ _)
    linarith

end

end AnalysisBase.BoundedVariation
