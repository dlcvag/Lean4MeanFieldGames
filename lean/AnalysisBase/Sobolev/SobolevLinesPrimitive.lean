/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/

import Mathlib

/-!
# One-variable primitives and bump functions for the Sobolev line characterization

Helper results for `AnalysisBase.Sobolev.SobolevLines`, split off from it: integration by parts
for absolutely continuous functions, primitives of locally integrable functions on `ℝ`, a
normalized smooth bump function, and the du Bois-Reymond lemma (a locally integrable function whose
weak derivative vanishes is almost everywhere constant). They live in the nested namespace
`AnalysisBase.Sobolev.SobolevLines`.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal ContDiff Topology

namespace AnalysisBase.Sobolev.SobolevLines

noncomputable section

/-- A function that is in `L^p` (`p ≥ 1`) on every compact set is locally integrable. -/
lemma locallyIntegrable_of_forall_isCompact_memLp
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [LocallyCompactSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : X → ℝ}
    (hf : ∀ K : Set X, IsCompact K → MemLp f p (μ.restrict K)) :
    LocallyIntegrable f μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : Fact (μ K < ⊤) := ⟨hK.measure_lt_top⟩
  exact (hf K hK).integrable hp

/-- The product of a locally integrable function with a continuous compactly supported one is
integrable. -/
lemma integrable_mul_of_locallyIntegrable
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [T2Space X] {μ : Measure X} {f φ : X → ℝ}
    (hf : LocallyIntegrable f μ) (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) μ :=
  hf.integrable_smul_right_of_hasCompactSupport hφ_cont hφ_supp

/-- Integration by parts: if `v` is absolutely continuous on compact intervals with a.e. derivative
`g`, then `∫ v φ' = -∫ g φ` for every compactly supported `C¹` function `φ`. -/
lemma integral_mul_deriv_eq_neg_of_ac
    {v g : ℝ → ℝ}
    (hv_ac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval v a b)
    (hv_deriv : ∀ᵐ t : ℝ ∂volume, HasDerivAt v (g t) t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ t, v t * deriv φ t = -∫ t, g t * φ t := by
  obtain ⟨R, _, hR_sub⟩ := hφ_supp.isCompact.isBounded.subset_ball_lt 0 0
  have hR_Ioo : tsupport φ ⊆ Ioo (-R) R := by
    intro t ht
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using hR_sub ht
  have hab : -R ≤ R := by linarith
  have hibp := (hv_ac (-R) R hab).integral_mul_deriv_eq_deriv_mul
    hφ.contDiffOn.absolutelyContinuousOnInterval
  have hφ_R : φ R = 0 := image_eq_zero_of_notMem_tsupport fun h => (hR_Ioo h).2.ne rfl
  have hφ_negR : φ (-R) = 0 := image_eq_zero_of_notMem_tsupport fun h => (hR_Ioo h).1.ne' rfl
  have h_lhs : (∫ t in (-R)..R, v t * deriv φ t) = ∫ t, v t * deriv φ t := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have ht_not : t ∉ tsupport (deriv φ) := fun h =>
      ht (Ioo_subset_Ioc_self (hR_Ioo (tsupport_deriv_subset h)))
    simp [image_eq_zero_of_notMem_tsupport ht_not]
  have h_congr : (∫ t in (-R)..R, deriv v t * φ t) = ∫ t in (-R)..R, g t * φ t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hv_deriv] with t ht _ using by rw [ht.deriv]
  have h_rhs : (∫ t in (-R)..R, g t * φ t) = ∫ t, g t * φ t := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have ht_not : t ∉ tsupport φ := fun h => ht (Ioo_subset_Ioc_self (hR_Ioo h))
    simp [image_eq_zero_of_notMem_tsupport ht_not]
  rw [← h_lhs, hibp, hφ_R, hφ_negR, mul_zero, mul_zero, sub_zero, zero_sub, h_congr, h_rhs]

/-- The primitive `t ↦ ∫₀ᵗ g` of a function `g : ℝ → ℝ`. -/
def primitive1D (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, g s

/-- The primitive of a locally integrable function is absolutely continuous on every compact
interval. -/
lemma absolutelyContinuousOnInterval_primitive1D {g : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (a b : ℝ) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (primitive1D g) a b := by
  let A := min (0 : ℝ) a
  let B := max (0 : ℝ) b
  have hAB : A ≤ B := (min_le_left 0 a).trans (le_max_left 0 b)
  have h0_mem : (0 : ℝ) ∈ uIcc A B := by
    rw [uIcc_of_le hAB]
    exact ⟨min_le_left 0 a, le_max_left 0 b⟩
  have hsub : uIcc a b ⊆ uIcc A B := by
    rw [uIcc_of_le hab, uIcc_of_le hAB]
    exact Icc_subset_Icc (min_le_right 0 a) (le_max_right 0 b)
  have h_int : IntervalIntegrable g volume A B :=
    intervalIntegrable_iff.mpr
      ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  exact (h_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) h0_mem).mono hsub

/-- The primitive of a locally integrable function on `ℝ` is continuous. -/
lemma continuous_primitive1D {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    Continuous (primitive1D g) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hab : t - 1 ≤ t + 1 := by linarith
  have h_cont : ContinuousOn (primitive1D g) (uIcc (t - 1) (t + 1)) :=
    (absolutelyContinuousOnInterval_primitive1D hg (t - 1) (t + 1) hab).continuousOn
  rw [uIcc_of_le hab] at h_cont
  exact (h_cont t ⟨by linarith, by linarith⟩).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- The primitive of a locally integrable function `g` has derivative `g t` at almost every `t`
(Lebesgue differentiation). -/
lemma ae_hasDerivAt_primitive1D {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ t : ℝ ∂volume, HasDerivAt (primitive1D g) (g t) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with t ht using ht 0

/-- A smooth compactly supported function `η` with zero integral is the derivative of a smooth
compactly supported function `H`. -/
lemma exists_contDiff_hasCompactSupport_deriv_eq {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) (hη_int : ∫ s, η s = 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ deriv H = η := by
  obtain ⟨R, _, hR_sub⟩ := hη_supp.isCompact.isBounded.subset_ball_lt 0 0
  have hR_Ioo : tsupport η ⊆ Ioo (-R) R := by
    intro t ht
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using hR_sub ht
  have hη0 : ∀ t, t ∉ Ioo (-R) R → η t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hR_Ioo h)
  let H : ℝ → ℝ := fun t => ∫ s in (-R)..t, η s
  have hηc : Continuous η := hη.continuous
  have hderiv : ∀ t, HasDerivAt H (η t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hηc.intervalIntegrable _ _)
      (hηc.stronglyMeasurableAtFilter _ _) hηc.continuousAt
  have hderiv_eq : deriv H = η := funext fun t => (hderiv t).deriv
  have hH_smooth : ContDiff ℝ ∞ H :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hderiv t).differentiableAt, hderiv_eq ▸ hη⟩
  have h_left : ∀ t, t ≤ -R → H t = 0 := by
    intro t ht
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_ge ht] at hs
    exact hη0 s fun h => h.1.not_ge hs.2
  have h_right : ∀ t, R ≤ t → H t = 0 := by
    intro t ht
    dsimp [H]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hηc.intervalIntegrable (-R) R) (hηc.intervalIntegrable R t)]
    have h1 : ∫ s in (-R)..R, η s = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
          hη0 s fun h => hs (mem_Ioc.mpr ⟨h.1, h.2.le⟩),
        hη_int]
    have h2 : ∫ s in R..t, η s = 0 := by
      refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ht] at hs
      exact hη0 s fun h => h.2.not_ge hs.1
    rw [h1, h2, add_zero]
  have hsupp : Function.support H ⊆ Icc (-R) R := by
    intro t ht
    rw [mem_Icc]
    exact ⟨by by_contra h; exact ht (h_left t (le_of_not_ge h)),
      by by_contra h; exact ht (h_right t (le_of_not_ge h))⟩
  exact ⟨H, hH_smooth, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp,
    hderiv_eq⟩

/-- A standard smooth bump function on `ℝ` with inner radius `1/2` and outer radius `1`. -/
def stdBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The standard bump function on `ℝ`, normalized to have integral one. -/
def normBump1D : ℝ → ℝ :=
  stdBump1D.normed volume

/-- The normalized bump on `ℝ` is smooth. -/
lemma contDiff_normBump1D : ContDiff ℝ ∞ normBump1D :=
  stdBump1D.contDiff_normed

/-- The normalized bump on `ℝ` has compact support. -/
lemma hasCompactSupport_normBump1D : HasCompactSupport normBump1D :=
  stdBump1D.hasCompactSupport_normed

/-- The normalized bump on `ℝ` has integral equal to one. -/
lemma integral_normBump1D : ∫ s, normBump1D s = 1 :=
  stdBump1D.integral_normed

/-- A constant multiple of the normalized bump on `ℝ` has compact support. -/
lemma hasCompactSupport_const_mul_normBump1D (α : ℝ) :
    HasCompactSupport (fun s : ℝ => α * normBump1D s) :=
  hasCompactSupport_normBump1D.mul_left

attribute [irreducible] normBump1D

/-- A locally integrable `w : ℝ → ℝ` with `∫ w φ' = 0` for all compactly supported `C¹` functions
`φ` is almost everywhere constant (du Bois-Reymond lemma). -/
lemma ae_eq_const_of_integral_mul_deriv_eq_zero {w : ℝ → ℝ}
    (hw : LocallyIntegrable w volume)
    (hw_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ t, w t * deriv φ t = 0) :
    ∃ c : ℝ, w =ᵐ[volume] fun _ => c := by
  let c : ℝ := ∫ s, w s * normBump1D s
  refine ⟨c, ?_⟩
  have h_orth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ t, η t • (w t - c) = 0 := by
    intro η hη hη_supp
    let α : ℝ := ∫ s, η s
    let η0 : ℝ → ℝ := fun s => η s - α * normBump1D s
    have hη0_smooth : ContDiff ℝ ∞ η0 := hη.sub (contDiff_const.mul contDiff_normBump1D)
    have hη0_supp : HasCompactSupport η0 :=
      hη_supp.sub (hasCompactSupport_const_mul_normBump1D α)
    have hη_int : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hη_supp
    have hρ_int : Integrable normBump1D volume :=
      contDiff_normBump1D.continuous.integrable_of_hasCompactSupport hasCompactSupport_normBump1D
    have hη0_int : ∫ s, η0 s = 0 := by
      dsimp [η0, α]
      rw [integral_sub hη_int (hρ_int.const_mul _), integral_const_mul, integral_normBump1D,
        mul_one, sub_self]
    obtain ⟨H, hH_smooth, hH_supp, hH_deriv⟩ :=
      exists_contDiff_hasCompactSupport_deriv_eq hη0_smooth hη0_supp hη0_int
    have h0 := hw_zero H (hH_smooth.of_le (by simp)) hH_supp
    rw [hH_deriv] at h0
    have hwη := integrable_mul_of_locallyIntegrable hw hη.continuous hη_supp
    have hwρ := integrable_mul_of_locallyIntegrable hw contDiff_normBump1D.continuous
      hasCompactSupport_normBump1D
    have h_split : (∫ t, w t * η0 t) = (∫ t, w t * η t) - α * c := by
      have heq : (fun t => w t * η0 t) = fun t => w t * η t - α * (w t * normBump1D t) := by
        ext t; dsimp [η0]; ring
      rw [heq, integral_sub hwη (hwρ.const_mul α), integral_const_mul]
    have h_wc : ∫ t, η t • (w t - c) = (∫ t, w t * η t) - α * c := by
      have heq : (fun t => η t • (w t - c)) = fun t => w t * η t - c * η t := by
        ext t; simp [smul_eq_mul]; ring
      rw [heq, integral_sub hwη (hη_int.const_mul c), integral_const_mul]
      dsimp [α]; ring
    linarith
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hw.sub (locallyIntegrable_const c)) h_orth
  filter_upwards [hae] with t ht using sub_eq_zero.mp ht

end
end AnalysisBase.Sobolev.SobolevLines
