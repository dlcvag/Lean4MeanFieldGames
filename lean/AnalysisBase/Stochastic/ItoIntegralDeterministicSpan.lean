/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoExponentialMemLp

/-! # Itô integrals of deterministic integrands lie in the closed span of the increments

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 6.2 (Lemmas 6.2.3 and
6.2.4), where the Itô integral `∫_0^T h dB` of a deterministic `h ∈ L²[0, T]` is used as an
element of the closed linear span, in `L²(P)`, of the values `B_s`, `s ≤ T`.

The truncated samples of `h` on shifted grids are deterministic step functions that approximate
`h` in `L²[0, T]` (`AnalysisBase.Stochastic.exists_gridErr_tendsto_zero`, as in the proof of
`AnalysisBase.Stochastic.IsFilteredPreBrownianReal.memLp_exp_itoIntegral`). The Itô integral of
the step function `∑ₖ 1_{[aₖ, bₖ)} cₖ` is `∑ₖ cₖ (B_{bₖ} - B_{aₖ})`
(`AnalysisBase.Stochastic.itoIntegral_sum_indicator_Ico_mul_ae_eq`), and by the Itô isometry the
integrals of the samples converge to `∫_0^T h dB` in `L²(P)`
(`AnalysisBase.Stochastic.tendsto_itoIntegral`). The orthogonality statement follows by the
Cauchy–Schwarz inequality in `L²(P)`.

## Main results

* `AnalysisBase.Stochastic.exists_sum_indicator_Ico_mul_sub_eLpNorm_lt`: a measurable
  `g ∈ L²[0, T]` is within `ε` in `L²[0, T]` of a step function `∑_k 1_{[a_k, b_k)} c_k` with
  `a_k ≤ b_k ≤ T`.
* `AnalysisBase.Stochastic.exists_sum_mul_sub_eLpNorm_itoIntegral_sub_lt`: `∫_0^T h dB` is within
  `ε` in `L²(P)` of a linear combination `∑ᵢ cᵢ (B_{bᵢ} - B_{aᵢ})` with `aᵢ ≤ bᵢ ≤ T`.
* `AnalysisBase.Stochastic.integral_mul_itoIntegral_eq_zero_of_forall`: a square integrable `ξ`
  with `E[ξ B_s] = 0` for all `s ≤ T` has `E[ξ ∫_0^T h dB] = 0`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Truncated grid samples of a deterministic function

The next six lemmas are copies of private lemmas of `AnalysisBase.Stochastic.ItoExponentialMemLp`
(the grid lemmas there are themselves those of `AnalysisBase.Stochastic.GridSumLimit`). -/

/-- A deterministic square integrable integrand `(t, ω) ↦ g t` is in `V(0, T)`: it is jointly
measurable, adapted, and square integrable on `[0, T] × Ω` for a probability measure `P`.
(Copied from `memV_of_deterministic` in `AnalysisBase.Stochastic.ItoExponentialMemLp`.) -/
private lemma memV_of_deterministic_span {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    Measurable (Function.uncurry fun t (_ : Ω) ↦ g t) ∧ Adapted ℱ (fun t (_ : Ω) ↦ g t) ∧
      MemLp (Function.uncurry fun t (_ : Ω) ↦ g t) 2 ((timeVolume 0 T).prod P) :=
  ⟨hgm.comp measurable_fst, fun _ ↦ measurable_const,
    hg.comp_measurePreserving measurePreserving_fst⟩

/-- The square of the extended norm of a real number. (Copied from `enorm_sq_eq_ofReal_sq` in
`AnalysisBase.Stochastic.ItoExponentialMemLp`.) -/
private lemma enorm_sq_eq_ofReal_sq_span (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- Almost every time of `timeVolume S T` lies in `[S, T)`: the measure lives on `[S, T]`, and the
end point `T` is Lebesgue-null. (Copied from `ae_mem_Ico_timeVolume_exp` in
`AnalysisBase.Stochastic.ItoExponentialMemLp`.) -/
private lemma ae_mem_Ico_timeVolume_span (S T : ℝ≥0) : ∀ᵐ t ∂(timeVolume S T), t ∈ Ico S T := by
  have h1 : ∀ᵐ t ∂(timeVolume S T), t ∈ Icc S T := ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ t ∂(timeVolume S T), t ≠ T := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    rw [measurableEmbedding_coe_nnreal'.comap_apply, image_singleton]
    exact measure_singleton _
  filter_upwards [h1, h2] with t ht1 ht2
  exact ⟨ht1.1, lt_of_le_of_ne ht1.2 ht2⟩

/-- A time `t ∈ [S, T)` lies in the `k`-th cell `[θ + k δ, θ + (k + 1) δ)` of the shifted grid,
clamped into `[S, T]`, exactly when `k = ⌊(t - θ) / δ⌋`. (Copied from
`mem_Ico_clampTimeIcc_iff_exp` in `AnalysisBase.Stochastic.ItoExponentialMemLp`.) -/
private lemma mem_Ico_clampTimeIcc_iff_span {S T t : ℝ≥0} (ht : t ∈ Ico S T) {δ : ℝ}
    (hδ : 0 < δ) (θ : ℝ) (k : ℤ) :
    t ∈ Ico (clampTimeIcc S T (θ + k * δ)) (clampTimeIcc S T (θ + (k + 1) * δ)) ↔
      ⌊((t : ℝ) - θ) / δ⌋ = k := by
  rw [mem_Ico, clampTimeIcc_le_iff ht, lt_clampTimeIcc_iff ht, Int.floor_eq_iff, le_div_iff₀ hδ,
    div_lt_iff₀ hδ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- At a time of `[S, T)`, the grid sample is the sum over the cells of the grid of the indicator
of the cell times the truncated process at the left end of the cell (`0` outside `[S, T]`).
(Copied from `gridSample_eq_sum_exp` in `AnalysisBase.Stochastic.ItoExponentialMemLp`.) -/
private lemma gridSample_eq_sum_span {Ω : Type*} {S T t : ℝ≥0} (ht : t ∈ Ico S T) {M δ θ : ℝ}
    (hδ : 0 < δ) (f : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    gridSample S T M δ θ f t ω =
      ∑ k ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉,
        (Ico (clampTimeIcc S T (θ + k * δ)) (clampTimeIcc S T (θ + (k + 1) * δ))).indicator 1 t *
          extendByZero S T (fun r ω ↦ max (-M) (min M (f r ω))) (θ + k * δ) ω := by
  have hS : (S : ℝ) ≤ t := NNReal.coe_le_coe.2 ht.1
  have hT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht.2.le
  have hk₀ : ⌊((t : ℝ) - θ) / δ⌋ ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉ := by
    rw [Finset.mem_Icc]
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le),
      (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)).trans
        (Int.floor_le_ceil _)⟩
  rw [Finset.sum_eq_single_of_mem _ hk₀]
  · rw [indicator_of_mem ((mem_Ico_clampTimeIcc_iff_span ht hδ θ _).2 rfl), Pi.one_apply,
      one_mul]
    rfl
  · intro k _ hk
    rw [indicator_of_notMem (fun h ↦ hk ((mem_Ico_clampTimeIcc_iff_span ht hδ θ k).1 h).symm),
      zero_mul]

/-- Truncating a real number at the level `M` gives a number of absolute value at most `|M|`.
(Copied from `abs_max_neg_min_le` in `AnalysisBase.Stochastic.ItoExponentialMemLp`.) -/
private lemma abs_max_neg_min_le_span (M x : ℝ) : |max (-M) (min M x)| ≤ |M| := by
  rw [abs_le]
  exact ⟨(neg_le_neg (le_abs_self M)).trans (le_max_left _ _),
    max_le (neg_le_abs M) ((min_le_left _ _).trans (le_abs_self M))⟩

/-! ### Approximation by linear combinations of increments -/

/-- **Step functions are dense in `L²[0, T]`**: for a measurable `g ∈ L²[0, T]` and `ε > 0` there
are times `a_k ≤ b_k ≤ T` and values `c_k` with `‖g - ∑_{k ∈ I} 1_{[a_k, b_k)} c_k‖_{L²[0, T]} < ε`:
a truncated grid sample of `g`, as in `AnalysisBase.Stochastic.exists_gridErr_tendsto_zero`. -/
theorem exists_sum_indicator_Ico_mul_sub_eLpNorm_lt {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    (hg : MemLp g 2 (timeVolume 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (a b : ℤ → ℝ≥0) (c : ℤ → ℝ), (∀ k, a k ≤ b k ∧ b k ≤ T) ∧
      eLpNorm (fun t ↦ g t - ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 t * c k) 2
        (timeVolume 0 T) < ENNReal.ofReal ε := by
  have hg2' : ∫⁻ t, ‖g t‖ₑ ^ 2 ∂(timeVolume 0 T) < ∞ := by
    simp_rw [enorm_sq_eq_ofReal_sq_span]
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨M, δ, θ, hδ, herr, -⟩ := exists_gridErr_tendsto_zero (Ω := Unit) (Ω' := Unit)
    (P := Measure.dirac ()) (P' := Measure.dirac ()) (α := Unit) (α' := Empty)
    (S := fun _ ↦ 0) (T := fun _ ↦ T) (S' := Empty.elim) (T' := Empty.elim)
    (f := fun _ r _ ↦ g r) (f' := Empty.elim)
    (fun _ ↦ hgm.comp measurable_fst) (fun e ↦ e.elim)
    (fun _ ↦ by rw [lintegral_dirac]; exact hg2') (fun e ↦ e.elim)
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℝ≥0 → ℝ,
      s = fun n t ↦ gridSample 0 T (M n) (δ n) (θ n) (fun r (_ : Unit) ↦ g r) t () :=
    ⟨_, rfl⟩
  have hsm : ∀ n, Measurable (s n) := by
    intro n
    have hf : Measurable (Function.uncurry fun r (_ : Unit) ↦ g r) := hgm.comp measurable_fst
    rw [hs_def]
    exact (measurable_gridSample (S := 0) (T := T) (M := M n) (δ := δ n) (θ := θ n)
      hf).of_uncurry_right
  have hs : ∀ n, MemLp (s n) 2 (timeVolume 0 T) := fun n ↦
    MemLp.of_bound (hsm n).aestronglyMeasurable |M n| (ae_of_all _ fun t ↦ by
      simp only [Real.norm_eq_abs, hs_def]
      exact abs_extendByZero_le (abs_nonneg _) (fun r _ ↦ abs_max_neg_min_le_span _ _) _ _)
  have hlim : Tendsto (fun n ↦ ∫ t, (s n t - g t) ^ 2 ∂(timeVolume 0 T)) atTop (𝓝 0) := by
    have hgrid : ∀ n, gridErr 0 T (M n) (δ n) (θ n) (fun r (_ : Unit) ↦ g r)
        (Measure.dirac ()) = ENNReal.ofReal (∫ t, (s n t - g t) ^ 2 ∂(timeVolume 0 T)) := by
      intro n
      have hi : Integrable (fun t ↦ (s n t - g t) ^ 2) (timeVolume 0 T) :=
        ((hs n).sub hg).integrable_sq
      rw [gridErr, lintegral_dirac,
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun t ↦ ?_
      rw [hs_def]
      exact enorm_sq_eq_ofReal_sq_span _
    have h1 := Tendsto.congr hgrid (herr ())
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2.congr fun n ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (pow_pos hε 2))).exists
  -- the `n`-th sample is a step function: the cells `[a k, b k)` and the values `c k` on them
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℝ≥0, a = fun k : ℤ ↦ clampTimeIcc 0 T (θ n + k * δ n) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ → ℝ≥0, b = fun k : ℤ ↦ clampTimeIcc 0 T (θ n + (k + 1) * δ n) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℝ, c = fun k : ℤ ↦ extendByZero 0 T
      (fun r (_ : Unit) ↦ max (-M n) (min (M n) (g r))) (θ n + k * δ n) () := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ℤ,
      I = Finset.Icc ⌊(((0 : ℝ≥0) : ℝ) - θ n) / δ n⌋ ⌈((T : ℝ) - θ n) / δ n⌉ := ⟨_, rfl⟩
  have hab : ∀ k, a k ≤ b k := by
    intro k
    rw [ha, hb]
    exact clampTimeIcc_mono 0 T (by have := hδ n; linarith)
  have hbT : ∀ k, b k ≤ T := by
    intro k
    rw [hb]
    exact clampTimeIcc_le zero_le _
  have hae : (fun t ↦ s n t) =ᵐ[timeVolume 0 T]
      fun t ↦ ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 t * c k := by
    filter_upwards [ae_mem_Ico_timeVolume_span 0 T] with t ht
    simp only [hs_def, ha, hb, hc, hI]
    exact gridSample_eq_sum_span ht (hδ n) (fun r (_ : Unit) ↦ g r) ()
  refine ⟨I, a, b, c, fun k ↦ ⟨hab k, hbT k⟩, ?_⟩
  -- the error is the `L²` norm of `s n - g`, whose square is less than `ε ^ 2`
  have hcongr : (fun t ↦ g t - ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 t * c k) =ᵐ[timeVolume 0 T]
      -fun t ↦ s n t - g t := by
    filter_upwards [hae] with t ht
    simp only [Pi.neg_apply, ← ht, neg_sub]
  rw [eLpNorm_congr_ae hcongr, eLpNorm_neg]
  have hi : Integrable (fun t ↦ (s n t - g t) ^ 2) (timeVolume 0 T) :=
    ((hs n).sub hg).integrable_sq
  have hsq : eLpNorm (fun t ↦ s n t - g t) 2 (timeVolume 0 T) ^ 2 < ENNReal.ofReal ε ^ 2 := by
    have hm : AEStronglyMeasurable (fun t ↦ s n t - g t) (timeVolume 0 T) :=
      ((hs n).sub hg).aestronglyMeasurable
    rw [eLpNorm_two_sq_eq_lintegral hm,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_pow hε.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 2)).2 hn
  exact lt_of_pow_lt_pow_left' 2 hsq

/-- **Step approximation of the Itô integral of a measurable deterministic integrand**: for a real
Brownian motion `B` for `ℱ` and a measurable `g ∈ L²[0, T]`, `∫_0^T g dB` is within `ε` in
`L²(P)` of `∑_{k ∈ I} c_k (B_{b_k} - B_{a_k})`, with `a_k ≤ b_k ≤ T`: the Itô integral of a
truncated grid sample of `g`, close to `g` in `L²[0, T]`. -/
private lemma exists_finset_sum_mul_sub_eLpNorm_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    (hg : MemLp g 2 (timeVolume 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (a b : ℤ → ℝ≥0) (c : ℤ → ℝ), (∀ k, a k ≤ b k ∧ b k ≤ T) ∧
      eLpNorm (fun ω ↦ itoIntegral B ℱ P 0 T (fun t _ ↦ g t) ω -
        ∑ k ∈ I, c k * (B (b k) ω - B (a k) ω)) 2 P < ENNReal.ofReal ε := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hgm', hga, hg2⟩ := memV_of_deterministic_span (ℱ := ℱ) (P := P) hgm hg
  -- the truncated samples of `g` on shifted grids approximate `g` in `L²[0, T]`
  have hg2' : ∫⁻ t, ‖g t‖ₑ ^ 2 ∂(timeVolume 0 T) < ∞ := by
    simp_rw [enorm_sq_eq_ofReal_sq_span]
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨M, δ, θ, hδ, herr, -⟩ := exists_gridErr_tendsto_zero (Ω := Unit) (Ω' := Unit)
    (P := Measure.dirac ()) (P' := Measure.dirac ()) (α := Unit) (α' := Empty)
    (S := fun _ ↦ 0) (T := fun _ ↦ T) (S' := Empty.elim) (T' := Empty.elim)
    (f := fun _ r _ ↦ g r) (f' := Empty.elim)
    (fun _ ↦ hgm.comp measurable_fst) (fun e ↦ e.elim)
    (fun _ ↦ by rw [lintegral_dirac]; exact hg2') (fun e ↦ e.elim)
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℝ≥0 → ℝ,
      s = fun n t ↦ gridSample 0 T (M n) (δ n) (θ n) (fun r (_ : Unit) ↦ g r) t () :=
    ⟨_, rfl⟩
  have hsm : ∀ n, Measurable (s n) := by
    intro n
    have hf : Measurable (Function.uncurry fun r (_ : Unit) ↦ g r) := hgm.comp measurable_fst
    rw [hs_def]
    exact (measurable_gridSample (S := 0) (T := T) (M := M n) (δ := δ n) (θ := θ n)
      hf).of_uncurry_right
  have hs : ∀ n, MemLp (s n) 2 (timeVolume 0 T) := fun n ↦
    MemLp.of_bound (hsm n).aestronglyMeasurable |M n| (ae_of_all _ fun t ↦ by
      simp only [Real.norm_eq_abs, hs_def]
      exact abs_extendByZero_le (abs_nonneg _) (fun r _ ↦ abs_max_neg_min_le_span _ _) _ _)
  have hlim : Tendsto (fun n ↦ ∫ t, (s n t - g t) ^ 2 ∂(timeVolume 0 T)) atTop (𝓝 0) := by
    have hgrid : ∀ n, gridErr 0 T (M n) (δ n) (θ n) (fun r (_ : Unit) ↦ g r)
        (Measure.dirac ()) = ENNReal.ofReal (∫ t, (s n t - g t) ^ 2 ∂(timeVolume 0 T)) := by
      intro n
      have hi : Integrable (fun t ↦ (s n t - g t) ^ 2) (timeVolume 0 T) :=
        ((hs n).sub hg).integrable_sq
      rw [gridErr, lintegral_dirac,
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun t ↦ ?_
      rw [hs_def]
      exact enorm_sq_eq_ofReal_sq_span _
    have h1 := Tendsto.congr hgrid (herr ())
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2.congr fun n ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  -- the Itô integrals of the samples converge to `∫ g dB` in `L²(P)`
  have hV := fun n ↦ memV_of_deterministic_span (ℱ := ℱ) (P := P) (hsm n) (hs n)
  have hcollapse : ∀ F : ℝ≥0 → ℝ,
      ∫ _ : Ω, ∫ t, F t ∂(timeVolume 0 T) ∂P = ∫ t, F t ∂(timeVolume 0 T) := by
    intro F
    simp
  have hconv : Tendsto (fun n ↦ itoIntegral B ℱ P 0 T (fun t _ ↦ s n t)) atTop
      (𝓝 (itoIntegral B ℱ P 0 T (fun t _ ↦ g t))) := by
    refine tendsto_itoIntegral hB (fun n ↦ (hV n).1) (fun n ↦ (hV n).2.1) (fun n ↦ (hV n).2.2)
      hgm' hga hg2 ?_
    simpa only [hcollapse] using hlim
  obtain ⟨n, hn⟩ := (((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hconv).eventually
    (eventually_lt_nhds (ENNReal.ofReal_pos.2 hε))).exists
  -- the `n`-th sample is a step function: the cells `[a k, b k)` and the values `c k` on them
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℝ≥0, a = fun k : ℤ ↦ clampTimeIcc 0 T (θ n + k * δ n) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ → ℝ≥0, b = fun k : ℤ ↦ clampTimeIcc 0 T (θ n + (k + 1) * δ n) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℝ, c = fun k : ℤ ↦ extendByZero 0 T
      (fun r (_ : Unit) ↦ max (-M n) (min (M n) (g r))) (θ n + k * δ n) () := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ℤ,
      I = Finset.Icc ⌊(((0 : ℝ≥0) : ℝ) - θ n) / δ n⌋ ⌈((T : ℝ) - θ n) / δ n⌉ := ⟨_, rfl⟩
  have hab : ∀ k, a k ≤ b k := by
    intro k
    rw [ha, hb]
    exact clampTimeIcc_mono 0 T (by have := hδ n; linarith)
  have hbT : ∀ k, b k ≤ T := by
    intro k
    rw [hb]
    exact clampTimeIcc_le zero_le _
  have hae : (fun t ↦ s n t) =ᵐ[timeVolume 0 T]
      fun t ↦ ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 t * c k := by
    filter_upwards [ae_mem_Ico_timeVolume_span 0 T] with t ht
    simp only [hs_def, ha, hb, hc, hI]
    exact gridSample_eq_sum_span ht (hδ n) (fun r (_ : Unit) ↦ g r) ()
  have heq : itoIntegral B ℱ P 0 T (fun t _ ↦ s n t) =
      itoIntegral B ℱ P 0 T (fun t _ ↦ ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 t * c k) :=
    itoIntegral_congr_ae (Measure.quasiMeasurePreserving_fst.ae_eq_comp hae)
  have hstep := itoIntegral_sum_indicator_Ico_mul_ae_eq hB I a b c hab hbT
  rw [← heq] at hstep
  refine ⟨I, a, b, c, fun k ↦ ⟨hab k, hbT k⟩, ?_⟩
  rw [eLpNorm_sub_comm] at hn
  refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hn
  filter_upwards [hstep] with ω hω
  rw [Pi.sub_apply, hω]

/-- A sum over a finite set of integers, as a sum over `Fin` of its cardinality. -/
private lemma finset_sum_eq_sum_fin_span (I : Finset ℤ) (g : ℤ → ℝ) :
    ∑ k ∈ I, g k = ∑ i : Fin I.card, g (I.equivFin.symm i) :=
  (Finset.sum_coe_sort I g).symm.trans (I.equivFin.symm.sum_comp fun k : I ↦ g k).symm

/-- **The Itô integral of a deterministic integrand is a limit of linear combinations of
increments**: for a real Brownian motion `B` for `ℱ` and a deterministic `h ∈ L²[0, T]`, for every
`ε > 0` there are times `aᵢ ≤ bᵢ ≤ T` and coefficients `cᵢ` such that
`∫_0^T h dB - ∑ᵢ cᵢ (B_{bᵢ} - B_{aᵢ})` has `L²(P)` norm less than `ε`. -/
theorem exists_sum_mul_sub_eLpNorm_itoIntegral_sub_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {h : ℝ≥0 → ℝ}
    (hh : MemLp h 2 (timeVolume 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (a b : Fin k → ℝ≥0) (c : Fin k → ℝ), (∀ i, a i ≤ b i ∧ b i ≤ T) ∧
      eLpNorm (fun ω ↦ itoIntegral B ℱ P 0 T (fun t _ ↦ h t) ω -
        ∑ i, c i * (B (b i) ω - B (a i) ω)) 2 P < ENNReal.ofReal ε := by
  -- a measurable version `h'` of `h` has the same Itô integral
  have hhm := hh.aestronglyMeasurable
  obtain ⟨h', hh'm, hh', hI⟩ : ∃ h' : ℝ≥0 → ℝ, Measurable h' ∧ MemLp h' 2 (timeVolume 0 T) ∧
      itoIntegral B ℱ P 0 T (fun t _ ↦ h t) = itoIntegral B ℱ P 0 T (fun t _ ↦ h' t) :=
    ⟨hhm.mk h, hhm.stronglyMeasurable_mk.measurable, hh.ae_eq hhm.ae_eq_mk,
      itoIntegral_congr_ae (Measure.quasiMeasurePreserving_fst.ae_eq_comp hhm.ae_eq_mk)⟩
  rw [hI]
  obtain ⟨I, a, b, c, habT, hlt⟩ := exists_finset_sum_mul_sub_eLpNorm_lt hB hh'm hh' hε
  refine ⟨I.card, fun i ↦ a (I.equivFin.symm i), fun i ↦ b (I.equivFin.symm i),
    fun i ↦ c (I.equivFin.symm i), fun i ↦ habT _, ?_⟩
  refine lt_of_eq_of_lt (congrArg (eLpNorm · 2 P) (funext fun ω ↦ ?_)) hlt
  rw [finset_sum_eq_sum_fin_span I]

/-! ### Orthogonality -/

/-- The inner product of `L²(P)` as the integral of a product. (Copied from
`inner_eq_integral_mul` in `AnalysisBase.Stochastic.GaussianSpace`.) -/
private lemma inner_eq_integral_mul_span {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (f g : Lp ℝ 2 P) : inner ℝ f g = ∫ ω, f ω * g ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply]

/-- **Orthogonality to a Brownian motion passes to its Itô integrals of deterministic
integrands**: for a real Brownian motion `B` for `ℱ`, a deterministic `h ∈ L²[0, T]` and a square
integrable `ξ` with `E[ξ B_s] = 0` for every `s ≤ T`, `E[ξ ∫_0^T h dB] = 0`. -/
theorem integral_mul_itoIntegral_eq_zero_of_forall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {h : ℝ≥0 → ℝ}
    (hh : MemLp h 2 (timeVolume 0 T)) {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P)
    (hξB : ∀ s ≤ T, ∫ ω, ξ ω * B s ω ∂P = 0) :
    ∫ ω, ξ ω * itoIntegral B ℱ P 0 T (fun t _ ↦ h t) ω ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Y, hY⟩ : ∃ Y : Lp ℝ 2 P, Y = itoIntegral B ℱ P 0 T (fun t _ ↦ h t) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖hξ.toLp ξ‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ norm_nonneg _
  have hint : ∀ s, Integrable (fun ω ↦ ξ ω * B s ω) P := fun s ↦
    hξ.integrable_mul (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  rw [← hY]
  -- `|E[ξ Y]| < ε` for every `ε > 0`
  have key : ∀ ε > 0, |∫ ω, ξ ω * Y ω ∂P| < ε := by
    intro ε hε
    have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
    obtain ⟨k, a, b, c, habT, hlt⟩ := exists_sum_mul_sub_eLpNorm_itoIntegral_sub_lt hB hh hε'
    rw [← hY] at hlt
    -- the linear combination `S` of increments, and `D = Y - S`
    obtain ⟨S, hS_def⟩ : ∃ S : Ω → ℝ, S = fun ω ↦ ∑ i, c i * (B (b i) ω - B (a i) ω) :=
      ⟨_, rfl⟩
    have hS : MemLp S 2 P := by
      rw [hS_def]
      exact memLp_finsetSum _ fun i _ ↦ (hB.memLp_inc (a i) (b i)).const_mul (c i)
    have hD : MemLp (fun ω ↦ Y ω - S ω) 2 P := (Lp.memLp Y).sub hS
    -- `ξ` is orthogonal to `S`
    have hξS : ∫ ω, ξ ω * S ω ∂P = 0 := by
      have hterm : ∀ i, ∫ ω, ξ ω * (c i * (B (b i) ω - B (a i) ω)) ∂P = 0 := by
        intro i
        have hfun : (fun ω ↦ ξ ω * (c i * (B (b i) ω - B (a i) ω))) =
            fun ω ↦ c i * (ξ ω * B (b i) ω - ξ ω * B (a i) ω) := by
          funext ω
          ring
        rw [hfun, integral_const_mul, integral_sub (hint _) (hint _), hξB _ (habT i).2,
          hξB _ ((habT i).1.trans (habT i).2), sub_zero, mul_zero]
      have hiint : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          Integrable (fun ω ↦ ξ ω * (c i * (B (b i) ω - B (a i) ω))) P := fun i _ ↦
        hξ.integrable_mul ((hB.memLp_inc (a i) (b i)).const_mul (c i))
      rw [hS_def]
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ hiint]
      exact Finset.sum_eq_zero fun i _ ↦ hterm i
    -- so `E[ξ Y] = E[ξ D]`
    have hsplit : ∫ ω, ξ ω * Y ω ∂P = ∫ ω, ξ ω * (Y ω - S ω) ∂P + ∫ ω, ξ ω * S ω ∂P := by
      have h1 : Integrable (fun ω ↦ ξ ω * (Y ω - S ω)) P := hξ.integrable_mul hD
      have h2 : Integrable (fun ω ↦ ξ ω * S ω) P := hξ.integrable_mul hS
      rw [← integral_add h1 h2]
      congr 1
      funext ω
      ring
    -- the Cauchy–Schwarz inequality in `L²(P)`
    have hinner : ∫ ω, ξ ω * (Y ω - S ω) ∂P = inner ℝ (hξ.toLp ξ) (hD.toLp _) := by
      rw [inner_eq_integral_mul_span]
      refine integral_congr_ae ?_
      filter_upwards [hξ.coeFn_toLp, hD.coeFn_toLp] with ω h1 h2
      rw [h1, h2]
    have hDlt : (eLpNorm (fun ω ↦ Y ω - S ω) 2 P).toReal < ε / (C + 1) := by
      refine ENNReal.toReal_lt_of_lt_ofReal ?_
      rw [hS_def]
      exact hlt
    rw [hsplit, hξS, add_zero, hinner]
    calc |inner ℝ (hξ.toLp ξ) (hD.toLp _)| ≤ ‖hξ.toLp ξ‖ * ‖hD.toLp _‖ :=
          abs_real_inner_le_norm _ _
      _ = C * (eLpNorm (fun ω ↦ Y ω - S ω) 2 P).toReal := by rw [Lp.norm_toLp _ hD, hC]
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hDlt.le hC0
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  by_contra hne
  exact lt_irrefl _ (key _ (abs_pos.2 hne))

end AnalysisBase.Stochastic
