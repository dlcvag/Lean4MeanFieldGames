/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.SDEPicardConvergence
import AnalysisBase.Stochastic.GridSampleApprox

/-! # The random variables (4.3.1) are square integrable

Øksendal, *Stochastic Differential Equations*, Lemma 4.3.2, uses the random variables
`exp(∫_0^T h dB - ½ ∫_0^T h² dt)` of (4.3.1), for a deterministic `h ∈ L²[0, T]`. This file shows
that each of them has an `ℱ_T`-measurable version and is in `L²(P)`, for a real Brownian motion
`B` for the filtration `ℱ`.

The Itô integral has an `ℱ_T`-measurable version (Theorem 3.2.1 (iv)), and so has its exponential.
For the second moment, `h` is approximated in `L²[0, T]` by its truncated samples `s_n` on shifted
grids (`AnalysisBase.Stochastic.exists_gridErr_tendsto_zero`), which are deterministic step
functions. The Itô integral of a step function `∑ₖ 1_{[aₖ, bₖ)} cₖ` is `∑ₖ cₖ (B_{bₖ} - B_{aₖ})`, a
Gaussian random variable, with mean `0` and, by the Itô isometry, variance `∫ s_n²`, so that
`E[exp(2 ∫ s_n dB)] = exp(2 ∫ s_n²)`. By the Itô isometry, `∫ s_n dB → ∫ h dB` in `L²(P)`, so a
subsequence converges almost surely, and Fatou's lemma bounds `E[exp(2 ∫ h dB)]`.

## Main results

* `AnalysisBase.Stochastic.itoIntegral_sum_indicator_Ico_mul_ae_eq`: the Itô integral of the
  deterministic step function `∑ₖ 1_{[aₖ, bₖ)} cₖ` is `∑ₖ cₖ (B_{bₖ} - B_{aₖ})`.
* `AnalysisBase.Stochastic.hasGaussianLaw_sum_mul_sub_of_isGaussianProcess`: a linear combination
  of increments of a Gaussian process is Gaussian.
* `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.memLp_exp_itoIntegral`: for a deterministic
  `h ∈ L²[0, T]`, `exp(∫_0^T h dB - ½ ∫_0^T h² dt)` has an `ℱ_T`-measurable version and is in
  `L²(P)`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Deterministic step functions -/

/-- **The Itô integral of a deterministic step function**: for a Brownian motion `B` for `ℱ` and
times `aₖ ≤ bₖ ≤ T`, `∫_0^T ∑ₖ 1_{[aₖ, bₖ)}(s) cₖ dB_s = ∑ₖ cₖ (B_{bₖ} - B_{aₖ})` almost surely. -/
theorem itoIntegral_sum_indicator_Ico_mul_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {ι : Type*} (I : Finset ι)
    (a b : ι → ℝ≥0) (c : ι → ℝ) (hab : ∀ k, a k ≤ b k) (hb : ∀ k, b k ≤ T) :
    itoIntegral B ℱ P 0 T (fun s _ ↦ ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 s * c k) =ᵐ[P]
      fun ω ↦ ∑ k ∈ I, c k * (B (b k) ω - B (a k) ω) := by
  -- the generators `1_{[aₖ, bₖ)}`, with the constant coefficient `1`
  let gen : ι → ElementaryGen ℱ 0 T := fun k ↦
    { a := a k, b := b k, e := fun _ ↦ 1, le_a := zero_le, a_le_b := hab k, b_le := hb k,
      measurable_e := measurable_const, bounded_e := ⟨1, fun _ ↦ by simp⟩ }
  let φ : ElementaryGen ℱ 0 T →₀ ℝ := ∑ k ∈ I, Finsupp.single (gen k) (c k)
  have hsum : ∀ x : ElementaryGen ℱ 0 T → ℝ,
      (φ.sum fun g c ↦ c * x g) = ∑ k ∈ I, c k * x (gen k) := by
    intro x
    rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    exact Finset.sum_congr rfl fun k _ ↦ Finsupp.sum_single_index (zero_mul _)
  have hproc : (fun s ω ↦ φ.sum fun g c ↦ c * g.process s ω) =
      fun s _ ↦ ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 s * c k := by
    funext s ω
    rw [hsum fun g ↦ g.process s ω]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [gen, ElementaryGen.process, mul_comm]
  have hI := itoIntegral_elementary hB φ
  rw [hproc] at hI
  filter_upwards [hI] with ω hω
  rw [hω, hsum fun g ↦ g.e ω * (B g.b ω - B g.a ω)]
  simp [gen]

/-- **A linear combination of increments of a Gaussian process is Gaussian**: for a real Gaussian
process `B`, `∑ₖ cₖ (B_{bₖ} - B_{aₖ})` has a Gaussian law. -/
theorem hasGaussianLaw_sum_mul_sub_of_isGaussianProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsGaussianProcess B P) {ι : Type*} (I : Finset ι)
    (a b : ι → ℝ≥0) (c : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ k ∈ I, c k * (B (b k) ω - B (a k) ω)) P := by
  classical
  have hY : IsGaussianProcess (fun k ω ↦ c k * (B (b k) ω - B (a k) ω)) P := by
    refine hB.of_isGaussianProcess fun k ↦ ⟨{a k, b k},
      { toFun := fun x ↦ c k * (x ⟨b k, by simp⟩ - x ⟨a k, by simp⟩)
        map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun m x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      fun ω ↦ ?_⟩
    simp [Finset.restrict]
  exact hY.hasGaussianLaw_fun_sum (I := I)

/-! ### Deterministic integrands -/

/-- A deterministic square integrable integrand `(t, ω) ↦ g t` is in `V(0, T)`: it is jointly
measurable, adapted, and square integrable on `[0, T] × Ω` for a probability measure `P`. -/
private lemma memV_of_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    Measurable (Function.uncurry fun t (_ : Ω) ↦ g t) ∧ Adapted ℱ (fun t (_ : Ω) ↦ g t) ∧
      MemLp (Function.uncurry fun t (_ : Ω) ↦ g t) 2 ((timeVolume 0 T).prod P) :=
  ⟨hgm.comp measurable_fst, fun _ ↦ measurable_const,
    hg.comp_measurePreserving measurePreserving_fst⟩

/-- The square of the extended norm of a real number. -/
private lemma enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- **Exponential moments by approximation.** Let `g` be a deterministic integrand in `L²[0, T]`,
approximated in `L²[0, T]` by deterministic integrands `s n` whose Itô integrals are Gaussian. Then
`E[exp(2 ∫_0^T g dB)] < ∞`: each `∫ s n dB` has mean `0` and variance `∫ (s n)²`, so
`E[exp(2 ∫ s n dB)] = exp(2 ∫ (s n)²)`, and Fatou's lemma passes the bound to an almost surely
convergent subsequence. -/
private lemma lintegral_exp_two_mul_itoIntegral_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    (hg : MemLp g 2 (timeVolume 0 T)) {s : ℕ → ℝ≥0 → ℝ} (hsm : ∀ n, Measurable (s n))
    (hs : ∀ n, MemLp (s n) 2 (timeVolume 0 T))
    (hsG : ∀ n, HasGaussianLaw (itoIntegral B ℱ P 0 T (fun t _ ↦ s n t)) P)
    (hlim : Tendsto (fun n ↦ ∫ t, (s n t - g t) ^ 2 ∂(timeVolume 0 T)) atTop (𝓝 0)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * itoIntegral B ℱ P 0 T (fun t _ ↦ g t) ω)) ∂P < ∞ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hgm', hga, hg2⟩ := memV_of_deterministic (ℱ := ℱ) (P := P) hgm hg
  have hV := fun n ↦ memV_of_deterministic (ℱ := ℱ) (P := P) (hsm n) (hs n)
  have hcollapse : ∀ F : ℝ≥0 → ℝ,
      ∫ _ : Ω, ∫ t, F t ∂(timeVolume 0 T) ∂P = ∫ t, F t ∂(timeVolume 0 T) := by
    intro F
    simp
  -- the Itô integrals converge in `L²(P)`
  have hconv : Tendsto (fun n ↦ itoIntegral B ℱ P 0 T (fun t _ ↦ s n t)) atTop
      (𝓝 (itoIntegral B ℱ P 0 T (fun t _ ↦ g t))) := by
    refine tendsto_itoIntegral hB (fun n ↦ (hV n).1) (fun n ↦ (hV n).2.1) (fun n ↦ (hV n).2.2)
      hgm' hga hg2 ?_
    simpa only [hcollapse] using hlim
  -- a subsequence converges almost surely
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  -- the exponential moments of the approximations are bounded
  set C : ℝ := 2 + 2 * ∫ t, g t ^ 2 ∂(timeVolume 0 T) with hC
  have hbound : ∀ n, ∫ t, (s n t - g t) ^ 2 ∂(timeVolume 0 T) ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * itoIntegral B ℱ P 0 T (fun t _ ↦ s n t) ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (2 * C)) := by
    intro n hn
    have hG := hsG n
    have hmean : ∫ ω, itoIntegral B ℱ P 0 T (fun t _ ↦ s n t) ω ∂P = 0 :=
      integral_itoIntegral hB (hV n).1 (hV n).2.1 (hV n).2.2
    have hsq : ∫ ω, itoIntegral B ℱ P 0 T (fun t _ ↦ s n t) ω ^ 2 ∂P =
        ∫ t, s n t ^ 2 ∂(timeVolume 0 T) :=
      (integral_sq_itoIntegral hB (hV n).1 (hV n).2.1 (hV n).2.2).trans (hcollapse _)
    have hvar : Var[itoIntegral B ℱ P 0 T (fun t _ ↦ s n t); P] =
        ∫ t, s n t ^ 2 ∂(timeVolume 0 T) :=
      (variance_of_integral_eq_zero hG.aemeasurable hmean).trans hsq
    have hlaw : HasLaw (itoIntegral B ℱ P 0 T (fun t _ ↦ s n t))
        (gaussianReal (P[itoIntegral B ℱ P 0 T (fun t _ ↦ s n t)])
          (Var[itoIntegral B ℱ P 0 T (fun t _ ↦ s n t); P].toNNReal)) P :=
      ⟨hG.aemeasurable, hG.map_eq_gaussianReal⟩
    have hmgf := mgf_gaussianReal hlaw 2
    have hint : Integrable
        (fun ω ↦ Real.exp (2 * itoIntegral B ℱ P 0 T (fun t _ ↦ s n t) ω)) P := by
      rw [← mgf_pos_iff, hmgf]
      exact Real.exp_pos _
    have hval : ∫ ω, Real.exp (2 * itoIntegral B ℱ P 0 T (fun t _ ↦ s n t) ω) ∂P =
        Real.exp (2 * ∫ t, s n t ^ 2 ∂(timeVolume 0 T)) := by
      change mgf _ P 2 = _
      rw [hmgf, hmean, Real.coe_toNNReal _ (variance_nonneg _ _), hvar]
      congr 1
      ring
    have hle : ∫ t, s n t ^ 2 ∂(timeVolume 0 T) ≤ C := by
      have hi1 : Integrable (fun t ↦ 2 * (s n t - g t) ^ 2) (timeVolume 0 T) :=
        ((hs n).sub hg).integrable_sq.const_mul 2
      have hi2 : Integrable (fun t ↦ 2 * g t ^ 2) (timeVolume 0 T) :=
        hg.integrable_sq.const_mul 2
      have h1 : ∫ t, s n t ^ 2 ∂(timeVolume 0 T) ≤
          ∫ t, (2 * (s n t - g t) ^ 2 + 2 * g t ^ 2) ∂(timeVolume 0 T) := by
        refine integral_mono (hs n).integrable_sq (hi1.add hi2) fun t ↦ ?_
        nlinarith [sq_nonneg (s n t - g t - g t)]
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at h1
      rw [hC]
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hval]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (Real.exp (2 * x)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hev : ∀ᶠ i in atTop, ∫ t, (s (ns i) t - g t) ^ 2 ∂(timeVolume 0 T) ≤ 1 :=
    hns.tendsto_atTop.eventually (hlim.eventually (ge_mem_nhds one_pos))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * itoIntegral B ℱ P 0 T (fun t _ ↦ g t) ω)) ∂P
      = ∫⁻ ω, liminf (fun i ↦ ENNReal.ofReal (Real.exp (2 * itoIntegral B ℱ P 0 T
          (fun t _ ↦ s (ns i) t) ω))) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        exact (((hcont.tendsto _).comp hω).liminf_eq).symm
    _ ≤ liminf (fun i ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * itoIntegral B ℱ P 0 T
          (fun t _ ↦ s (ns i) t) ω)) ∂P) atTop :=
        lintegral_liminf_le' fun i ↦
          hcont.measurable.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable
    _ ≤ ENNReal.ofReal (Real.exp (2 * C)) :=
        liminf_le_of_frequently_le' (hev.mono fun i hi ↦ hbound _ hi).frequently
    _ < ∞ := ENNReal.ofReal_lt_top

/-! ### Truncated grid samples of a deterministic function

The truncated samples of a deterministic function on a shifted grid are deterministic step
functions. The next three lemmas are those of `AnalysisBase.Stochastic.GridSumLimit`, where they
are private. -/

/-- Almost every time of `timeVolume S T` lies in `[S, T)`: the measure lives on `[S, T]`, and the
end point `T` is Lebesgue-null. -/
private lemma ae_mem_Ico_timeVolume_exp (S T : ℝ≥0) : ∀ᵐ t ∂(timeVolume S T), t ∈ Ico S T := by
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
clamped into `[S, T]`, exactly when `k = ⌊(t - θ) / δ⌋`. -/
private lemma mem_Ico_clampTimeIcc_iff_exp {S T t : ℝ≥0} (ht : t ∈ Ico S T) {δ : ℝ} (hδ : 0 < δ)
    (θ : ℝ) (k : ℤ) :
    t ∈ Ico (clampTimeIcc S T (θ + k * δ)) (clampTimeIcc S T (θ + (k + 1) * δ)) ↔
      ⌊((t : ℝ) - θ) / δ⌋ = k := by
  rw [mem_Ico, clampTimeIcc_le_iff ht, lt_clampTimeIcc_iff ht, Int.floor_eq_iff, le_div_iff₀ hδ,
    div_lt_iff₀ hδ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- At a time of `[S, T)`, the grid sample is the sum over the cells of the grid of the indicator
of the cell times the truncated process at the left end of the cell (`0` outside `[S, T]`). -/
private lemma gridSample_eq_sum_exp {Ω : Type*} {S T t : ℝ≥0} (ht : t ∈ Ico S T) {M δ θ : ℝ}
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
  · rw [indicator_of_mem ((mem_Ico_clampTimeIcc_iff_exp ht hδ θ _).2 rfl), Pi.one_apply, one_mul]
    rfl
  · intro k _ hk
    rw [indicator_of_notMem (fun h ↦ hk ((mem_Ico_clampTimeIcc_iff_exp ht hδ θ k).1 h).symm),
      zero_mul]

/-- Truncating a real number at the level `M` gives a number of absolute value at most `|M|`. -/
private lemma abs_max_neg_min_le (M x : ℝ) : |max (-M) (min M x)| ≤ |M| := by
  rw [abs_le]
  exact ⟨(neg_le_neg (le_abs_self M)).trans (le_max_left _ _),
    max_le (neg_le_abs M) ((min_le_left _ _).trans (le_abs_self M))⟩

/-! ### The random variables (4.3.1) -/

/-- **The random variables (4.3.1) are in `L²(ℱ_T, P)`** (Øksendal, Lemma 4.3.2, which says that
their linear span is dense there): for a real Brownian motion `B` for `ℱ` and a deterministic
`h ∈ L²[0, T]`, the random variable `exp(∫_0^T h(t) dB_t - ½ ∫_0^T h(t)² dt)` is almost surely
equal to an `ℱ_T`-measurable one, and has a finite second moment. -/
theorem IsFilteredPreBrownianReal.memLp_exp_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {h : ℝ≥0 → ℝ}
    (hh : MemLp h 2 (timeVolume 0 T)) :
    AEStronglyMeasurable[ℱ T] (fun ω ↦ Real.exp (itoIntegral B ℱ P 0 T (fun t _ ↦ h t) ω -
      (1 / 2) * ∫ t, h t ^ 2 ∂(timeVolume 0 T))) P ∧
    MemLp (fun ω ↦ Real.exp (itoIntegral B ℱ P 0 T (fun t _ ↦ h t) ω -
      (1 / 2) * ∫ t, h t ^ 2 ∂(timeVolume 0 T))) 2 P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  -- a measurable version `h'` of `h` has the same Itô integral
  have hhm := hh.aestronglyMeasurable
  have hh'm : Measurable (hhm.mk h) := hhm.stronglyMeasurable_mk.measurable
  have hh' : MemLp (hhm.mk h) 2 (timeVolume 0 T) := hh.ae_eq hhm.ae_eq_mk
  have hI : itoIntegral B ℱ P 0 T (fun t _ ↦ h t) =
      itoIntegral B ℱ P 0 T (fun t _ ↦ hhm.mk h t) :=
    itoIntegral_congr_ae (Measure.quasiMeasurePreserving_fst.ae_eq_comp hhm.ae_eq_mk)
  rw [hI]
  generalize (1 / 2) * ∫ t, h t ^ 2 ∂(timeVolume 0 T) = κ
  generalize hhm.mk h = h' at hh'm hh'
  obtain ⟨hm', ha', hL'⟩ := memV_of_deterministic (ℱ := ℱ) (P := P) hh'm hh'
  have hX : AEStronglyMeasurable[ℱ T] (itoIntegral B ℱ P 0 T (fun t _ ↦ h' t)) P :=
    aestronglyMeasurable_itoIntegral hB hm' ha' hL'
  refine ⟨Real.continuous_exp.comp_aestronglyMeasurable (hX.sub aestronglyMeasurable_const), ?_⟩
  -- the truncated samples of `h'` on shifted grids approximate `h'` in `L²[0, T]`
  have hh'2 : ∫⁻ t, ‖h' t‖ₑ ^ 2 ∂(timeVolume 0 T) < ∞ := by
    simp_rw [enorm_sq_eq_ofReal_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal hh'.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨M, δ, θ, hδ, herr, -⟩ := exists_gridErr_tendsto_zero (Ω := Unit) (Ω' := Unit)
    (P := Measure.dirac ()) (P' := Measure.dirac ()) (α := Unit) (α' := Empty)
    (S := fun _ ↦ 0) (T := fun _ ↦ T) (S' := Empty.elim) (T' := Empty.elim)
    (f := fun _ r _ ↦ h' r) (f' := Empty.elim)
    (fun _ ↦ hh'm.comp measurable_fst) (fun e ↦ e.elim)
    (fun _ ↦ by rw [lintegral_dirac]; exact hh'2) (fun e ↦ e.elim)
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℝ≥0 → ℝ,
      s = fun n t ↦ gridSample 0 T (M n) (δ n) (θ n) (fun r (_ : Unit) ↦ h' r) t () :=
    ⟨_, rfl⟩
  have hsm : ∀ n, Measurable (s n) := by
    intro n
    have hf : Measurable (Function.uncurry fun r (_ : Unit) ↦ h' r) := hh'm.comp measurable_fst
    rw [hs_def]
    exact (measurable_gridSample (S := 0) (T := T) (M := M n) (δ := δ n) (θ := θ n)
      hf).of_uncurry_right
  have hs : ∀ n, MemLp (s n) 2 (timeVolume 0 T) := fun n ↦
    MemLp.of_bound (hsm n).aestronglyMeasurable |M n| (ae_of_all _ fun t ↦ by
      simp only [Real.norm_eq_abs, hs_def]
      exact abs_extendByZero_le (abs_nonneg _) (fun r _ ↦ abs_max_neg_min_le _ _) _ _)
  have hlim : Tendsto (fun n ↦ ∫ t, (s n t - h' t) ^ 2 ∂(timeVolume 0 T)) atTop (𝓝 0) := by
    have hgrid : ∀ n, gridErr 0 T (M n) (δ n) (θ n) (fun r (_ : Unit) ↦ h' r)
        (Measure.dirac ()) = ENNReal.ofReal (∫ t, (s n t - h' t) ^ 2 ∂(timeVolume 0 T)) := by
      intro n
      have hi : Integrable (fun t ↦ (s n t - h' t) ^ 2) (timeVolume 0 T) :=
        ((hs n).sub hh').integrable_sq
      rw [gridErr, lintegral_dirac,
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun t ↦ ?_
      rw [hs_def]
      exact enorm_sq_eq_ofReal_sq _
    have h1 := Tendsto.congr hgrid (herr ())
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2.congr fun n ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsG : ∀ n, HasGaussianLaw (itoIntegral B ℱ P 0 T (fun t _ ↦ s n t)) P := by
    intro n
    -- the cells `[a k, b k)` of the grid and the values `c k` of the sample on them
    obtain ⟨a, ha⟩ : ∃ a : ℤ → ℝ≥0, a = fun k : ℤ ↦ clampTimeIcc 0 T (θ n + k * δ n) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ → ℝ≥0, b = fun k : ℤ ↦ clampTimeIcc 0 T (θ n + (k + 1) * δ n) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ → ℝ, c = fun k : ℤ ↦ extendByZero 0 T
        (fun r (_ : Unit) ↦ max (-M n) (min (M n) (h' r))) (θ n + k * δ n) () := ⟨_, rfl⟩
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
      filter_upwards [ae_mem_Ico_timeVolume_exp 0 T] with t ht
      simp only [hs_def, ha, hb, hc, hI]
      exact gridSample_eq_sum_exp ht (hδ n) (fun r (_ : Unit) ↦ h' r) ()
    have heq : itoIntegral B ℱ P 0 T (fun t _ ↦ s n t) =
        itoIntegral B ℱ P 0 T (fun t _ ↦ ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 t * c k) :=
      itoIntegral_congr_ae (Measure.quasiMeasurePreserving_fst.ae_eq_comp hae)
    rw [heq]
    exact (hasGaussianLaw_sum_mul_sub_of_isGaussianProcess hB.isGaussianProcess I a b c).congr
      (itoIntegral_sum_indicator_Ico_mul_ae_eq hB I a b c hab hbT).symm
  -- `E[exp(2 ∫ h' dB)] < ∞`
  have hlt := lintegral_exp_two_mul_itoIntegral_lt_top hB hh'm hh' hsm hs hsG hlim
  have hXm : AEStronglyMeasurable (itoIntegral B ℱ P 0 T (fun t _ ↦ h' t)) P :=
    Lp.aestronglyMeasurable _
  have hint : Integrable
      (fun ω ↦ Real.exp (2 * itoIntegral B ℱ P 0 T (fun t _ ↦ h' t) ω)) P := by
    refine ⟨Real.continuous_exp.comp_aestronglyMeasurable (hXm.const_mul 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact hlt
  have hexp : AEStronglyMeasurable
      (fun ω ↦ Real.exp (itoIntegral B ℱ P 0 T (fun t _ ↦ h' t) ω - κ)) P :=
    Real.continuous_exp.comp_aestronglyMeasurable (hXm.sub aestronglyMeasurable_const)
  rw [memLp_two_iff_integrable_sq hexp]
  refine (hint.const_mul (Real.exp (-2 * κ))).congr (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [← Real.exp_add, sq, ← Real.exp_add]
  ring_nf

end AnalysisBase.Stochastic
