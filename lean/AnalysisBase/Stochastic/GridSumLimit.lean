/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.GridSum
import AnalysisBase.Stochastic.ItoIntegralW

/-! # Grid sums converge to the integrals

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 5.3.1 (weak uniqueness of
solutions of stochastic differential equations). Its proof moves laws between probability spaces
through grid sums (`AnalysisBase.Stochastic.gridSum`): a grid sum is the same measurable function
of finitely many values of the paths on both spaces, so it has the same law on both, and equality
of laws passes to limits in probability. This file proves the two limits that argument needs.
Along levels `M_N`, meshes `δ_N > 0` and shifts `θ_N` for which the truncated grid samples
approximate the process `f` in `L²(dt ⊗ P)` (`gridErr → 0`):

* against a Brownian path, the grid sums converge in probability to the Itô integral
  `∫_S^T f dB` of Øksendal (3.3.1). The grid sum is, almost surely, the integral of an explicit
  elementary process, whose process is the grid sample, and the grid samples approximate `f` in
  probability by Markov's inequality;
* against the path `t ↦ t`, they converge in probability to the time integral `∫_S^T f dt`. The
  grid sum is then the time integral of the grid sample, and the Cauchy–Schwarz and Markov
  inequalities bound the error.

## Main results

* `AnalysisBase.Stochastic.tendstoInMeasure_gridSum_itoIntegralW`: grid sums against a Brownian
  motion converge in probability to the Itô integral.
* `AnalysisBase.Stochastic.tendstoInMeasure_gridSum_integral`: grid sums against the time
  converge in probability to the time integral.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### The cells of the grid -/

/-- Almost every time of `timeVolume S T` lies in `[S, T)`: the measure lives on `[S, T]`, and the
end point `T` is Lebesgue-null. -/
private lemma ae_mem_Ico_timeVolume' (S T : ℝ≥0) : ∀ᵐ t ∂(timeVolume S T), t ∈ Ico S T := by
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
private lemma mem_Ico_clampTimeIcc_iff' {S T t : ℝ≥0} (ht : t ∈ Ico S T) {δ : ℝ} (hδ : 0 < δ)
    (θ : ℝ) (k : ℤ) :
    t ∈ Ico (clampTimeIcc S T (θ + k * δ)) (clampTimeIcc S T (θ + (k + 1) * δ)) ↔
      ⌊((t : ℝ) - θ) / δ⌋ = k := by
  rw [mem_Ico, clampTimeIcc_le_iff ht, lt_clampTimeIcc_iff ht, Int.floor_eq_iff, le_div_iff₀ hδ,
    div_lt_iff₀ hδ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **A time of `[S, T)` lies in exactly one cell of a grid sum.** Summing `1_{[a_k, b_k)}(t) c_k`
over the cells of a grid sum, where `[a_k, b_k)` is the `k`-th cell clamped into `[S, T]`, gives
the value `c_k` of the cell `k = ⌊(t - θ) / δ⌋` that contains `t`. -/
private lemma sum_indicator_gridCell_mul {S T t : ℝ≥0} (ht : t ∈ Ico S T) {δ : ℝ} (hδ : 0 < δ)
    (θ : ℝ) (c : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉,
      (Ico (clampTimeIcc S T (θ + k * δ)) (clampTimeIcc S T (θ + (k + 1) * δ))).indicator 1 t *
        c k = c ⌊((t : ℝ) - θ) / δ⌋ := by
  have hS : (S : ℝ) ≤ t := NNReal.coe_le_coe.2 ht.1
  have hT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht.2.le
  have hk₀ : ⌊((t : ℝ) - θ) / δ⌋ ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉ := by
    rw [Finset.mem_Icc]
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le),
      (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)).trans
        (Int.floor_le_ceil _)⟩
  rw [Finset.sum_eq_single_of_mem _ hk₀]
  · rw [indicator_of_mem ((mem_Ico_clampTimeIcc_iff' ht hδ θ _).2 rfl), Pi.one_apply, one_mul]
  · intro k _ hk
    rw [indicator_of_notMem (fun h ↦ hk ((mem_Ico_clampTimeIcc_iff' ht hδ θ k).1 h).symm),
      zero_mul]

/-- At a time of `[S, T)`, the grid sample is the sum over the cells of the grid of the indicator
of the cell times the truncated process at the left end of the cell (`0` outside `[S, T]`). -/
private lemma gridSample_eq_sum {Ω : Type*} {S T t : ℝ≥0} (ht : t ∈ Ico S T) {M δ θ : ℝ}
    (hδ : 0 < δ) (f : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    gridSample S T M δ θ f t ω =
      ∑ k ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉,
        (Ico (clampTimeIcc S T (θ + k * δ)) (clampTimeIcc S T (θ + (k + 1) * δ))).indicator 1 t *
          extendByZero S T (fun r ω ↦ max (-M) (min M (f r ω))) (θ + k * δ) ω := by
  rw [sum_indicator_gridCell_mul ht hδ θ
    (fun k ↦ extendByZero S T (fun r ω ↦ max (-M) (min M (f r ω))) (θ + k * δ) ω)]
  rfl

/-! ### Markov's inequality along a sequence -/

/-- **Markov's inequality along a sequence**: if `∫⁻ X_N dP → 0`, then `P{c ≤ X_N} → 0` for every
`c ≠ 0, ∞`. -/
private lemma tendsto_measure_le_of_tendsto_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ N, AEMeasurable (X N) P)
    (h : Tendsto (fun N ↦ ∫⁻ ω, X N ω ∂P) atTop (𝓝 0)) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    Tendsto (fun N ↦ P {ω | c ≤ X N ω}) atTop (𝓝 0) := by
  have h2 := ENNReal.Tendsto.div_const h (Or.inr hc0)
  rw [ENNReal.zero_div] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun N ↦ meas_ge_le_lintegral_div (hX N) hc0 hc

/-- The squared error `∫_S^T |f^{M, δ, θ}_t - f_t|² dt` of the grid sample is measurable in `ω`,
for a jointly measurable `f`. -/
private lemma measurable_lintegral_gridSample_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S T : ℝ≥0} {M δ θ : ℝ} {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) :
    Measurable fun ω ↦ ∫⁻ t, ‖gridSample S T M δ θ f t ω - f t ω‖ₑ ^ 2 ∂(timeVolume S T) := by
  have h : Measurable fun z : ℝ≥0 × Ω ↦ ‖gridSample S T M δ θ f z.1 z.2 - f z.1 z.2‖ₑ ^ 2 :=
    ((measurable_gridSample hfm).sub hfm).enorm.pow_const 2
  exact h.lintegral_prod_left'

/-! ### The Itô integral -/

/-- The square of the extended norm of a real number. -/
private lemma enorm_sq_eq_ofReal' (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- Truncating a real number at the level `M` gives a number of absolute value at most `|M|`. -/
private lemma abs_truncate_le (M x : ℝ) : |max (-M) (min M x)| ≤ |M| :=
  abs_le.2 ⟨(neg_le_neg (le_abs_self M)).trans (le_max_left _ _),
    max_le (neg_le_abs M) ((min_le_left _ _).trans (le_abs_self M))⟩

/-- The truncation of an adapted process at a level `M` is adapted. -/
private lemma adapted_truncate {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f) (M : ℝ) :
    Adapted ℱ fun r ω ↦ max (-M) (min M (f r ω)) :=
  fun t ↦ measurable_const.max (measurable_const.min (hfa t))

/-- For an adapted process `f`, the extension by zero at a real time `x` is measurable for the
`σ`-algebra at `x` clamped into `[S, T]`: it is `f x` if `x ∈ [S, T]`, and `0` otherwise. -/
private lemma measurable_extendByZero_clampTimeIcc' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f) (x : ℝ) :
    Measurable[ℱ (clampTimeIcc S T x)] (extendByZero S T f x) := by
  by_cases hx : x ∈ Icc (S : ℝ) T
  · have he : extendByZero S T f x = f x.toNNReal := funext fun ω ↦ extendByZero_of_mem f hx ω
    rw [clampTimeIcc_of_mem hx, he]
    exact hfa _
  · have he : extendByZero S T f x = fun _ ↦ 0 := funext fun ω ↦ extendByZero_of_notMem f hx ω
    rw [he]
    exact measurable_const

/-- The generator of the `k`-th cell of the shifted grid `θ + δℤ` for the process `f` truncated at
the level `M`: the truncated process at `θ + k δ` (`0` if `θ + k δ ∉ [S, T]`) on the cell
`[θ + k δ, θ + (k + 1) δ)` clamped into `[S, T]`. -/
private noncomputable def gridSumGen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f)
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (k : ℤ) : ElementaryGen ℱ S T where
  a := clampTimeIcc S T (θ + k * δ)
  b := clampTimeIcc S T (θ + (k + 1) * δ)
  e := extendByZero S T (fun r ω ↦ max (-M) (min M (f r ω))) (θ + k * δ)
  le_a := le_clampTimeIcc S T _
  a_le_b := clampTimeIcc_mono S T (by linarith)
  b_le := clampTimeIcc_le hST _
  measurable_e := measurable_extendByZero_clampTimeIcc' (adapted_truncate hfa M) _
  bounded_e := ⟨|M|, fun ω ↦ abs_extendByZero_le (abs_nonneg M)
    (fun t ω ↦ abs_truncate_le M (f t ω)) _ ω⟩

/-- The elementary process of the grid: the sum of the generators of the cells of a grid sum. -/
private noncomputable def gridSumElem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f)
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ElementaryGen ℱ S T →₀ ℝ :=
  ∑ k ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉,
    Finsupp.single (gridSumGen hST hfa M hδ θ k) 1

/-- At a time of `[S, T)`, the process of the elementary process of the grid is the grid sample. -/
private lemma gridSumElem_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f)
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) {t : ℝ≥0} (ht : t ∈ Ico S T) (ω : Ω) :
    ((gridSumElem hST hfa M hδ θ).sum fun g c ↦ c * g.process t ω) =
      gridSample S T M δ θ f t ω := by
  rw [gridSumElem, ← Finsupp.sum_finsetSum_index
    (h := fun (g : ElementaryGen ℱ S T) (c : ℝ) ↦ c * g.process t ω)
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), gridSample_eq_sum ht hδ f ω]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.sum_single_index
    (h := fun (g : ElementaryGen ℱ S T) (c : ℝ) ↦ c * g.process t ω) (zero_mul _)]
  exact one_mul _

/-- The integral against `W` of the elementary process of the grid is, almost surely, the grid sum
against `W`. -/
private lemma elementaryIntegral_gridSumElem_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal W ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hfa : Adapted ℱ f) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    elementaryIntegral W ℱ P S T (gridSumElem hST hfa M hδ θ) =ᵐ[P]
      fun ω ↦ gridSum S T M δ θ (fun r ↦ f r ω) (fun r ↦ W r ω) := by
  filter_upwards [elementaryIntegral_ae_eq hW (gridSumElem hST hfa M hδ θ)] with ω hω
  rw [hω, gridSumElem, ← Finsupp.sum_finsetSum_index
    (h := fun (g : ElementaryGen ℱ S T) (c : ℝ) ↦ c * (g.e ω * (W g.b ω - W g.a ω)))
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), gridSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.sum_single_index
    (h := fun (g : ElementaryGen ℱ S T) (c : ℝ) ↦ c * (g.e ω * (W g.b ω - W g.a ω))) (zero_mul _)]
  exact one_mul _

/-- **Grid sums against a Brownian motion converge to the Itô integral.** For a real Brownian
motion `W` for `ℱ` and a jointly measurable adapted process `f`, along levels `M_N`, meshes
`δ_N > 0` and shifts `θ_N` for which the truncated grid samples approximate `f` in `L²(dt ⊗ P)`,
the grid sums `∑_k f^{M_N}(θ_N + k δ_N) (W_{b_k} - W_{a_k})` converge in probability to the Itô
integral `∫_S^T f dW` of Øksendal (3.3.1). -/
theorem tendstoInMeasure_gridSum_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal W ℱ P) {S T : ℝ≥0} (hST : S ≤ T)
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    {M δ θ : ℕ → ℝ} (hδ : ∀ N, 0 < δ N)
    (herr : Tendsto (fun N ↦ gridErr S T (M N) (δ N) (θ N) f P) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun N ω ↦ gridSum S T (M N) (δ N) (θ N) (fun r ↦ f r ω) (fun r ↦ W r ω)) atTop
      (itoIntegralW W ℱ P S T f) := by
  -- the elementary processes of the grids approximate `f` in probability
  have hint : ∀ N ω, ∫⁻ t, ENNReal.ofReal
      ((((gridSumElem hST hfa (M N) (hδ N) (θ N)).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume S T) =
      ∫⁻ t, ‖gridSample S T (M N) (δ N) (θ N) f t ω - f t ω‖ₑ ^ 2 ∂(timeVolume S T) := by
    intro N ω
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ico_timeVolume' S T] with t ht
    rw [gridSumElem_process hST hfa (M N) (hδ N) (θ N) ht ω, enorm_sq_eq_ofReal']
  have hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t, ENNReal.ofReal
      ((((gridSumElem hST hfa (M N) (hδ N) (θ N)).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume S T)}) atTop (𝓝 0) := by
    intro ε hε
    have h := tendsto_measure_le_of_tendsto_lintegral
      (X := fun N ω ↦ ∫⁻ t, ‖gridSample S T (M N) (δ N) (θ N) f t ω - f t ω‖ₑ ^ 2
        ∂(timeVolume S T))
      (fun N ↦ (measurable_lintegral_gridSample_sub hfm).aemeasurable) herr
      (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top
    refine h.congr fun N ↦ ?_
    congr 1
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, hint N ω]
  have hft : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T) := fun ω ↦
    (hfm.comp measurable_prodMk_right).aemeasurable
  exact (tendstoInMeasure_itoIntegralW hW hST hft hφ).congr_left fun N ↦
    elementaryIntegral_gridSumElem_ae_eq hW hST hfa (M N) (hδ N) (θ N)

/-! ### The time integral -/

/-- **The Cauchy–Schwarz inequality for a finite measure**, in `[0, ∞]`:
`(∫⁻ u)² ≤ μ(univ) ∫⁻ u²`. -/
private lemma sq_lintegral_le_measure_univ_mul' {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) :
    (∫⁻ x, u x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, u x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul] at h
  have h2 := pow_le_pow_left₀ zero_le h 2
  refine h2.trans (le_of_eq ?_)
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, hsq, hsq, mul_comm]

/-- **The time integral of the grid sample is the grid sum against the time.** The grid sample is
a step function, integrable, equal on the `k`-th cell `[a_k, b_k)` to the truncated process at
`θ + k δ`, so its integral is `∑_k f^M(θ + k δ) (b_k - a_k)`. -/
private lemma integrable_gridSample_and_integral {Ω : Type*} {S T : ℝ≥0} (hST : S ≤ T)
    {M δ θ : ℝ} (hδ : 0 < δ) (f : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Integrable (fun t ↦ gridSample S T M δ θ f t ω) (timeVolume S T) ∧
      ∫ t, gridSample S T M δ θ f t ω ∂(timeVolume S T) =
        gridSum S T M δ θ (fun r ↦ f r ω) (fun r ↦ (r : ℝ)) := by
  have hae : (fun t ↦ gridSample S T M δ θ f t ω) =ᵐ[timeVolume S T] fun t ↦
      ∑ k ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉,
        (Ico (clampTimeIcc S T (θ + k * δ)) (clampTimeIcc S T (θ + (k + 1) * δ))).indicator 1 t *
          extendByZero S T (fun r ω ↦ max (-M) (min M (f r ω))) (θ + k * δ) ω := by
    filter_upwards [ae_mem_Ico_timeVolume' S T] with t ht
    exact gridSample_eq_sum ht hδ f ω
  have hint : ∀ k ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉, Integrable (fun t ↦
      (Ico (clampTimeIcc S T (θ + k * δ)) (clampTimeIcc S T (θ + (k + 1) * δ))).indicator 1 t *
        extendByZero S T (fun r ω ↦ max (-M) (min M (f r ω))) (θ + k * δ) ω)
          (timeVolume S T) := fun k _ ↦
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ico).mul_const _
  refine ⟨(integrable_finsetSum _ hint).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ hint, gridSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hab : ((clampTimeIcc S T (θ + k * δ) : ℝ≥0) : ℝ) ≤ clampTimeIcc S T (θ + (k + 1) * δ) :=
    NNReal.coe_le_coe.2 (clampTimeIcc_mono S T (by linarith))
  rw [integral_mul_const, integral_indicator_one measurableSet_Ico, measureReal_def,
    timeVolume_Ico (le_clampTimeIcc S T _) (clampTimeIcc_le hST _),
    ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  exact mul_comm _ _

/-- **Grid sums against the time converge to the time integral.** For a jointly measurable process
`f` with `E ∫_S^T f² dt < ∞`, along levels `M_N`, meshes `δ_N > 0` and shifts `θ_N` for which the
truncated grid samples approximate `f` in `L²(dt ⊗ P)`, the grid sums
`∑_k f^{M_N}(θ_N + k δ_N) (b_k - a_k)` converge in probability to the time integral
`∫_S^T f dt`. -/
theorem tendstoInMeasure_gridSum_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {S T : ℝ≥0} (hST : S ≤ T)
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f))
    (hf2 : ∫⁻ ω, ∫⁻ t, ‖f t ω‖ₑ ^ 2 ∂(timeVolume S T) ∂P < ∞)
    {M δ θ : ℕ → ℝ} (hδ : ∀ N, 0 < δ N)
    (herr : Tendsto (fun N ↦ gridErr S T (M N) (δ N) (θ N) f P) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun N ω ↦ gridSum S T (M N) (δ N) (θ N) (fun r ↦ f r ω) (fun r ↦ (r : ℝ))) atTop
      (fun ω ↦ ∫ t, f t ω ∂(timeVolume S T)) := by
  -- almost every path of `f` is square integrable, hence integrable
  have hgood : ∀ᵐ ω ∂P, ∫⁻ t, ‖f t ω‖ₑ ^ 2 ∂(timeVolume S T) < ∞ := by
    have hm : Measurable fun ω ↦ ∫⁻ t, ‖f t ω‖ₑ ^ 2 ∂(timeVolume S T) :=
      (hfm.enorm.pow_const 2).lintegral_prod_left'
    exact ae_lt_top hm hf2.ne
  have hfint : ∀ ω, ∫⁻ t, ‖f t ω‖ₑ ^ 2 ∂(timeVolume S T) < ∞ →
      Integrable (fun t ↦ f t ω) (timeVolume S T) := by
    intro ω hω
    have hm : Measurable fun t ↦ f t ω := hfm.comp measurable_prodMk_right
    refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
    have hcs := sq_lintegral_le_measure_univ_mul' (μ := timeVolume S T) hm.enorm.aemeasurable
    have hlt := hcs.trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _) hω)
    exact lt_top_iff_ne_top.2 fun h ↦ hlt.ne (ENNReal.pow_eq_top_iff.2 ⟨h, two_ne_zero⟩)
  -- on such a path, `|gridSum - ∫ f|² ≤ (T - S) ∫_S^T |f^{M, δ, θ} - f|² dt`
  have hkey : ∀ N ω, ∫⁻ t, ‖f t ω‖ₑ ^ 2 ∂(timeVolume S T) < ∞ →
      ‖gridSum S T (M N) (δ N) (θ N) (fun r ↦ f r ω) (fun r ↦ (r : ℝ)) -
          ∫ t, f t ω ∂(timeVolume S T)‖ₑ ^ 2 ≤
        timeVolume S T univ *
          ∫⁻ t, ‖gridSample S T (M N) (δ N) (θ N) f t ω - f t ω‖ₑ ^ 2 ∂(timeVolume S T) := by
    intro N ω hω
    obtain ⟨hgi, hgs⟩ := integrable_gridSample_and_integral (M := M N) (θ := θ N) hST (hδ N) f ω
    rw [← hgs, ← integral_sub hgi (hfint ω hω)]
    have hm : Measurable fun t ↦ ‖gridSample S T (M N) (δ N) (θ N) f t ω - f t ω‖ₑ :=
      (((measurable_gridSample hfm).comp measurable_prodMk_right).sub
        (hfm.comp measurable_prodMk_right)).enorm
    exact (pow_le_pow_left₀ zero_le (enorm_integral_le_lintegral_enorm _) 2).trans
      (sq_lintegral_le_measure_univ_mul' hm.aemeasurable)
  -- Markov's inequality
  rw [tendstoInMeasure_iff_enorm]
  intro ε hε hεtop
  have hXlim : Tendsto (fun N ↦ ∫⁻ ω, timeVolume S T univ *
      ∫⁻ t, ‖gridSample S T (M N) (δ N) (θ N) f t ω - f t ω‖ₑ ^ 2 ∂(timeVolume S T) ∂P) atTop
        (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul herr (Or.inr (measure_ne_top (timeVolume S T) univ))
    rw [mul_zero] at h
    refine h.congr fun N ↦ ?_
    rw [lintegral_const_mul _ (measurable_lintegral_gridSample_sub hfm)]
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_le_of_tendsto_lintegral
      (fun N ↦ ((measurable_lintegral_gridSample_sub hfm).const_mul _).aemeasurable) hXlim
      (pow_ne_zero 2 hε.ne') (ENNReal.pow_ne_top hεtop)) (fun _ ↦ zero_le) fun N ↦ ?_
  refine measure_mono_ae ?_
  filter_upwards [hgood] with ω hω hmem
  exact (pow_le_pow_left₀ zero_le hmem 2).trans (hkey N ω hω)

end AnalysisBase.Stochastic
