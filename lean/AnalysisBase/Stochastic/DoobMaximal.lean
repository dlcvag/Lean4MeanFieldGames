/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Doob's martingale inequality in continuous time (Øksendal, Theorem 3.2.4)

For a martingale `M` whose paths are continuous almost surely, `p ≥ 1`, `T ≥ 0` and `ε > 0`,
`P[sup_{0 ≤ t ≤ T} ‖M_t‖ ≥ ε] ≤ ε^{-p} E[‖M_T‖^p]` (Øksendal, *Stochastic Differential
Equations*, Theorem 3.2.4). The supremum and the expectation are taken in `[0, ∞]`.

The proof follows the textbook route. For `s ≤ t ≤ T` the conditional Jensen inequality
(`Integrable.norm_condExp_rpow_le`) gives `‖M_s‖^p ≤ E[‖M_t‖^p | ℱ_s]`, so along a monotone
sequence of times in `[0, T]` the process `‖M‖^p` is a nonnegative submartingale and Mathlib's
discrete maximal inequality (`MeasureTheory.maximal_ineq`) applies. The dyadic grids
`{T k / 2^m : k ≤ 2^m}` increase with `m`, and where the path is continuous the supremum over
`[0, T]` exceeds a level `c < ε` only if `‖M‖` exceeds `c` at a point of some grid. Continuity
of the measure along increasing unions bounds the probability by `c^{-p} E[‖M_T‖^p]`, and the
limit `c ↑ ε` gives the inequality. The event need not be measurable: its measure is its outer
measure, and the argument only bounds it from above by measures of larger sets.

The auxiliary results hold for martingales in any real Banach space; the main theorem is stated,
as in the book, for martingales in `ℝⁿ`.

## Main results

* `AnalysisBase.Stochastic.doob_maximal_ineq_banach`: Doob's martingale inequality for
  martingales in a real Banach space with almost surely continuous paths.
* `AnalysisBase.Stochastic.doob_maximal_ineq`: Doob's martingale inequality for martingales in
  `ℝⁿ` with almost surely continuous paths (Øksendal, Theorem 3.2.4).
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### The dyadic grids of `[0, T]` -/

/-- The point `T min(k, 2^m) / 2^m` of the dyadic grid of mesh `T / 2^m` in `[0, T]`; it stays at
`T` for `k ≥ 2^m`. -/
private noncomputable def dyadicTime (T : ℝ≥0) (m k : ℕ) : ℝ≥0 :=
  T * ((min k (2 ^ m) : ℕ) : ℝ≥0) / 2 ^ m

private lemma dyadicTime_mono (T : ℝ≥0) (m : ℕ) : Monotone (dyadicTime T m) := fun k l hkl ↦ by
  have h : ((min k (2 ^ m) : ℕ) : ℝ≥0) ≤ ((min l (2 ^ m) : ℕ) : ℝ≥0) := by
    exact_mod_cast min_le_min_right _ hkl
  unfold dyadicTime
  gcongr

private lemma dyadicTime_le (T : ℝ≥0) (m k : ℕ) : dyadicTime T m k ≤ T := by
  have h : ((min k (2 ^ m) : ℕ) : ℝ≥0) ≤ 2 ^ m := by exact_mod_cast min_le_right _ _
  unfold dyadicTime
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right zero_le (div_le_one_of_le₀ h zero_le)

private lemma dyadicTime_two_pow (T : ℝ≥0) (m : ℕ) : dyadicTime T m (2 ^ m) = T := by
  unfold dyadicTime
  rw [min_self]
  push_cast
  exact mul_div_cancel_right₀ T (pow_ne_zero m two_ne_zero)

/-- The dyadic grids are nested: the `k`-th point of the grid of mesh `T / 2^m` is the `2k`-th point
of the grid of mesh `T / 2^(m + 1)`. -/
private lemma dyadicTime_succ (T : ℝ≥0) {m k : ℕ} (hk : k ≤ 2 ^ m) :
    dyadicTime T (m + 1) (2 * k) = dyadicTime T m k := by
  have hk' : 2 * k ≤ 2 ^ (m + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 hk
  unfold dyadicTime
  rw [min_eq_left hk, min_eq_left hk', pow_succ]
  push_cast
  rw [show T * (2 * (k : ℝ≥0)) = T * k * 2 by ring]
  exact mul_div_mul_right _ _ two_ne_zero

/-- Every `t ∈ [0, T]` lies within any `δ > 0` of a point of some dyadic grid of `[0, T]`. -/
private lemma exists_dyadicTime_dist_lt {T t : ℝ≥0} (htT : t ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, ∃ k ≤ 2 ^ m, dist (dyadicTime T m k) t < δ := by
  rcases eq_zero_or_pos T with rfl | hT
  · have ht : t = 0 := le_antisymm htT zero_le
    refine ⟨0, 0, zero_le, ?_⟩
    simp [dyadicTime, ht, hδ]
  have hT' : (0 : ℝ) < T := hT
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ hT') (by norm_num : (1 / 2 : ℝ) < 1)
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have htT' : (t : ℝ) ≤ T := htT
  have hx0 : 0 ≤ (t : ℝ) * 2 ^ m / T := by positivity
  have hxle : (t : ℝ) * 2 ^ m / T ≤ 2 ^ m := by
    rw [div_le_iff₀ hT']
    nlinarith
  have hkle : ⌊(t : ℝ) * 2 ^ m / T⌋₊ ≤ 2 ^ m := Nat.floor_le_of_le (by exact_mod_cast hxle)
  refine ⟨m, _, hkle, ?_⟩
  have hfl := Nat.floor_le hx0
  have hlt := Nat.lt_floor_add_one ((t : ℝ) * 2 ^ m / T)
  rw [le_div_iff₀ hT'] at hfl
  rw [div_lt_iff₀ hT'] at hlt
  have hu : (T : ℝ) / 2 ^ m < δ := by
    rw [one_div_pow, lt_div_iff₀ hT'] at hm
    rwa [div_eq_mul_one_div, mul_comm]
  set k := ⌊(t : ℝ) * 2 ^ m / T⌋₊
  have h1 : (T : ℝ) * k / 2 ^ m ≤ t := by
    rw [div_le_iff₀ h2m]
    linarith
  have h2 : (t : ℝ) < T * k / 2 ^ m + T / 2 ^ m := by
    rw [← add_div, lt_div_iff₀ h2m]
    linarith
  rw [NNReal.dist_eq]
  simp only [dyadicTime, min_eq_left hkle]
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-! ### The discrete inequality along a monotone sequence of times -/

section Discrete

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {M : ℝ≥0 → Ω → E} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {p : ℝ}

/-- If `a > 0` and `a x ≤ J` in `[0, ∞]`, then `x ≤ a⁻¹ J`. -/
private lemma le_ofReal_one_div_mul {a : ℝ} (ha : 0 < a) {x J : ℝ≥0∞}
    (h : ENNReal.ofReal a * x ≤ J) : x ≤ ENNReal.ofReal (1 / a) * J := by
  rw [one_div, ENNReal.ofReal_inv_of_pos ha]
  calc x = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ (ENNReal.ofReal a)⁻¹ * J := by gcongr

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- If `E[‖f‖^p]` is finite as a lower integral, then `‖f‖^p` is integrable. -/
private lemma integrable_norm_rpow_of_lintegral_ne_top {f : Ω → E} (hf : StronglyMeasurable f)
    (hfin : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P ≠ ∞) : Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
  refine (integrable_toReal_of_lintegral_ne_top
    (hf.enorm.pow_const p).aemeasurable hfin).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [← ENNReal.toReal_rpow, toReal_enorm]

/-- **Conditional Jensen inequality for a martingale**: for `s ≤ t`, if `‖M_t‖^p` is integrable
then `‖M_s‖^p ≤ E[‖M_t‖^p | ℱ_s]` almost surely. -/
private lemma norm_rpow_ae_le_condExp (hM : Martingale M ℱ P) (hp : 1 ≤ p) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : Integrable (fun ω ↦ ‖M t ω‖ ^ p) P) :
    (fun ω ↦ ‖M s ω‖ ^ p) ≤ᵐ[P] P[fun ω ↦ ‖M t ω‖ ^ p | ℱ s] := by
  filter_upwards [_root_.Integrable.norm_condExp_rpow_le (f := M t) (m := ℱ s) hp ht,
    hM.condExp_ae_eq hst] with ω h1 h2
  rwa [h2] at h1

/-- If `‖M_T‖^p` is integrable, so is `‖M_t‖^p` for every `t ≤ T`. -/
private lemma integrable_norm_rpow_of_le (hM : Martingale M ℱ P) (hp : 1 ≤ p) {t T : ℝ≥0}
    (htT : t ≤ T) (hT : Integrable (fun ω ↦ ‖M T ω‖ ^ p) P) :
    Integrable (fun ω ↦ ‖M t ω‖ ^ p) P := by
  refine Integrable.mono' (integrable_condExp (m := ℱ t) (f := fun ω ↦ ‖M T ω‖ ^ p)) ?_ ?_
  · exact ((Real.continuous_rpow_const (zero_le_one.trans hp)).comp_stronglyMeasurable
      ((hM.stronglyMeasurable t).mono (ℱ.le t)).norm).aestronglyMeasurable
  · filter_upwards [norm_rpow_ae_le_condExp hM hp htT hT] with ω hω
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The filtration `k ↦ ℱ_{τ k}` indexed by `ℕ`, along a monotone sequence of times `τ`. -/
private def natFiltration (ℱ : Filtration ℝ≥0 mΩ) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) :
    Filtration ℕ mΩ :=
  ⟨fun k ↦ ℱ (τ k), fun _ _ h ↦ ℱ.mono (hτ h), fun k ↦ ℱ.le (τ k)⟩

/-- Along a monotone sequence of times `τ` in `[0, T]`, `‖M_τ‖^p` is a submartingale for the
filtration `k ↦ ℱ_{τ k}`, provided `‖M_T‖^p` is integrable. -/
private lemma submartingale_norm_rpow (hM : Martingale M ℱ P) (hp : 1 ≤ p) {T : ℝ≥0}
    (hT : Integrable (fun ω ↦ ‖M T ω‖ ^ p) P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (hτT : ∀ k, τ k ≤ T) :
    Submartingale (fun k ω ↦ ‖M (τ k) ω‖ ^ p) (natFiltration ℱ hτ) P :=
  ⟨fun k ↦ (Real.continuous_rpow_const (zero_le_one.trans hp)).comp_stronglyMeasurable
      (hM.stronglyMeasurable (τ k)).norm,
    fun _ j hij ↦ norm_rpow_ae_le_condExp hM hp (hτ hij)
      (integrable_norm_rpow_of_le hM hp (hτT j) hT),
    fun k ↦ integrable_norm_rpow_of_le hM hp (hτT k) hT⟩

/-- **Doob's inequality along finitely many times**: for a monotone sequence of times `τ` in
`[0, T]` with `τ N = T` and a level `c > 0`, `P[max_{k ≤ N} ‖M_{τ k}‖ ≥ c] ≤ c^{-p} E[‖M_T‖^p]`. -/
private lemma measure_exists_le_norm_le [IsFiniteMeasure P] (hM : Martingale M ℱ P) (hp : 1 ≤ p)
    {T : ℝ≥0} (hT : ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P ≠ ∞) {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (hτT : ∀ k, τ k ≤ T) {N : ℕ} (hN : τ N = T) {c : ℝ} (hc : 0 < c) :
    P {ω | ∃ k ≤ N, c ≤ ‖M (τ k) ω‖} ≤ ENNReal.ofReal (1 / c ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hTint : Integrable (fun ω ↦ ‖M T ω‖ ^ p) P :=
    integrable_norm_rpow_of_lintegral_ne_top ((hM.stronglyMeasurable T).mono (ℱ.le T)) hT
  have hnn : ∀ x : E, 0 ≤ ‖x‖ ^ p := fun x ↦ Real.rpow_nonneg (norm_nonneg x) p
  have hmax := maximal_ineq (submartingale_norm_rpow hM hp hTint hτ hτT)
    (fun k ω ↦ hnn (M (τ k) ω)) (ε := (c ^ p).toNNReal) N
  refine le_ofReal_one_div_mul (Real.rpow_pos_of_pos hc p) ?_
  calc ENNReal.ofReal (c ^ p) * P {ω | ∃ k ≤ N, c ≤ ‖M (τ k) ω‖}
      ≤ ENNReal.ofReal (c ^ p) * P {ω | ((c ^ p).toNNReal : ℝ) ≤
          (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
            fun k ↦ ‖M (τ k) ω‖ ^ p} := by
        refine mul_le_mul' le_rfl (measure_mono fun ω hω ↦ ?_)
        obtain ⟨k, hkN, hk⟩ := hω
        rw [Set.mem_ofPred_eq, Real.coe_toNNReal _ (Real.rpow_nonneg hc.le p)]
        exact (Finset.le_sup'_iff _).2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hkN),
          Real.rpow_le_rpow hc.le hk hp0⟩
    _ ≤ ENNReal.ofReal (∫ ω in {ω | ((c ^ p).toNNReal : ℝ) ≤
          (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
            fun k ↦ ‖M (τ k) ω‖ ^ p}, ‖M (τ N) ω‖ ^ p ∂P) := hmax
    _ ≤ ENNReal.ofReal (∫ ω, ‖M T ω‖ ^ p ∂P) := by
        rw [hN]
        exact ENNReal.ofReal_le_ofReal
          (setIntegral_le_integral hTint (ae_of_all _ fun ω ↦ hnn (M T ω)))
    _ = ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P := by
        rw [ofReal_integral_eq_lintegral_ofReal hTint (ae_of_all _ fun ω ↦ hnn (M T ω))]
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0, ofReal_norm]

/-! ### From the dyadic grids to the whole interval -/

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- If `f` is continuous, `0 ≤ c < ε` and `sup_{t ∈ [0, T]} ‖f t‖ ≥ ε` in `[0, ∞]`, then `‖f‖`
exceeds `c` at a point of some dyadic grid of `[0, T]`. -/
private lemma exists_dyadicTime_lt_norm {f : ℝ≥0 → E} (hf : Continuous f) {T : ℝ≥0} {c ε : ℝ}
    (hc : 0 ≤ c) (hcε : c < ε) (h : ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖f t‖ₑ) :
    ∃ m, ∃ k ≤ 2 ^ m, c < ‖f (dyadicTime T m k)‖ := by
  have h1 : ENNReal.ofReal c < ⨆ t ∈ Set.Icc 0 T, ‖f t‖ₑ :=
    ((ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hcε)).2 hcε).trans_le h
  obtain ⟨t, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨htI, h3⟩ := lt_iSup_iff.1 h2
  have h4 : c < ‖f t‖ := by
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).1 h3
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hf.norm) t h4
  obtain ⟨m, k, hk, hdist⟩ := exists_dyadicTime_dist_lt htI.2 hδ
  exact ⟨m, k, hk, hball hdist⟩

/-- Doob's inequality with a level `c` below `ε`: for `0 < c < ε`,
`P[sup_{0 ≤ t ≤ T} ‖M_t‖ ≥ ε] ≤ c^{-p} E[‖M_T‖^p]`. -/
private lemma measure_le_of_lt_level [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hp : 1 ≤ p) {T : ℝ≥0}
    (hT : ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P ≠ ∞) {c ε : ℝ} (hc : 0 < c) (hcε : c < ε) :
    P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤
      ENNReal.ofReal (1 / c ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P := by
  have hA : Monotone fun m ↦ {ω | ∃ k ≤ 2 ^ m, c ≤ ‖M (dyadicTime T m k) ω‖} := by
    refine monotone_nat_of_le_succ fun m ω ⟨k, hk, hω⟩ ↦ ⟨2 * k, ?_, ?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul_left 2 hk
    · rwa [dyadicTime_succ T hk]
  calc P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ}
      ≤ P (⋃ m, {ω | ∃ k ≤ 2 ^ m, c ≤ ‖M (dyadicTime T m k) ω‖}) := by
        refine measure_mono_ae ?_
        filter_upwards [hcont] with ω hω hmem
        obtain ⟨m, k, hk, hlt⟩ := exists_dyadicTime_lt_norm hω hc.le hcε hmem
        exact Set.mem_iUnion.2 ⟨m, k, hk, hlt.le⟩
    _ = ⨆ m, P {ω | ∃ k ≤ 2 ^ m, c ≤ ‖M (dyadicTime T m k) ω‖} := hA.measure_iUnion
    _ ≤ ENNReal.ofReal (1 / c ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P :=
        iSup_le fun m ↦ measure_exists_le_norm_le hM hp hT (dyadicTime_mono T m)
          (dyadicTime_le T m) (dyadicTime_two_pow T m) hc

end Discrete

/-- **Doob's martingale inequality** in a real Banach space: if `M` is a martingale in `E` for a
filtration `ℱ`, `P` is finite and `t ↦ M_t(ω)` is continuous for almost every `ω`, then for all
`p ≥ 1`, `T ≥ 0` and `ε > 0`, `P[sup_{0 ≤ t ≤ T} ‖M_t‖ ≥ ε] ≤ ε^{-p} E[‖M_T‖^p]`. -/
theorem doob_maximal_ineq_banach {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {M : ℝ≥0 → Ω → E} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {p : ℝ} (hp : 1 ≤ p) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤
      ENNReal.ofReal (1 / ε ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P := by
  by_cases hI : ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P = ∞
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hlim : Tendsto (fun c ↦ ENNReal.ofReal (1 / c ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P) (𝓝[<] ε)
      (𝓝 (ENNReal.ofReal (1 / ε ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr hI)
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (continuousAt_const.div (Real.continuousAt_rpow_const ε p (Or.inl hε.ne'))
      (Real.rpow_pos_of_pos hε p).ne').tendsto
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hε] with c hc
  exact measure_le_of_lt_level hM hcont hp hI hc.1 hc.2


/-- **Doob's martingale inequality** (Øksendal, Theorem 3.2.4): if `M` is a martingale in `ℝⁿ` for
a filtration `ℱ` and `t ↦ M_t(ω)` is continuous for almost every `ω`, then for all `p ≥ 1`,
`T ≥ 0` and `ε > 0`, `P[sup_{0 ≤ t ≤ T} |M_t| ≥ ε] ≤ ε^{-p} E[|M_T|^p]`. -/
theorem doob_maximal_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {p : ℝ} (hp : 1 ≤ p) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤
      ENNReal.ofReal (1 / ε ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P :=
  doob_maximal_ineq_banach hM hcont hp T hε

end AnalysisBase.Stochastic
