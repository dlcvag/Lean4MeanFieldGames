/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIsometry

/-! # The limit of the Picard iterates

The existence proof of Øksendal's Theorem 5.2.1 (existence and uniqueness of solutions of
stochastic differential equations) builds Picard iterates `Y^(k)` whose increments satisfy
`E|Y^(k+1)_t - Y^(k)_t|² ≤ K 4⁻ᵏ` for every `t ≤ T` (from (5.2.13), since `A^k T^k / k!` decays
faster than any geometric sequence). This file takes their limit.

The limit is the pointwise limit `X_t(ω) = lim_k Y^(k)_t(ω)` (`limUnder`, a junk value where the
limit does not exist), so it is jointly measurable and adapted whenever the iterates are, with no
null set removed from the filtration. For each `t ≤ T` the iterates converge to it almost surely and
in `L²`, at the rate `E|Y^(k)_t - X_t|² ≤ 4K 4⁻ᵏ`; and for almost every `ω`, the paths converge in
`L²(0, T)`, which is what the drift terms need.

## Main results

* `AnalysisBase.Stochastic.exists_limit_of_lintegral_sq_sub_le`: the limit of processes whose
  increments are geometrically small in `L²(P)`, uniformly on `[0, T]`. -/

open MeasureTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}

/-- An `L²` norm from a bound on the integral of the square. -/
private lemma eLpNorm_two_le_of_lintegral_sq_le {P : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : AEStronglyMeasurable f P) {a : ℝ} (ha : 0 ≤ a)
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal a) :
    eLpNorm f 2 P ≤ ENNReal.ofReal (Real.sqrt a) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  gcongr
  simpa [ENNReal.rpow_two] using h

/-- The integral of the square from a bound on the `L²` norm. -/
private lemma lintegral_sq_le_of_eLpNorm_two_le {P : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : AEStronglyMeasurable f P) {a : ℝ}
    (h : eLpNorm f 2 P ≤ ENNReal.ofReal a) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (a ^ 2) := by
  have h2 : eLpNorm f 2 P ^ (2 : ℝ) = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := P) (p := 2) (by norm_num) hf
  rcases le_or_gt 0 a with ha | ha
  · rw [ENNReal.ofReal_pow ha]
    calc ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = eLpNorm f 2 P ^ (2 : ℝ) := by
          rw [h2]; simp
      _ ≤ ENNReal.ofReal a ^ (2 : ℝ) := by gcongr
      _ = ENNReal.ofReal a ^ 2 := ENNReal.rpow_two _
  · have h0 : eLpNorm f 2 P = 0 := le_antisymm (h.trans (by simp [ha.le])) (zero_le)
    calc ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = eLpNorm f 2 P ^ (2 : ℝ) := by
          rw [h2]; simp
      _ = 0 := by rw [h0]; simp
      _ ≤ _ := zero_le

/-- The pointwise limit of measurable functions with values in `ℝⁿ` is measurable, for any
σ-algebra on `Ω`. -/
private lemma measurable_limUnder_euclidean {m : MeasurableSpace Ω}
    {f : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hf : ∀ k, Measurable (f k)) :
    Measurable fun ω ↦ limUnder atTop fun k ↦ f k ω :=
  (StronglyMeasurable.limUnder fun k ↦ (hf k).stronglyMeasurable).measurable

/-- **The limit of the Picard iterates**: if jointly measurable adapted processes `Y k` satisfy
`E|Y_{k+1}(t) - Y_k(t)|² ≤ K 4⁻ᵏ` for every `t ≤ T`, then their pointwise limit `X` is jointly
measurable and adapted, `Y_k(t) → X_t` almost surely and `E|Y_k(t) - X_t|² ≤ 4K 4⁻ᵏ` for every
`t ≤ T`, and for almost every `ω`, `∫_0^T |Y_k(s, ω) - X_s(ω)|² ds → 0`. -/
theorem exists_limit_of_lintegral_sq_sub_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0} {Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hYm : ∀ k, Measurable (Function.uncurry (Y k))) (hYa : ∀ k, Adapted ℱ (Y k)) {K : ℝ}
    (hK : 0 ≤ K) (hY : ∀ k, ∀ t ≤ T,
      ∫⁻ ω, ‖Y (k + 1) t ω - Y k t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (K * (1 / 4) ^ k)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), Measurable (Function.uncurry X) ∧ Adapted ℱ X ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k t ω) atTop (𝓝 (X t ω))) ∧
      (∀ k, ∀ t ≤ T, ∫⁻ ω, ‖Y k t ω - X t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (4 * K * (1 / 4) ^ k)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫⁻ s, ‖Y k s ω - X s ω‖ₑ ^ 2 ∂(timeVolume 0 T)) atTop
        (𝓝 0) := by
  set X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ limUnder atTop fun k ↦ Y k t ω
    with hXdef
  have hXm : Measurable (Function.uncurry X) :=
    measurable_limUnder_euclidean (f := fun k ↦ Function.uncurry (Y k)) hYm
  have hXa : Adapted ℱ X := fun t ↦
    measurable_limUnder_euclidean (m := ℱ t) (f := fun k ↦ Y k t) fun k ↦ hYa k t
  have hYt : ∀ k t, Measurable (Y k t) := fun k t ↦ (hYa k t).mono (ℱ.le t) le_rfl
  have hXt : ∀ t, Measurable (X t) := fun t ↦ (hXa t).mono (ℱ.le t) le_rfl
  -- one increment, in `L²(P)`
  have hstep : ∀ k, ∀ t ≤ T,
      eLpNorm (Y (k + 1) t - Y k t) 2 P ≤ ENNReal.ofReal (Real.sqrt K * (1 / 2) ^ k) := by
    intro k t ht
    have h := eLpNorm_two_le_of_lintegral_sq_le
      ((hYt _ _).sub (hYt _ _)).aestronglyMeasurable (by positivity) (hY k t ht)
    refine h.trans_eq ?_
    congr 1
    rw [Real.sqrt_mul hK, show ((1 : ℝ) / 4) ^ k = ((1 / 2) ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  -- the Cauchy estimate in `L²(P)`
  have hcau : ∀ t ≤ T, ∀ k m, k ≤ m → eLpNorm (Y m t - Y k t) 2 P ≤
      ENNReal.ofReal (2 * Real.sqrt K * ((1 / 2) ^ k - (1 / 2) ^ m)) := by
    intro t ht k m hkm
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      have hm : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num)
        (by norm_num) hkm
      calc eLpNorm (Y (m + 1) t - Y k t) 2 P
          = eLpNorm ((Y (m + 1) t - Y m t) + (Y m t - Y k t)) 2 P := by
            congr 1; abel
        _ ≤ eLpNorm (Y (m + 1) t - Y m t) 2 P + eLpNorm (Y m t - Y k t) 2 P :=
            eLpNorm_add_le (by norm_num)
        _ ≤ ENNReal.ofReal (Real.sqrt K * (1 / 2) ^ m) +
              ENNReal.ofReal (2 * Real.sqrt K * ((1 / 2) ^ k - (1 / 2) ^ m)) :=
            add_le_add (hstep m t ht) ih
        _ = ENNReal.ofReal (2 * Real.sqrt K * ((1 / 2) ^ k - (1 / 2) ^ (m + 1))) := by
            rw [← ENNReal.ofReal_add (by positivity)
              (mul_nonneg (by positivity) (sub_nonneg.2 hm))]
            congr 1
            ring
  have hcau' : ∀ t ≤ T, ∀ k m, k ≤ m →
      eLpNorm (Y m t - Y k t) 2 P ≤ ENNReal.ofReal (2 * Real.sqrt K * (1 / 2) ^ k) := by
    intro t ht k m hkm
    refine (hcau t ht k m hkm).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    nlinarith [Real.sqrt_nonneg K]
  -- almost sure convergence at each time
  have hconv : ∀ t ≤ T, ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k t ω) atTop (𝓝 (X t ω)) := by
    intro t ht
    have hB : ∑' N : ℕ, ENNReal.ofReal ((2 * Real.sqrt K + 1) * (1 / 2) ^ N) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
      exact ENNReal.ofReal_ne_top
    have hlim := Lp.ae_tendsto_of_cauchy_eLpNorm (f := fun k ↦ Y k t) (μ := P) (p := 2)
      (fun k ↦ (hYt k t).aestronglyMeasurable) (by norm_num) hB ?_
    · filter_upwards [hlim] with ω ⟨l, hl⟩
      exact tendsto_nhds_limUnder ⟨l, hl⟩
    intro N k m hNk hNm
    have hpos : 0 < (1 / 2 : ℝ) ^ N := by positivity
    have hle : ∀ a b, N ≤ a → a ≤ b → eLpNorm (Y b t - Y a t) 2 P <
        ENNReal.ofReal ((2 * Real.sqrt K + 1) * (1 / 2) ^ N) := by
      intro a b hNa hab
      refine (hcau' t ht a b hab).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
      have : (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hNa
      nlinarith [Real.sqrt_nonneg K]
    rcases le_total k m with hkm | hmk
    · rw [eLpNorm_sub_comm]
      exact hle k m hNk hkm
    · exact hle m k hNm hmk
  -- the rate in `L²(P)`
  have hrate : ∀ k, ∀ t ≤ T,
      ∫⁻ ω, ‖Y k t ω - X t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (4 * K * (1 / 4) ^ k) := by
    intro k t ht
    have hnorm : eLpNorm (Y k t - X t) 2 P ≤ ENNReal.ofReal (2 * Real.sqrt K * (1 / 2) ^ k) := by
      refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun m ↦ Y k t - Y m t) ?_
        (fun m ↦ ((hYt k t).sub (hYt m t)).aestronglyMeasurable)
        (((hYt k t).sub (hXt t)).aestronglyMeasurable) ?_
      · filter_upwards [eventually_ge_atTop k] with m hkm
        rw [eLpNorm_sub_comm]
        exact hcau' t ht k m hkm
      · filter_upwards [hconv t ht] with ω hω
        exact tendsto_const_nhds.sub hω
    refine (lintegral_sq_le_of_eLpNorm_two_le
      ((hYt k t).sub (hXt t)).aestronglyMeasurable hnorm).trans_eq ?_
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt hK, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  -- almost sure convergence of the paths in `L²(0, T)`
  have hF : ∀ k, Measurable fun ω ↦ ∫⁻ s, ‖Y k s ω - X s ω‖ₑ ^ 2 ∂(timeVolume 0 T) := by
    intro k
    have : Measurable fun p : ℝ≥0 × Ω ↦ ‖Y k p.1 p.2 - X p.1 p.2‖ₑ ^ 2 :=
      ((hYm k).sub hXm).enorm.pow_const 2
    exact this.lintegral_prod_left'
  have hEF : ∀ k, ∫⁻ ω, ∫⁻ s, ‖Y k s ω - X s ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P ≤
      ENNReal.ofReal (4 * K * (1 / 4) ^ k) * timeVolume 0 T Set.univ := by
    intro k
    have hmeas : AEMeasurable (Function.uncurry fun ω s ↦ ‖Y k s ω - X s ω‖ₑ ^ 2)
        (P.prod (timeVolume 0 T)) :=
      ((((hYm k).sub hXm).enorm.pow_const 2).comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hmeas, ← lintegral_const]
    refine lintegral_mono_ae ?_
    have hae : ∀ᵐ s ∂(timeVolume 0 T), s ∈ Set.Icc (0 : ℝ≥0) T := by
      rw [timeVolume]
      exact ae_restrict_mem measurableSet_Icc
    filter_upwards [hae] with s hs
    exact hrate k s hs.2
  have hfin : timeVolume 0 T Set.univ ≠ ∞ := measure_ne_top _ _
  have hsum : ∫⁻ ω, ∑' k, ∫⁻ s, ‖Y k s ω - X s ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ (hF k).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hEF)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hae := ae_lt_top' (Measurable.tsum hF).aemeasurable hsum
  refine ⟨X, hXm, hXa, hconv, hrate, ?_⟩
  filter_upwards [hae] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

end AnalysisBase.Stochastic
