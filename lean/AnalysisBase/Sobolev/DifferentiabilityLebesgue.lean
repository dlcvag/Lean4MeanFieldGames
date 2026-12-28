/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.LebesgueBesicovitch

/-!
# Lebesgue points of vector-valued `L^q_loc` functions

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), Theorem 1.33
(p. 54) for vector-valued functions on `ℝⁿ` with Lebesgue measure, in the form used in the proof of
Theorem 6.5 (a.e. differentiability of `W^{1,p}_loc` functions for `p > n`):

* `AnalysisBase.Sobolev.ae_tendsto_average_norm_sub_rpow_vec`: for `F ∈ L^q_loc(ℝⁿ; ℝⁿ)`,
  `1 ≤ q < ∞`, almost every `x` is a Lebesgue point, `⨍_{B(x,r)} ‖F - F x‖^q → 0`. The library
  has the real-valued case (`AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow`); the proof is the
  same, with a countable dense set of values in place of the rationals.
* `AnalysisBase.Sobolev.ae_eventually_lintegral_enorm_sub_le`: the form with lower integrals,
  `∫⁻_{B(x,ρ)} ‖F - F x‖ₑ^q ≤ ε |B(x,ρ)|` for all small `ρ`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

noncomputable section

variable {n : ℕ}

/-- Elementary inequality `‖a - c‖^q ≤ 2^(q-1) (‖a - b‖^q + ‖b - c‖^q)` for `q ≥ 1`. -/
private lemma norm_sub_rpow_le_vec {V : Type*} [NormedAddCommGroup V] (a b c : V) {q : ℝ}
    (hq : 1 ≤ q) : ‖a - c‖ ^ q ≤ 2 ^ (q - 1) * (‖a - b‖ ^ q + ‖b - c‖ ^ q) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖a - b‖₊ ‖b - c‖₊ hq
  have h' : ((‖a - b‖₊ + ‖b - c‖₊ : ℝ≥0) : ℝ) ^ q ≤
      ((2 : ℝ≥0) ^ (q - 1) * (‖a - b‖₊ ^ q + ‖b - c‖₊ ^ q) : ℝ≥0) := by
    rw [← NNReal.coe_rpow]; exact_mod_cast h
  have h'' : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub a b c
  calc ‖a - c‖ ^ q ≤ (‖a - b‖ + ‖b - c‖) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) h'' (by linarith)
    _ ≤ _ := by simpa using h'

/-- If `F ∈ L^q_loc`, then `‖F - c‖^q` is integrable on every compact set. -/
private lemma integrableOn_norm_sub_rpow_vec
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : ℝ} (hq : 1 ≤ q)
    (hF : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp F (ENNReal.ofReal q) (volume.restrict K)) (c : EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    IntegrableOn (fun y => ‖F y - c‖ ^ q) K volume := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h := (hF K hK).sub (memLp_const c)
  have h0 : ENNReal.ofReal q ≠ 0 := by simpa using (by linarith : 0 < q)
  have := h.integrable_norm_rpow h0 ENNReal.ofReal_ne_top
  simpa [IntegrableOn, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using this

/-- **Lebesgue points of a vector-valued `L^q_loc` function** (Evans–Gariepy, Theorem 1.33,
p. 54). If `F : ℝⁿ → ℝⁿ` lies in `L^q(K)` for every compact `K`, `1 ≤ q < ∞`, then for almost
every `x`, `⨍_{B(x,r)} ‖F y - F x‖^q dy → 0` as `r → 0⁺`. -/
theorem ae_tendsto_average_norm_sub_rpow_vec
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : ℝ} (hq : 1 ≤ q)
    (hF : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp F (ENNReal.ofReal q) (volume.restrict K)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖F y - F x‖ ^ q) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin n))
  have hloc : ∀ c : EuclideanSpace ℝ (Fin n),
      LocallyIntegrable (fun y => ‖F y - c‖ ^ q) volume := fun c =>
    locallyIntegrable_iff.2 fun K hK => integrableOn_norm_sub_rpow_vec hq hF c hK
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), ∀ k : ℕ, Tendsto
      (fun r : ℝ => ⨍ y in closedBall x r, ‖F y - d k‖ ^ q) (𝓝[>] 0)
      (𝓝 (‖F x - d k‖ ^ q)) := by
    refine ae_all_iff.2 fun k => ?_
    exact AnalysisBase.Lp.ae_tendsto_average_closedBall volume (hloc (d k))
  filter_upwards [hae] with x hx
  rw [tendsto_order]
  have hnn : ∀ r : ℝ, 0 ≤ ⨍ y in closedBall x r, ‖F y - F x‖ ^ q := fun r => by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => by positivity)
  refine ⟨fun a ha => Eventually.of_forall fun r => lt_of_lt_of_le ha (hnn r), fun ε hε => ?_⟩
  have hcont : Continuous fun t : EuclideanSpace ℝ (Fin n) => 2 ^ q * ‖F x - t‖ ^ q :=
    continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
      fun _ => Or.inr (by linarith))
  obtain ⟨k, hk⟩ := hd.exists_mem_open (hcont.isOpen_preimage (Iio ε) isOpen_Iio)
    ⟨F x, by simpa [Real.zero_rpow (by linarith : q ≠ 0)] using hε⟩
  have hk' : 2 ^ q * ‖F x - d k‖ ^ q < ε := hk
  set c : ℝ := ‖d k - F x‖ ^ q with hc
  have hc' : ‖F x - d k‖ ^ q = c := by rw [hc, norm_sub_rev]
  have hlim : Tendsto (fun r : ℝ => 2 ^ (q - 1) * (⨍ y in closedBall x r, ‖F y - d k‖ ^ q ∂volume
      + c)) (𝓝[>] 0) (𝓝 (2 ^ (q - 1) * (c + c))) :=
    ((hc' ▸ hx k).add_const c).const_mul _
  have hval : 2 ^ (q - 1) * (c + c) < ε := by
    have : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; field_simp
    calc 2 ^ (q - 1) * (c + c) = 2 ^ q * c := by rw [this]; ring
      _ = 2 ^ q * ‖F x - d k‖ ^ q := by rw [hc']
      _ < ε := hk'
  filter_upwards [hlim.eventually (gt_mem_nhds hval)] with r hr
  refine lt_of_le_of_lt ?_ hr
  have hint1 : IntegrableOn (fun y => ‖F y - d k‖ ^ q) (closedBall x r) volume :=
    integrableOn_norm_sub_rpow_vec hq hF _ (isCompact_closedBall x r)
  have hint2 : IntegrableOn (fun y => ‖F y - F x‖ ^ q) (closedBall x r) volume :=
    integrableOn_norm_sub_rpow_vec hq hF _ (isCompact_closedBall x r)
  have hint3 : IntegrableOn (fun y => 2 ^ (q - 1) * (‖F y - d k‖ ^ q + c))
      (closedBall x r) volume :=
    (hint1.add (integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne)).const_mul _
  have hmono : ∫ y in closedBall x r, ‖F y - F x‖ ^ q ≤
      2 ^ (q - 1) * (∫ y in closedBall x r, ‖F y - d k‖ ^ q ∂volume
        + volume.real (closedBall x r) * c) := by
    calc ∫ y in closedBall x r, ‖F y - F x‖ ^ q
        ≤ ∫ y in closedBall x r, 2 ^ (q - 1) * (‖F y - d k‖ ^ q + c) :=
          integral_mono hint2 hint3 fun y => by
            simpa [hc, norm_sub_rev] using norm_sub_rpow_le_vec (F y) (d k) (F x) hq
      _ = _ := by
          rw [integral_const_mul, integral_add hint1
            (integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne), setIntegral_const]
          simp [smul_eq_mul, mul_comm]
  have hA : ⨍ y in closedBall x r, ‖F y - d k‖ ^ q ≥ 0 := by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => by positivity)
  have hc0 : 0 ≤ c := by positivity
  rw [setAverage_eq, smul_eq_mul]
  by_cases hm : volume.real (closedBall x r) = 0
  · rw [hm, inv_zero, zero_mul]
    have := hA; positivity
  · calc (volume.real (closedBall x r))⁻¹ * ∫ y in closedBall x r, ‖F y - F x‖ ^ q
        ≤ (volume.real (closedBall x r))⁻¹ * (2 ^ (q - 1) * (∫ y in closedBall x r,
            ‖F y - d k‖ ^ q ∂volume + volume.real (closedBall x r) * c)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 measureReal_nonneg)
      _ = 2 ^ (q - 1) * ((volume.real (closedBall x r))⁻¹ * ∫ y in closedBall x r,
            ‖F y - d k‖ ^ q ∂volume + c) := by
          field_simp
      _ = _ := by rw [setAverage_eq, smul_eq_mul]

/-- **Lebesgue points, lower-integral form.** Under the hypotheses of
`ae_tendsto_average_norm_sub_rpow_vec`, for almost every `x` and every `ε > 0`, for all small `ρ`,
`∫⁻_{B(x,ρ)} ‖F y - F x‖ₑ^q dy ≤ ε |B(x,ρ)|`. -/
theorem ae_eventually_lintegral_enorm_sub_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : ℝ} (hq : 1 ≤ q)
    (hF : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp F (ENNReal.ofReal q) (volume.restrict K)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n), ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∫⁻ y in closedBall x ρ, ‖F y - F x‖ₑ ^ q ≤
        ENNReal.ofReal ε * volume (closedBall x ρ) := by
  filter_upwards [ae_tendsto_average_norm_sub_rpow_vec hq hF] with x hx ε hε
  filter_upwards [(tendsto_order.1 hx).2 ε hε, self_mem_nhdsWithin] with ρ hρ hρ0
  have hρ0 : (0 : ℝ) < ρ := hρ0
  have hint : IntegrableOn (fun y => ‖F y - F x‖ ^ q) (closedBall x ρ) volume :=
    integrableOn_norm_sub_rpow_vec hq hF _ (isCompact_closedBall x ρ)
  have hpos : 0 < volume.real (closedBall x ρ) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hρ0).ne'
      (measure_closedBall_lt_top).ne
  have hI : ∫ y in closedBall x ρ, ‖F y - F x‖ ^ q ≤ ε * volume.real (closedBall x ρ) := by
    rw [setAverage_eq, smul_eq_mul, inv_mul_lt_iff₀ hpos] at hρ
    linarith [hρ.le, mul_comm ε (volume.real (closedBall x ρ))]
  calc ∫⁻ y in closedBall x ρ, ‖F y - F x‖ₑ ^ q
      = ∫⁻ y in closedBall x ρ, ENNReal.ofReal (‖F y - F x‖ ^ q) := by
        refine lintegral_congr fun y => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    _ = ENNReal.ofReal (∫ y in closedBall x ρ, ‖F y - F x‖ ^ q) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun y => by positivity)).symm
    _ ≤ ENNReal.ofReal (ε * volume.real (closedBall x ρ)) := ENNReal.ofReal_le_ofReal hI
    _ = ENNReal.ofReal ε * volume (closedBall x ρ) := by
        rw [ENNReal.ofReal_mul hε.le, measureReal_def,
          ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

end

end AnalysisBase.Sobolev
