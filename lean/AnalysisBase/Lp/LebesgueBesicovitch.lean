/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Lebesgue–Besicovitch differentiation and Lebesgue points for Radon measures

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015):

* Theorem 1.32 (p. 53), `AnalysisBase.Lp.ae_tendsto_average_closedBall`: for a Radon measure `μ`
  on `ℝ^n` and `f ∈ L¹_loc(ℝ^n, μ)`, the averages of `f` over the closed balls `B(x, r)` tend to
  `f x` as `r → 0` for `μ`-a.e. `x`.
* Theorem 1.33 (p. 54), `AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow`: for `f ∈ L^p_loc`,
  `1 ≤ p < ∞`, `μ`-a.e. `x` is a Lebesgue point, `⨍_{B(x,r)} |f - f x|^p dμ → 0`.

The book's Radon measure (a Borel regular outer measure finite on compact sets) is a measure
`μ` on the Borel `σ`-algebra of `EuclideanSpace ℝ (Fin n)` with `IsLocallyFiniteMeasure μ`; on
`ℝ^n` such a measure is automatically regular. `B(x, r)` is the closed ball `Metric.closedBall`,
as in the book, and `⨍` is Mathlib's average with respect to `μ` restricted to the ball. `L^p_loc`
is stated as `MemLp f p (μ.restrict K)` for every compact `K`.
-/

noncomputable section

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section Differentiation

variable {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]

/-- **Lebesgue–Besicovitch Differentiation Theorem** (Evans–Gariepy, Theorem 1.32, p. 53).
For a locally finite Borel measure `μ` on `ℝ^n` and `f ∈ L¹_loc(ℝ^n, μ)`, for `μ`-a.e. `x` the
averages of `f` over `closedBall x r` tend to `f x` as `r → 0⁺`. -/
theorem ae_tendsto_average_closedBall {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average hf] with x hx
  exact hx.comp (Besicovitch.tendsto_filterAt μ x)

end Differentiation

section LebesguePoints

variable {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]

/-- Elementary inequality `|a - c|^p ≤ 2^(p-1) (|a - b|^p + |b - c|^p)` for `p ≥ 1`. -/
private lemma norm_sub_rpow_le (a b c : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ‖a - c‖ ^ p ≤ 2 ^ (p - 1) * (‖a - b‖ ^ p + ‖b - c‖ ^ p) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖a - b‖₊ ‖b - c‖₊ hp
  have h' : ((‖a - b‖₊ + ‖b - c‖₊ : ℝ≥0) : ℝ) ^ p ≤
      ((2 : ℝ≥0) ^ (p - 1) * (‖a - b‖₊ ^ p + ‖b - c‖₊ ^ p) : ℝ≥0) := by
    rw [← NNReal.coe_rpow]; exact_mod_cast h
  have h'' : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub a b c
  calc ‖a - c‖ ^ p ≤ (‖a - b‖ + ‖b - c‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) h'' (by linarith)
    _ ≤ _ := by simpa using h'

/-- If `f ∈ L^p_loc`, then `|f - c|^p` is integrable on every compact set. -/
private lemma integrableOn_norm_sub_rpow {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp f (ENNReal.ofReal p) (μ.restrict K)) (c : ℝ) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) : IntegrableOn (fun y => ‖f y - c‖ ^ p) K μ := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h := (hf K hK).sub (memLp_const c)
  have h0 : ENNReal.ofReal p ≠ 0 := by simpa using (by linarith : 0 < p)
  have := h.integrable_norm_rpow h0 ENNReal.ofReal_ne_top
  simpa [IntegrableOn, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using this

/-- **Lebesgue points for Radon measures** (Evans–Gariepy, Theorem 1.33, p. 54).
Let `μ` be a locally finite Borel measure on `ℝ^n` and `f ∈ L^p_loc(ℝ^n, μ)` for some
`1 ≤ p < ∞` (here: `MemLp f p (μ.restrict K)` for every compact `K`). Then for `μ`-a.e. `x`,
`⨍_{B(x,r)} |f y - f x|^p dμ(y) → 0` as `r → 0⁺`, `B(x, r)` a closed ball. -/
theorem ae_tendsto_average_norm_sub_rpow {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp f (ENNReal.ofReal p) (μ.restrict K)) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖f y - f x‖ ^ p ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hloc : ∀ c : ℝ, LocallyIntegrable (fun y => ‖f y - c‖ ^ p) μ := fun c =>
    locallyIntegrable_iff.2 fun K hK => integrableOn_norm_sub_rpow μ hp hf c hK
  have hae : ∀ᵐ x ∂μ, ∀ q : ℚ, Tendsto
      (fun r : ℝ => ⨍ y in closedBall x r, ‖f y - (q : ℝ)‖ ^ p ∂μ) (𝓝[>] 0)
      (𝓝 (‖f x - (q : ℝ)‖ ^ p)) :=
    ae_all_iff.2 fun q => ae_tendsto_average_closedBall μ (hloc (q : ℝ))
  filter_upwards [hae] with x hx
  rw [tendsto_order]
  have hnn : ∀ r : ℝ, 0 ≤ ⨍ y in closedBall x r, ‖f y - f x‖ ^ p ∂μ := fun r => by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => by positivity)
  refine ⟨fun a ha => Eventually.of_forall fun r => lt_of_lt_of_le ha (hnn r), fun ε hε => ?_⟩
  -- choose a rational `q` close to `f x`
  have hcont : Continuous fun t : ℝ => 2 ^ p * ‖f x - t‖ ^ p :=
    continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
      fun _ => Or.inr (by linarith))
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hcont.isOpen_preimage (Iio ε) isOpen_Iio)
    ⟨f x, by simpa [Real.zero_rpow (by linarith : p ≠ 0)] using hε⟩
  have hq' : 2 ^ p * ‖f x - (q : ℝ)‖ ^ p < ε := hq
  set c : ℝ := ‖(q : ℝ) - f x‖ ^ p with hc
  have hc' : ‖f x - (q : ℝ)‖ ^ p = c := by rw [hc, norm_sub_rev]
  have hlim : Tendsto (fun r : ℝ => 2 ^ (p - 1) * (⨍ y in closedBall x r, ‖f y - (q : ℝ)‖ ^ p ∂μ
      + c)) (𝓝[>] 0) (𝓝 (2 ^ (p - 1) * (c + c))) :=
    ((hc' ▸ hx q).add_const c).const_mul _
  have hval : 2 ^ (p - 1) * (c + c) < ε := by
    have : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; field_simp
    calc 2 ^ (p - 1) * (c + c) = 2 ^ p * c := by rw [this]; ring
      _ = 2 ^ p * ‖f x - (q : ℝ)‖ ^ p := by rw [hc']
      _ < ε := hq'
  filter_upwards [hlim.eventually (gt_mem_nhds hval)] with r hr
  refine lt_of_le_of_lt ?_ hr
  have hint1 : IntegrableOn (fun y => ‖f y - (q : ℝ)‖ ^ p) (closedBall x r) μ :=
    integrableOn_norm_sub_rpow μ hp hf _ (isCompact_closedBall x r)
  have hint2 : IntegrableOn (fun y => ‖f y - f x‖ ^ p) (closedBall x r) μ :=
    integrableOn_norm_sub_rpow μ hp hf _ (isCompact_closedBall x r)
  have hint3 : IntegrableOn (fun y => 2 ^ (p - 1) * (‖f y - (q : ℝ)‖ ^ p + c))
      (closedBall x r) μ :=
    (hint1.add (integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne)).const_mul _
  have hmono : ∫ y in closedBall x r, ‖f y - f x‖ ^ p ∂μ ≤
      2 ^ (p - 1) * (∫ y in closedBall x r, ‖f y - (q : ℝ)‖ ^ p ∂μ
        + μ.real (closedBall x r) * c) := by
    calc ∫ y in closedBall x r, ‖f y - f x‖ ^ p ∂μ
        ≤ ∫ y in closedBall x r, 2 ^ (p - 1) * (‖f y - (q : ℝ)‖ ^ p + c) ∂μ :=
          integral_mono hint2 hint3 fun y => by
            simpa [hc, norm_sub_rev] using norm_sub_rpow_le (f y) (q : ℝ) (f x) hp
      _ = _ := by
          rw [integral_const_mul, integral_add hint1
            (integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne), setIntegral_const]
          simp [smul_eq_mul, mul_comm]
  have hA : ⨍ y in closedBall x r, ‖f y - (q : ℝ)‖ ^ p ∂μ ≥ 0 := by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => by positivity)
  have hc0 : 0 ≤ c := by positivity
  rw [setAverage_eq, smul_eq_mul]
  by_cases hm : μ.real (closedBall x r) = 0
  · rw [hm, inv_zero, zero_mul]
    have := hA; positivity
  · calc (μ.real (closedBall x r))⁻¹ * ∫ y in closedBall x r, ‖f y - f x‖ ^ p ∂μ
        ≤ (μ.real (closedBall x r))⁻¹ * (2 ^ (p - 1) * (∫ y in closedBall x r,
            ‖f y - (q : ℝ)‖ ^ p ∂μ + μ.real (closedBall x r) * c)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 measureReal_nonneg)
      _ = 2 ^ (p - 1) * ((μ.real (closedBall x r))⁻¹ * ∫ y in closedBall x r,
            ‖f y - (q : ℝ)‖ ^ p ∂μ + c) := by
          field_simp
      _ = _ := by rw [setAverage_eq, smul_eq_mul]

end LebesguePoints

end AnalysisBase.Lp
