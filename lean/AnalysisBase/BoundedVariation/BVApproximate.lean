/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDifferentiabilityGoodPoints

/-!
# From an `L¹` remainder estimate to approximate differentiability

Evans–Gariepy, revised edition, proof of Theorem 6.4 and Remark (i) (pp. 263–264). The printed
text derives `ap Df = Df` from the `L¹` form of Theorem 6.1, `(⋆⋆)` on p. 260. This file proves
that step by the Chebyshev inequality: if
`⨍_{B(x,r)} |u| = o(r)` and `u(x) = 0` then, for every `ε > 0`,
`ℒⁿ({y ∈ B̄(x, r) : ε |y - x| < |u(y)|}) / ℒⁿ(B̄(x, r)) → 0`.

The printed proof starts from the same `L¹` estimate and argues by contradiction, with a sequence
`r_j → 0` and the annuli `B(x, r_j) - B(x, σ r_j)`. Here the estimate is direct.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- **Chebyshev's inequality for the remainder** (Evans–Gariepy, p. 264): see the module
docstring. -/
theorem tendsto_density_of_l1 {x : E d} {u : E d → ℝ} (hux : u x = 0)
    (hum : AEStronglyMeasurable u volume)
    (hl1 : Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ * ⨍⁻ y in ball x r, ‖u y‖ₑ ∂volume)
      (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ => volume (closedBall x r ∩ {y | ε * ‖y - x‖ < ‖u y‖}) /
      volume (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ r : ℝ, closedBall x r ∩ {y | ε * ‖y - x‖ < ‖u y‖} = ∅ := fun r => by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have : y = x := Subsingleton.elim _ _
      have h2 := hy.2
      simp only [mem_ofPred_eq, this, sub_self, norm_zero, mul_zero, hux] at h2
      exact lt_irrefl _ h2
    simp only [h0, measure_empty, ENNReal.zero_div]
    exact tendsto_const_nhds
  rw [ENNReal.tendsto_nhds_zero]
  suffices H : ∀ τ : ℝ≥0∞, 0 < τ → τ ≠ ⊤ → ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume (closedBall x r ∩ {y | ε * ‖y - x‖ < ‖u y‖}) / volume (closedBall x r) ≤ τ by
    intro τ hτ
    filter_upwards [H (min τ 1) (lt_min hτ one_pos)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))] with r hr
    exact hr.trans (min_le_left _ _)
  intro τ hτ hτt
  have hτ2 : τ / 2 ≠ 0 := (ENNReal.div_pos hτ.ne' (by norm_num)).ne'
  have hτ2t : τ / 2 ≠ ⊤ := ENNReal.div_ne_top hτt (by norm_num)
  set t : ℝ := (τ / 2).toReal with ht
  have ht0 : 0 < t := ENNReal.toReal_pos hτ2 hτ2t
  set σ : ℝ := min (1 / 2) t with hσ
  have hσ0 : 0 < σ := lt_min (by norm_num) ht0
  have hσ1 : σ ≤ 1 / 2 := min_le_left _ _
  have hσd : ENNReal.ofReal (σ ^ d) ≤ τ / 2 := by
    have : σ ^ d ≤ t := (pow_le_of_le_one hσ0.le (by linarith) hd.ne').trans (min_le_right _ _)
    calc ENNReal.ofReal (σ ^ d) ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal this
      _ = τ / 2 := ENNReal.ofReal_toReal hτ2t
  set M : ℝ≥0∞ := ENNReal.ofReal (2 ^ (d + 1) / (ε * σ)) with hM
  have hMt : M + 1 ≠ ⊤ := by simp [hM]
  set η : ℝ≥0∞ := (τ / 2) / (M + 1) with hη
  have hη0 : 0 < η := ENNReal.div_pos hτ2 hMt
  have hMη : M * η ≤ τ / 2 := by
    calc M * η ≤ (M + 1) * η := by gcongr; exact le_self_add
      _ ≤ τ / 2 := ENNReal.mul_div_le
  -- the estimate at the radius `2 r`
  have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (2 * r)⁻¹ *
      ⨍⁻ y in ball x (2 * r), ‖u y‖ₑ ∂volume ≤ η := by
    have h1 := (ENNReal.tendsto_nhds_zero.1 hl1) η hη0
    have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos two_pos (show (0 : ℝ) < r from hr)
    exact h2.eventually h1
  filter_upwards [hl, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  set VC : ℝ≥0∞ := volume (closedBall x r) with hVC
  have hVC0 : VC ≠ 0 := (volume_closedBall_pos' x hr0').ne'
  have hVCt : VC ≠ ⊤ := volume_closedBall_ne_top x r
  have hV2 : volume (ball x (2 * r)) = 2 ^ d * VC := by
    rw [Measure.addHaar_ball_of_pos volume x (by positivity), finrank_euclideanSpace_fin,
      hVC, volume_closedBall_eq x hr0'.le, mul_pow, ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    ring
  have hVσ : volume (closedBall x (σ * r)) = ENNReal.ofReal (σ ^ d) * VC := by
    rw [hVC, volume_closedBall_eq x (by positivity), volume_closedBall_eq x hr0'.le, mul_pow,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  set S : Set (E d) := ball x (2 * r) ∩ {y | ENNReal.ofReal (ε * σ * r) ≤ ‖u y‖ₑ} with hS
  have hsub : closedBall x r ∩ {y | ε * ‖y - x‖ < ‖u y‖} ⊆ closedBall x (σ * r) ∪ S := by
    intro y hy
    by_cases hyσ : ‖y - x‖ ≤ σ * r
    · exact Or.inl (by rw [mem_closedBall_iff_norm]; exact hyσ)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [mem_ball_iff_norm]
        have := mem_closedBall_iff_norm.1 hy.1
        linarith
      · rw [mem_ofPred_eq, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ε * (σ * r) < ε * ‖y - x‖ := mul_lt_mul_of_pos_left (not_le.1 hyσ) hε
        have h2 := hy.2
        simp only [mem_ofPred_eq] at h2
        nlinarith
  -- Chebyshev
  have hmark : ENNReal.ofReal (ε * σ * r) * volume S ≤ ∫⁻ y in ball x (2 * r), ‖u y‖ₑ := by
    have h := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (ball x (2 * r)))
      (f := fun y => ‖u y‖ₑ) hum.enorm.restrict (ENNReal.ofReal (ε * σ * r))
    refine le_trans (mul_le_mul' le_rfl ?_) h
    rw [Measure.restrict_apply' measurableSet_ball, hS, inter_comm]
  have hint : (∫⁻ y in ball x (2 * r), ‖u y‖ₑ) ≤
      ENNReal.ofReal (2 * r) * η * (2 ^ d * VC) := by
    have hVb : volume (ball x (2 * r)) ≠ 0 :=
        (measure_ball_pos _ _ (by positivity : (0 : ℝ) < 2 * r)).ne'
    have hVbt : volume (ball x (2 * r)) ≠ ⊤ := measure_ball_lt_top.ne
    rw [setLAverage_eq, ← mul_div_assoc] at hr
    have h1 : ENNReal.ofReal (2 * r)⁻¹ * (∫⁻ y in ball x (2 * r), ‖u y‖ₑ) ≤
        η * volume (ball x (2 * r)) := by
      exact (ENNReal.div_le_iff hVb hVbt).1 hr
    have hinv : ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity)]; simp
    calc (∫⁻ y in ball x (2 * r), ‖u y‖ₑ)
        = ENNReal.ofReal (2 * r) * (ENNReal.ofReal (2 * r)⁻¹ *
          ∫⁻ y in ball x (2 * r), ‖u y‖ₑ) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal (2 * r) * (η * volume (ball x (2 * r))) := mul_le_mul' le_rfl h1
      _ = ENNReal.ofReal (2 * r) * η * (2 ^ d * VC) := by rw [hV2]; ring
  have hS : volume S ≤ M * η * VC := by
    have hp0 : ENNReal.ofReal (ε * σ * r) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hpt : ENNReal.ofReal (ε * σ * r) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 : ENNReal.ofReal (ε * σ * r) * volume S ≤
        ENNReal.ofReal (ε * σ * r) * (M * η * VC) := by
      refine hmark.trans (hint.trans (le_of_eq ?_))
      have e : ENNReal.ofReal (ε * σ * r) * M = ENNReal.ofReal (2 * r) * 2 ^ d := by
        rw [hM, ← ENNReal.ofReal_mul (by positivity)]
        have : ε * σ * r * (2 ^ (d + 1) / (ε * σ)) = 2 * r * 2 ^ d := by
          field_simp; ring
        rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
      calc ENNReal.ofReal (2 * r) * η * (2 ^ d * VC)
          = (ENNReal.ofReal (2 * r) * 2 ^ d) * η * VC := by ring
        _ = ENNReal.ofReal (ε * σ * r) * (M * η * VC) := by rw [← e]; ring
    calc volume S = (ENNReal.ofReal (ε * σ * r))⁻¹ * (ENNReal.ofReal (ε * σ * r) * volume S) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hpt, one_mul]
      _ ≤ (ENNReal.ofReal (ε * σ * r))⁻¹ * (ENNReal.ofReal (ε * σ * r) * (M * η * VC)) :=
          mul_le_mul' le_rfl h1
      _ = M * η * VC := by rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hpt, one_mul]
  calc volume (closedBall x r ∩ {y | ε * ‖y - x‖ < ‖u y‖}) / VC
      ≤ (ENNReal.ofReal (σ ^ d) * VC + M * η * VC) / VC := by
        gcongr
        calc _ ≤ volume (closedBall x (σ * r) ∪ S) := measure_mono hsub
          _ ≤ volume (closedBall x (σ * r)) + volume S := measure_union_le _ _
          _ ≤ _ := by rw [hVσ]; gcongr
    _ = ENNReal.ofReal (σ ^ d) + M * η := by
        rw [← add_mul, ENNReal.mul_div_cancel_right hVC0 hVCt]
    _ ≤ τ / 2 + τ / 2 := add_le_add hσd hMη
    _ = τ := ENNReal.add_halves τ

end AnalysisBase.BoundedVariation
