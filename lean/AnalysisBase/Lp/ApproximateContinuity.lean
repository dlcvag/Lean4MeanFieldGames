/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.ApproximateLimits
import AnalysisBase.Spec.Lp.Approximate

/-!
# Approximate continuity of Lebesgue-measurable functions

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Definition 1.29 and Theorem 1.37 (p. 58).

* `AnalysisBase.Lp.ApproxContinuousAt f x` (Definition 1.29): `f : ℝ^n → ℝ^m` is approximately
  continuous at `x ∈ ℝ^n` if `HasApproxLimit f x (f x)`.
* `AnalysisBase.Lp.ae_approxContinuousAt` (Theorem 1.37): if `f : ℝ^n → ℝ^m` is `ℒⁿ`-measurable
  (`AEMeasurable f volume`), then `f` is approximately continuous `ℒⁿ`-almost everywhere.

The book proves Theorem 1.37 via Lusin's theorem and Lebesgue density points; here we deduce it
from the Lebesgue differentiation theorem (`VitaliFamily.ae_tendsto_lintegral_enorm_sub_div` on the
Besicovitch Vitali family) applied to the countable family of bounded radial clampings of a Borel
representative of `f` (cf. the Remark on p. 59 of Evans–Gariepy).
-/

set_option autoImplicit false

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def radialClamp {m : ℕ} (k : ℕ) (z : E m) : E m :=
  if ‖z‖ ≤ (k : ℝ) then z else ((k : ℝ) / ‖z‖) • z

private theorem measurable_radialClamp {m : ℕ} (k : ℕ) : Measurable (radialClamp (m := m) k) := by
  unfold radialClamp
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    ((measurable_const.div measurable_norm).smul measurable_id)

private theorem norm_radialClamp_le {m : ℕ} (k : ℕ) (z : E m) :
    ‖radialClamp k z‖ ≤ (k : ℝ) := by
  unfold radialClamp
  split_ifs with h
  · exact h
  · have hz_gt : (k : ℝ) < ‖z‖ := not_le.mp h
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (Nat.cast_nonneg k) hz_gt
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hz_pos.le),
      div_mul_cancel₀ _ hz_pos.ne']

private theorem norm_radialClamp_eq_of_gt {m : ℕ} {k : ℕ} {z : E m} (hz : (k : ℝ) < ‖z‖) :
    ‖radialClamp k z‖ = (k : ℝ) := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (Nat.cast_nonneg k) hz
  have hcz : radialClamp k z = ((k : ℝ) / ‖z‖) • z := by
    unfold radialClamp
    split_ifs with h
    · linarith
    · rfl
  rw [hcz, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']

private theorem le_norm_radialClamp_sub {m : ℕ} {k : ℕ} {z w : E m} {ε : ℝ}
    (hε : 0 < ε) (hwk : ‖w‖ + ε ≤ (k : ℝ)) (hzw : ε ≤ ‖z - w‖) :
    ε ≤ ‖radialClamp k z - radialClamp k w‖ := by
  have hw_le : ‖w‖ ≤ (k : ℝ) := by linarith
  have hcw : radialClamp k w = w := by simp [radialClamp, hw_le]
  rw [hcw]
  by_cases hz : ‖z‖ ≤ (k : ℝ)
  · have hcz : radialClamp k z = z := by simp [radialClamp, hz]
    rwa [hcz]
  · have hz_gt : (k : ℝ) < ‖z‖ := not_le.mp hz
    have hnorm : ‖radialClamp k z‖ = (k : ℝ) := norm_radialClamp_eq_of_gt hz_gt
    have htri : ‖radialClamp k z‖ ≤ ‖radialClamp k z - w‖ + ‖w‖ := by
      calc ‖radialClamp k z‖ = ‖(radialClamp k z - w) + w‖ := by congr 1; abel
        _ ≤ ‖radialClamp k z - w‖ + ‖w‖ := norm_add_le _ _
    linarith

private theorem locallyIntegrable_radialClamp_comp {n m : ℕ} {f₀ : E n → E m}
    (hf₀ : Measurable f₀) (k : ℕ) :
    LocallyIntegrable (fun y => radialClamp k (f₀ y)) (volume : Measure (E n)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hmeas : AEStronglyMeasurable (fun y => radialClamp k (f₀ y)) (volume.restrict K) :=
    ((measurable_radialClamp k).comp hf₀).aestronglyMeasurable
  exact IntegrableOn.of_bound hK.measure_lt_top hmeas (k : ℝ)
    (Eventually.of_forall fun y => norm_radialClamp_le k (f₀ y))

private theorem ae_approxContinuousAt_of_measurable {n m : ℕ} {f₀ : E n → E m}
    (hf₀ : Measurable f₀) :
    ∀ᵐ x ∂(volume : Measure (E n)), ApproxContinuousAt f₀ x := by
  have hleb : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure (E n)),
      Tendsto (fun r : ℝ =>
        (∫⁻ y in closedBall x r,
          ‖radialClamp k (f₀ y) - radialClamp k (f₀ x)‖ₑ ∂volume) /
          volume (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    intro k
    have hv :=
      (Besicovitch.vitaliFamily (volume : Measure (E n))).ae_tendsto_lintegral_enorm_sub_div
        (locallyIntegrable_radialClamp_comp hf₀ k)
    filter_upwards [hv] with x hx
    exact hx.comp (Besicovitch.tendsto_filterAt volume x)
  rw [← ae_all_iff] at hleb
  filter_upwards [hleb] with x hx ε hε
  set k : ℕ := ⌈‖f₀ x‖ + ε⌉₊
  have hwk : ‖f₀ x‖ + ε ≤ (k : ℝ) := Nat.le_ceil _
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hεtop : (ENNReal.ofReal ε)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hε0
  have hlim : Tendsto (fun r : ℝ =>
      (ENNReal.ofReal ε)⁻¹ *
        ((∫⁻ y in closedBall x r,
          ‖radialClamp k (f₀ y) - radialClamp k (f₀ x)‖ₑ ∂volume) /
          volume (closedBall x r))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hx k) (Or.inr hεtop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  set S : Set (E n) := closedBall x r ∩ {y : E n | ε ≤ ‖f₀ y - f₀ x‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_closedBall.inter
      (measurableSet_le measurable_const (hf₀.sub measurable_const).norm)
  have hmarkov : ENNReal.ofReal ε * volume S ≤
      ∫⁻ y in closedBall x r, ‖radialClamp k (f₀ y) - radialClamp k (f₀ x)‖ₑ ∂volume := by
    calc ENNReal.ofReal ε * volume S
        = ∫⁻ _ in S, ENNReal.ofReal ε ∂volume := by
            rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in S, ‖radialClamp k (f₀ y) - radialClamp k (f₀ x)‖ₑ ∂volume := by
            refine setLIntegral_mono' hS_meas fun y hy => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (le_norm_radialClamp_sub hε hwk hy.2)
      _ ≤ ∫⁻ y in closedBall x r, ‖radialClamp k (f₀ y) - radialClamp k (f₀ x)‖ₑ ∂volume :=
            lintegral_mono_set inter_subset_left
  have hvol_le : volume S ≤
      (ENNReal.ofReal ε)⁻¹ *
        ∫⁻ y in closedBall x r, ‖radialClamp k (f₀ y) - radialClamp k (f₀ x)‖ₑ ∂volume := by
    calc volume S = (ENNReal.ofReal ε)⁻¹ * (ENNReal.ofReal ε * volume S) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hmarkov
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc (volume (closedBall x r))⁻¹ * volume S
      ≤ (volume (closedBall x r))⁻¹ *
          ((ENNReal.ofReal ε)⁻¹ *
            ∫⁻ y in closedBall x r,
              ‖radialClamp k (f₀ y) - radialClamp k (f₀ x)‖ₑ ∂volume) :=
        mul_le_mul' le_rfl hvol_le
    _ = (ENNReal.ofReal ε)⁻¹ *
          ((volume (closedBall x r))⁻¹ *
            ∫⁻ y in closedBall x r,
              ‖radialClamp k (f₀ y) - radialClamp k (f₀ x)‖ₑ ∂volume) := by
        ring

/-- **Measurability and approximate continuity** (Evans–Gariepy, Theorem 1.37, p. 58): every
`ℒⁿ`-measurable function `f : ℝ^n → ℝ^m` (`AEMeasurable f volume`) is approximately continuous
`ℒⁿ`-almost everywhere. -/
theorem ae_approxContinuousAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : AEMeasurable f volume) :
    ∀ᵐ x ∂volume, ApproxContinuousAt f x := by
  set f₀ : E n → E m := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.measurable_mk
  have hae : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  have hnull : volume {y : E n | f y ≠ f₀ y} = 0 := hae
  filter_upwards [hae, ae_approxContinuousAt_of_measurable hf₀_meas] with x hfx hx ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx ε hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun r => ?_)
  have hsub : closedBall x r ∩ {y : E n | ε ≤ ‖f y - f x‖} ⊆
      (closedBall x r ∩ {y : E n | ε ≤ ‖f₀ y - f₀ x‖}) ∪ {y : E n | f y ≠ f₀ y} := by
    intro y ⟨hyr, hyε⟩
    by_cases hy : f y = f₀ y
    · exact Or.inl ⟨hyr, by simpa [hy, hfx] using hyε⟩
    · exact Or.inr hy
  have hle : volume (closedBall x r ∩ {y : E n | ε ≤ ‖f y - f x‖}) ≤
      volume (closedBall x r ∩ {y : E n | ε ≤ ‖f₀ y - f₀ x‖}) := by
    calc volume (closedBall x r ∩ {y : E n | ε ≤ ‖f y - f x‖})
        ≤ volume ((closedBall x r ∩ {y : E n | ε ≤ ‖f₀ y - f₀ x‖}) ∪
            {y : E n | f y ≠ f₀ y}) := measure_mono hsub
      _ ≤ volume (closedBall x r ∩ {y : E n | ε ≤ ‖f₀ y - f₀ x‖}) +
            volume {y : E n | f y ≠ f₀ y} := measure_union_le _ _
      _ = volume (closedBall x r ∩ {y : E n | ε ≤ ‖f₀ y - f₀ x‖}) := by rw [hnull, add_zero]
  exact ENNReal.div_le_div_right hle _

end AnalysisBase.Lp
