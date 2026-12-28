/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDecompPairing

/-!
# The good points in the proof of Theorem 6.1

Evans–Gariepy, revised edition, Theorem 6.1 (p. 258), Step 1 of the proof: `ℒⁿ`-almost every `x`
satisfies

* (a) `⨍_{B(x,r)} |f(y) - f(x)| dy → 0`,
* (b) `⨍_{B(x,r)} |g(y) - g(x)| dy → 0`, where `g` is the printed `Df`,
* (c) `|[Df]_s|(B(x,r)) / rⁿ → 0`, where `|[Df]_s|(B(x,r))` is `μ (B(x,r) ∩ N)`.

The averages are stated as the ratios `(∫⁻_{B(x,r)} ‖·‖ₑ) / ℒⁿ(B(x,r))` in `[0, ∞]` that
Mathlib's Lebesgue–Besicovitch theorems give, with closed balls.

## Main results

* `IsBVGoodPoint`, `ae_isBVGoodPoint`: (a), (b), (c) hold for almost every `x`.
* `BVDecomp.mass_le_of_good`: at a good point `μ (B(x, ρ)) ≤ (‖g x‖ + 2) ℒⁿ(B(x, ρ))` for small
  `ρ`. The printed proof uses this silently on p. 259 (last line of the display), where it needs
  `‖Df‖(B(rs + ε)) ≤ C (rs + ε)ⁿ`; it follows from (b) and (c) and `|σ| = 1`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

variable {d : ℕ} {f : E d → ℝ} {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}

/-- Conditions (a), (b), (c) of Step 1 (Evans–Gariepy, p. 258) at the point `x`. -/
structure IsBVGoodPoint (f : E d → ℝ) (g : E d → E d) (μ : Measure (E d)) (N : Set (E d))
    (x : E d) : Prop where
  fa : Tendsto (fun r : ℝ => (∫⁻ y in closedBall x r, ‖f y - f x‖ₑ) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 0)
  gb : Tendsto (fun r : ℝ => (∫⁻ y in closedBall x r, ‖g y - g x‖ₑ) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 0)
  sc : Tendsto (fun r : ℝ => μ (closedBall x r ∩ N) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 0)

/-- The volume of a closed ball in terms of the volume of the unit ball. -/
theorem volume_closedBall_eq (x : E d) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : E d) 1) := by
  rw [Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace_fin]

theorem volume_closedBall_pos' (x : E d) {r : ℝ} (hr : 0 < r) : 0 < volume (closedBall x r) :=
  measure_closedBall_pos _ _ hr

theorem volume_closedBall_ne_top (x : E d) (r : ℝ) : volume (closedBall x r) ≠ ⊤ :=
  (measure_closedBall_lt_top).ne

/-- Almost every point is a good point (Step 1, Evans–Gariepy, p. 258). -/
theorem BVDecomp.ae_isBVGoodPoint (h : BVDecomp f μ σ g N) :
    ∀ᵐ x : E d, IsBVGoodPoint f g μ N x := by
  have hA := (Besicovitch.vitaliFamily (volume : Measure (E d))).ae_tendsto_lintegral_enorm_sub_div
    h.hfloc
  have hB := (Besicovitch.vitaliFamily (volume : Measure (E d))).ae_tendsto_lintegral_enorm_sub_div
    h.hg
  have := h.isFiniteMeasureOnCompacts
  have hC := (Besicovitch.vitaliFamily (volume : Measure (E d))).ae_tendsto_rnDeriv
    (μ.restrict N)
  have hsing : (μ.restrict N) ⟂ₘ (volume : Measure (E d)) := by
    refine ⟨Nᶜ, h.hN.compl, ?_, ?_⟩
    · simp [Measure.restrict_apply h.hN.compl]
    · simpa using h.hN0
  have hD := Measure.rnDeriv_eq_zero_of_mutuallySingular hsing
    (Measure.AbsolutelyContinuous.rfl : (volume : Measure (E d)) ≪ volume)
  filter_upwards [hA, hB, hC, hD] with x h1 h2 h3 h4
  have hx := Besicovitch.tendsto_filterAt (volume : Measure (E d)) x
  refine ⟨h1.comp hx, h2.comp hx, ?_⟩
  have h5 := h3.comp hx
  rw [show (μ.restrict N).rnDeriv volume x = 0 from h4] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [Measure.restrict_apply measurableSet_closedBall]

/-- At a good point, `μ (B(x, ρ)) ≤ (‖g x‖ + 2) ℒⁿ(B(x, ρ))` for small `ρ`. -/
theorem BVDecomp.mass_le_of_good (h : BVDecomp f μ σ g N) {x : E d}
    (hx : IsBVGoodPoint f g μ N x) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, μ (closedBall x ρ) ≤ (‖g x‖ₑ + 2) * volume (closedBall x ρ) := by
  filter_upwards [hx.gb.eventually (ge_mem_nhds one_pos), hx.sc.eventually (ge_mem_nhds one_pos),
    self_mem_nhdsWithin] with ρ h1 h2 hρ
  have hρ' : (0 : ℝ) < ρ := hρ
  have hne0 := (volume_closedBall_pos' x hρ').ne'
  have hnet := volume_closedBall_ne_top x ρ
  rw [ENNReal.div_le_iff hne0 hnet, one_mul] at h1 h2
  have hB : MeasurableSet (closedBall x ρ) := measurableSet_closedBall
  have hsplit := measure_inter_add_sdiff (μ := μ) (closedBall x ρ) h.hN
  have hcompl : μ (closedBall x ρ \ N) = ∫⁻ y in closedBall x ρ, ‖g y‖ₑ := by
    have := congrArg (fun m : Measure (E d) => m (closedBall x ρ)) h.restrict_compl_eq
    simp only [Measure.restrict_apply hB, withDensity_apply _ hB] at this
    rwa [sdiff_eq]
  have hint : ∫⁻ y in closedBall x ρ, ‖g y‖ₑ ≤ ‖g x‖ₑ * volume (closedBall x ρ) +
      volume (closedBall x ρ) := by
    calc ∫⁻ y in closedBall x ρ, ‖g y‖ₑ ≤ ∫⁻ y in closedBall x ρ, (‖g x‖ₑ + ‖g y - g x‖ₑ) := by
          refine lintegral_mono fun y => ?_
          simpa [add_comm] using enorm_add_le (g y - g x) (g x)
      _ = ‖g x‖ₑ * volume (closedBall x ρ) + ∫⁻ y in closedBall x ρ, ‖g y - g x‖ₑ := by
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := by gcongr
  calc μ (closedBall x ρ) = μ (closedBall x ρ ∩ N) + μ (closedBall x ρ \ N) := hsplit.symm
    _ ≤ volume (closedBall x ρ) + (‖g x‖ₑ * volume (closedBall x ρ) +
          volume (closedBall x ρ)) := by rw [hcompl]; gcongr
    _ = (‖g x‖ₑ + 2) * volume (closedBall x ρ) := by ring

end AnalysisBase.BoundedVariation
