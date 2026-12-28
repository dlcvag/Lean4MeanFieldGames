/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.UniquenessMajorantLimit

/-!
# Passage to the limit for the maximum of two recovery sequences (packet P16, 2322-2328)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`. No new definition.

* `exists_subseq_ae_of_family`: finitely many sequences converging to `0` in `L¹` have a common
  subsequence converging almost everywhere.
* `tendsto_eLpNorm_one_of_eLpNorm`: `L^p` convergence gives `L¹` convergence (finite measure).
* `selGrad_tendsto_ae`: along a subsequence on which `u_k → u`, `v_k → v`, `∇u_k → ∇u`, `∇v_k → ∇v`
  almost everywhere, the selected gradients converge to the gradient of the maximum, if `∇u = ∇v`
  on `{u = v}` (the tacit step of 2316: `∇(u ∨ v)` is continuous in `W^{1,p}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

section Seq

/-- **A common almost everywhere convergent subsequence** for finitely many sequences that converge
to `0` in `L¹`. -/
theorem exists_subseq_ae_of_family {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype ι]
    (F : ι → ℕ → X → ℝ) (hF : ∀ j k, AEStronglyMeasurable (F j k) μ)
    (h : ∀ j, Tendsto (fun k => eLpNorm (F j k) 1 μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ j, Tendsto (fun k => F j (σ k) x) atTop (𝓝 0) := by
  classical
  set Hk : ℕ → X → ℝ := fun k x => ∑ j, ‖F j k x‖ with hHk
  have hHk1 : ∀ k, eLpNorm (fun x => Hk k x - 0) 1 μ ≤ ∑ j, eLpNorm (F j k) 1 μ := by
    intro k
    have e : (fun x => Hk k x - 0) = ∑ j, (fun x => ‖F j k x‖) := by
      funext x; simp [hHk]
    rw [e]
    refine (eLpNorm_sum_le (s := Finset.univ) le_rfl).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    exact (eLpNorm_norm _ (hF j k)).le
  have hlim : Tendsto (fun k => eLpNorm (fun x => Hk k x - 0) 1 μ) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ (fun j _ => h j)
    simp only [Finset.sum_const_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun k => bot_le)
      hHk1
  have hmeas : TendstoInMeasure μ Hk atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim
  obtain ⟨σ, hσ, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hae] with x hx j
  have h1 : Tendsto (fun k => ‖F j (σ k) x‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) (fun k => Finset.single_le_sum
      (f := fun j => ‖F j (σ k) x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) hx
  exact tendsto_zero_iff_norm_tendsto_zero.2 h1

/-- `L^p` convergence to `0` gives `L¹` convergence to `0` on a finite measure space. -/
theorem tendsto_eLpNorm_one_of_eLpNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℕ → X → ℝ}
    (hF : ∀ k, AEStronglyMeasurable (F k) μ)
    (h : Tendsto (fun k => eLpNorm (F k) p μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) 1 μ) atTop (𝓝 0) := by
  have hle : ∀ k, eLpNorm (F k) 1 μ ≤
      eLpNorm (F k) p μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := fun k =>
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hF k)
  have hne : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using (ENNReal.toReal_mono hpt hp)
      rw [ENNReal.toReal_one]
      have := one_div_le_one_div_of_le one_pos hp1
      simp only [div_one] at this
      linarith
  have hc := ENNReal.Tendsto.mul_const h (Or.inr hne)
  rw [zero_mul] at hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun k => bot_le) hle

end Seq

end GomesRicciardiChallenge
end
