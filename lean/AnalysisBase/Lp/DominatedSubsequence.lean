/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Dominated subsequences of `Lᵖ`-convergent sequences

Select a subsequence whose errors from the limit have summable `Lᵖ` norms. The sum of their
absolute values lies in `Lᵖ` and gives a common bound after adding the absolute value of the limit.
Mathlib's pointwise summability theorem also gives almost everywhere convergence. This argument
includes `p = ∞` and does not require a finite or sigma-finite measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- Transfer the sum in `Lp` to the pointwise sum of representatives.
Adapted from the helper in `AnalysisBase.Domains.PeriodicConvolution`. -/
private theorem memLp_tsum_of_tsum_eLpNorm_ne_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℕ → α → ℝ} (h : ∑' k, eLpNorm (g k) p μ ≠ ⊤) :
    MemLp (fun x => ∑' k, g k x) p μ := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hg (k : ℕ) : MemLp (g k) p μ :=
    (ENNReal.le_tsum k).trans_lt h.lt_top
  let G : ℕ → MeasureTheory.Lp ℝ p μ := fun k => (hg k).toLp (g k)
  have hG : ∑' k, ‖G k‖ₑ ≠ ⊤ := by simpa [G] using h
  have hGg : ∀ᵐ x ∂μ, ∀ k, G k x = g k x :=
    ae_all_iff.mpr fun k => (hg k).coeFn_toLp
  have heq : (fun x => (∑' k, G k) x) =ᵐ[μ] fun x => ∑' k, g k x := by
    filter_upwards [MeasureTheory.Lp.coeFn_tsum hG, hGg] with x hx hx'
    exact hx.trans (tsum_congr fun k => hx' k)
  exact (memLp_congr_ae heq).mp (MeasureTheory.Lp.memLp _)

/-- **A partial converse of dominated convergence.** A sequence converging in `Lᵖ`, `1 ≤ p`, has a
subsequence converging almost everywhere and dominated by a single function in `Lᵖ`. -/
theorem exists_subseq_ae_tendsto_dominated {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hf₀ : MemLp f₀ p μ) (hlim : Tendsto (fun n => eLpNorm (f n - f₀) p μ) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (h : α → ℝ), StrictMono φ ∧ MemLp h p μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (f₀ x))) ∧
      ∀ k, ∀ᵐ x ∂μ, |f (φ k) x| ≤ h x := by
  have hpos (k : ℕ) : (0 : ℝ≥0∞) < (2⁻¹) ^ k :=
    bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (by norm_num))
  obtain ⟨φ, hφ, hbound⟩ := extraction_forall_of_eventually
    (fun k : ℕ => hlim.eventually
      (gt_mem_nhds (hpos k)))
  have hsum : ∑' k, eLpNorm (f (φ k) - f₀) p μ ≠ ⊤ := by
    apply ne_of_lt
    calc
      ∑' k, eLpNorm (f (φ k) - f₀) p μ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k :=
        ENNReal.tsum_le_tsum fun k => (hbound k).le
      _ = 2 := ENNReal.tsum_geometric_two
      _ < ⊤ := by norm_num
  have hnormsum : ∑' k, eLpNorm (fun x => ‖f (φ k) x - f₀ x‖) p μ ≠ ⊤ := by
    simpa only [← Pi.sub_apply, eLpNorm_norm _ ((hf _).sub hf₀).aestronglyMeasurable]
      using hsum
  have hs := summable_norm_of_tsum_eLpNorm_ne_top hp hsum
  refine ⟨φ, (fun x => ‖f₀ x‖ + ∑' k, ‖f (φ k) x - f₀ x‖), hφ,
    hf₀.norm.add (memLp_tsum_of_tsum_eLpNorm_ne_top hp hnormsum), ?_, ?_⟩
  · filter_upwards [hs] with x hx
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero
  · intro k
    filter_upwards [hs] with x hx
    have hk : ‖f (φ k) x - f₀ x‖ ≤ ∑' j, ‖f (φ j) x - f₀ x‖ :=
      hx.le_tsum k (fun j _ => norm_nonneg _)
    calc
      |f (φ k) x| = ‖f₀ x + (f (φ k) x - f₀ x)‖ := by
        rw [← add_sub_assoc, add_sub_cancel_left, Real.norm_eq_abs]
      _ ≤ ‖f₀ x‖ + ‖f (φ k) x - f₀ x‖ := norm_add_le _ _
      _ ≤ ‖f₀ x‖ + ∑' j, ‖f (φ j) x - f₀ x‖ := add_le_add le_rfl hk

end AnalysisBase.Lp
