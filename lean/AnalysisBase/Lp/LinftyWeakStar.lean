/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualitySigmaFinite

/-!
# Weak-* Sequential Compactness in `L^∞`

On a σ-finite measure space with a countably generated σ-algebra, every sequence of measurable
functions uniformly bounded by `C` almost everywhere has a subsequence converging weak-* in
`σ(L^∞, L¹)` to a measurable function bounded by `C` almost everywhere (Brezis, Section 4.3,
part C (ii)).

## Main results

* `AnalysisBase.Lp.exists_subseq_weakStar_tendsto_Linfty`: weak-* sequential compactness of
  bounded sequences in `L^∞(μ)` on a countably generated σ-finite measure space.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-- **Bounded sequences in `L^∞` have weak-* convergent subsequences.** On a σ-finite measure
space with a countably generated σ-algebra, a sequence bounded by `C` almost everywhere has a
subsequence converging weak-* to a function bounded by `C` almost everywhere. -/
theorem exists_subseq_weakStar_tendsto_Linfty {α : Type*} {_ : MeasurableSpace α}
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SigmaFinite μ] {f : ℕ → α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : α → ℝ), StrictMono φ ∧ AEStronglyMeasurable g μ ∧
      (∀ᵐ x ∂μ, |g x| ≤ C) ∧
      ∀ h : α → ℝ, Integrable h μ →
        Tendsto (fun k => ∫ x, f (φ k) x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)) := by
  by_cases hC_nonneg : 0 ≤ C
  · have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    have hf_norm : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ C := by
      intro n
      filter_upwards [hC n] with x hx
      simpa [Real.norm_eq_abs] using hx
    have hf_mem : ∀ n, MemLp (f n) ∞ μ := fun n => memLp_top_of_bound (hf n) C (hf_norm n)
    let Fn : ℕ → Lp ℝ ∞ μ := fun n => (hf_mem n).toLp (f n)
    have hFn_norm : ∀ n, ‖Fn n‖ ≤ C := by
      intro n
      rw [Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal hC_nonneg ?_
      rw [eLpNorm_exponent_top (hf n)]
      exact eLpNormEssSup_le_of_ae_bound (hf_norm n)
    let ψ : ℕ → StrongDual ℝ (Lp ℝ 1 μ) :=
      fun n => (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (Fn n)
    have hψ_norm : ∀ n, ‖ψ n‖ ≤ C :=
      fun n => (norm_lpPairing_le (Fn n)).trans (hFn_norm n)
    let Y : ℕ → WeakDual ℝ (Lp ℝ 1 μ) := fun n => StrongDual.toWeakDual (ψ n)
    have hY_mem : ∀ n, Y n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C := by
      intro n
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      exact hψ_norm n
    have hSeqCompact :=
      WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 1 μ) (0 : StrongDual ℝ (Lp ℝ 1 μ)) C
    obtain ⟨Y₀, hY₀_ball, φ, hφ, hY₀⟩ := hSeqCompact hY_mem
    have hY₀_norm : ‖WeakDual.toStrongDual Y₀‖ ≤ C := by
      simpa [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hY₀_ball
    obtain ⟨g_lp, hg_norm, hg_repr, -⟩ :=
      exists_representer_of_sigmaFinite (p := 1) (q := ∞) ENNReal.one_ne_top
        (WeakDual.toStrongDual Y₀)
    have hg_norm_le : ‖g_lp‖ ≤ C := hg_norm.trans_le hY₀_norm
    refine ⟨φ, g_lp, hφ, Lp.aestronglyMeasurable g_lp, ?_, ?_⟩
    · have hae := ae_le_eLpNormEssSup (f := (g_lp : α → ℝ)) (μ := μ)
      filter_upwards [hae] with x hx
      rw [← ENNReal.ofReal_le_ofReal_iff hC_nonneg, ← Real.enorm_eq_ofReal_abs]
      refine hx.trans ?_
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g_lp), ← Lp.enorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hg_norm_le
    · intro h hh
      have hh_mem : MemLp h 1 μ := memLp_one_iff_integrable.mpr hh
      let uh : Lp ℝ 1 μ := hh_mem.toLp h
      have heval : Tendsto (fun k => Y (φ k) uh) atTop (𝓝 (Y₀ uh)) :=
        ((WeakDual.eval_continuous uh).tendsto Y₀).comp hY₀
      have h_lhs : ∀ k, Y (φ k) uh = ∫ x, f (φ k) x * h x ∂μ := by
        intro k
        change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (Fn (φ k)) uh =
          ∫ x, f (φ k) x * h x ∂μ
        rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [(hf_mem (φ k)).coeFn_toLp, hh_mem.coeFn_toLp] with x hfx hhx
        change Fn (φ k) x * uh x = f (φ k) x * h x
        rw [hfx, hhx]
      have h_rhs : Y₀ uh = ∫ x, g_lp x * h x ∂μ := by
        change (WeakDual.toStrongDual Y₀) uh = ∫ x, g_lp x * h x ∂μ
        rw [hg_repr uh]
        refine integral_congr_ae ?_
        filter_upwards [hh_mem.coeFn_toLp] with x hhx
        rw [hhx]
      simpa only [h_lhs, h_rhs] using heval
  · have hae_false : ∀ᵐ x ∂μ, False := by
      filter_upwards [hC 0] with x hx
      linarith [abs_nonneg (f 0 x)]
    refine ⟨id, 0, strictMono_id, aestronglyMeasurable_zero, ?_, ?_⟩
    · filter_upwards [hae_false] with _ hx
      exact hx.elim
    · intro h _
      have h_zero_k : ∀ k, (∫ x, f k x * h x ∂μ) = 0 := by
        intro k
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae_false] with _ hx
        exact hx.elim
      simp [h_zero_k]

end AnalysisBase.Lp
