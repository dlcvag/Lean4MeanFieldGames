/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Monotone sequences bounded above by an integrable function

A sequence of integrable real functions that is a.e. monotone in `n` and a.e. bounded above by an
integrable `B`

* has an a.e. limit (`AnalysisBase.Lp.exists_ae_tendsto_of_monotone_bddAbove`), and
* if it converges a.e. to `F`, then `F` is integrable and the sequence converges to `F` in `L¹`
  (`AnalysisBase.Lp.integrable_and_tendsto_L1_of_monotone`).

The proofs are adapted from one of the project's paper packages. They combine the supremum of a
bounded monotone sequence with Mathlib's dominated convergence theorem.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace AnalysisBase.Lp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A monotone sequence of integrable functions, bounded above by an integrable function, that
converges almost everywhere to `F` converges to `F` in `L¹`, and `F` is integrable. -/
theorem integrable_and_tendsto_L1_of_monotone {f : ℕ → X → ℝ} {F B : X → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hB : Integrable B μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x) (hbd : ∀ n, ∀ᵐ x ∂μ, f n x ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Integrable F μ ∧ Tendsto (fun n => ∫ x, |f n x - F x| ∂μ) atTop (𝓝 0) := by
  have hbd' : ∀ᵐ x ∂μ, ∀ n, f n x ≤ B x := ae_all_iff.2 hbd
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hlim
  have hFB : ∀ᵐ x ∂μ, f 0 x ≤ F x ∧ F x ≤ B x := by
    filter_upwards [hmono, hbd', hlim] with x h1 h2 h3
    exact ⟨ge_of_tendsto' h3 fun n => h1 (Nat.zero_le n), le_of_tendsto' h3 h2⟩
  have hdomi : Integrable (fun x => |f 0 x| + |B x|) μ := (hf 0).abs.add hB.abs
  have hFi : Integrable F μ := by
    refine hdomi.mono' hFm ?_
    filter_upwards [hFB] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_nonneg (f 0 x), abs_nonneg (B x), neg_abs_le (f 0 x),
      le_abs_self (B x), neg_abs_le (B x), le_abs_self (f 0 x)]
  refine ⟨hFi, ?_⟩
  have := tendsto_integral_of_dominated_convergence (μ := μ) (fun x => |f 0 x| + |B x|)
    (F := fun n x => |f n x - F x|) (f := fun _ => 0)
    (fun n => ((hf n).sub hFi).abs.aestronglyMeasurable) hdomi (fun n => ?_) ?_
  · simpa using this
  · filter_upwards [hFB, hmono, hbd'] with x hx h1 h2
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have a1 := h1 (Nat.zero_le n)
    have a2 := h2 n
    constructor <;> linarith [abs_nonneg (f 0 x), abs_nonneg (B x), neg_abs_le (f 0 x),
      le_abs_self (B x), neg_abs_le (B x), le_abs_self (f 0 x)]
  · filter_upwards [hlim] with x hx
    have := ((hx.sub_const (F x)).abs)
    simpa using this

/-- An a.e. monotone sequence that is a.e. bounded above by a function has an a.e. limit. -/
theorem exists_ae_tendsto_of_monotone_bddAbove {f : ℕ → X → ℝ} {B : X → ℝ}
    (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x) (hbd : ∀ n, ∀ᵐ x ∂μ, f n x ≤ B x) :
    ∃ F : X → ℝ, ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  have hbd' : ∀ᵐ x ∂μ, ∀ n, f n x ≤ B x := ae_all_iff.2 hbd
  refine ⟨fun x => ⨆ n, f n x, ?_⟩
  filter_upwards [hmono, hbd'] with x h1 h2
  exact tendsto_atTop_ciSup h1 ⟨B x, by rintro _ ⟨n, rfl⟩; exact h2 n⟩

end AnalysisBase.Lp
