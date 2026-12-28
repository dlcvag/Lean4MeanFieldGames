/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: monotone sequences bounded above by an integrable function
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.Lp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A monotone sequence of integrable functions, bounded above by an integrable function, that
converges almost everywhere to `F` converges to `F` in `L¹`, and `F` is integrable. -/
theorem integrable_and_tendsto_L1_of_monotone {f : ℕ → X → ℝ} {F B : X → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hB : Integrable B μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x) (hbd : ∀ n, ∀ᵐ x ∂μ, f n x ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Integrable F μ ∧ Tendsto (fun n => ∫ x, |f n x - F x| ∂μ) atTop (𝓝 0) := by
  sorry

/-- An a.e. monotone sequence that is a.e. bounded above by a function has an a.e. limit. -/
theorem exists_ae_tendsto_of_monotone_bddAbove {f : ℕ → X → ℝ} {B : X → ℝ}
    (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x) (hbd : ∀ n, ∀ᵐ x ∂μ, f n x ≤ B x) :
    ∃ F : X → ℝ, ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  sorry

end AnalysisBase.Lp
