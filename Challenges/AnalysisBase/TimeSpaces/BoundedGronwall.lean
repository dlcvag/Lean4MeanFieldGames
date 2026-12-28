/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: sharp Grönwall inequalities for bounded integrable functions
-/

open MeasureTheory Set

namespace AnalysisBase.TimeSpaces

/-- **Forward Grönwall inequality for bounded integrable functions.** If `φ` is integrable on
`(0, T]` and bounded above by `M` on `[0, T]`, and `φ t ≤ C₀ + K ∫_{(0,t]} φ` for all
`t ∈ [0, T]`, with `C₀, K ≥ 0`, then `φ t ≤ C₀ e^{K t}` for all `t ∈ [0, T]`. No continuity of
`φ` is assumed. -/
theorem gronwall_bounded_forward {T C₀ K M : ℝ} {φ : ℝ → ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hφ_int : IntegrableOn φ (Ioc 0 T)) (hφ_le_M : ∀ t ∈ Icc 0 T, φ t ≤ M)
    (hφ_rec : ∀ t ∈ Icc 0 T, φ t ≤ C₀ + K * ∫ s in Ioc 0 t, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ C₀ * Real.exp (K * t) := by
  sorry

/-- **Backward Grönwall inequality for bounded integrable functions.** If `φ` is integrable on
`(0, T]` and bounded above by `M` on `[0, T]`, and `φ t ≤ C₀ + K ∫_{(t,T]} φ` for all
`t ∈ [0, T]`, with `C₀, K ≥ 0`, then `φ t ≤ C₀ e^{K (T - t)}` for all `t ∈ [0, T]`. No
continuity of `φ` is assumed. -/
theorem gronwall_bounded_backward {T C₀ K M : ℝ} {φ : ℝ → ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hφ_int : IntegrableOn φ (Ioc 0 T)) (hφ_le_M : ∀ t ∈ Icc 0 T, φ t ≤ M)
    (hφ_rec : ∀ t ∈ Icc 0 T, φ t ≤ C₀ + K * ∫ s in Ioc t T, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ C₀ * Real.exp (K * (T - t)) := by
  sorry

end AnalysisBase.TimeSpaces
