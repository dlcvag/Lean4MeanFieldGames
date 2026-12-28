/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Lyapunov's interpolation inequality
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Lyapunov's inequality**, for nonzero exponents including `∞`. With
`1 / p_θ = (1 - θ) / p₀ + θ / p₁`, the `L^{p_θ}` norm is at most
`‖f‖_{p₀} ^ (1 - θ) * ‖f‖_{p₁} ^ θ`. -/
theorem eLpNorm_lyapunov {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] {p₀ p₁ p_θ : ℝ≥0∞} {f : α → F}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hp_rel : p_θ⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p_θ μ ≤ eLpNorm f p₀ μ ^ (1 - θ) * eLpNorm f p₁ μ ^ θ := by
  sorry

end AnalysisBase.Lp
