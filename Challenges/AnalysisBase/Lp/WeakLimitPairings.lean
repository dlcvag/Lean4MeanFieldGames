/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: pairings of weakly convergent sequences in `Lᵖ`
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AnalysisBase.Lp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

/-- Scalar weak convergence in `Lᵖ` gives convergence of the pairing against `f ∈ Lᵠ`. -/
theorem tendsto_pairing_of_weak {g : ℕ → Lp ℝ p μ} {v : Lp ℝ p μ}
    (hweak : ∀ ℓ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    {f : Ω → ℝ} (hf : MemLp f q μ) :
    Tendsto (fun n => ∫ z, g n z * f z ∂μ) atTop (𝓝 (∫ z, v z * f z ∂μ)) := by
  sorry

/-- Vector-valued version of `tendsto_pairing_of_weak`, with the Euclidean inner product. -/
theorem tendsto_inner_pairing_of_weak {d : ℕ} {g : ℕ → Lp (EuclideanSpace ℝ (Fin d)) p μ}
    {v : Lp (EuclideanSpace ℝ (Fin d)) p μ}
    (hweak : ∀ ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p μ),
      Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f q μ) :
    Tendsto (fun n => ∫ z, inner ℝ (g n z) (f z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (v z) (f z) ∂μ)) := by
  sorry

/-- The `Lʳ` norm of `f ∈ L^{ofReal r}` is controlled by the integral of the `r`th power. -/
theorem norm_le_of_integral_le {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    (f : Lp E (ENNReal.ofReal r) μ) {B : ℝ} (hB : (∫ z, ‖f z‖ ^ r ∂μ) ≤ B) :
    ‖f‖ ≤ B ^ (1 / r) := by
  sorry

end AnalysisBase.Lp
