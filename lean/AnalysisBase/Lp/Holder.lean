/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Hölder's inequality on a subset of `ℝᵈ`

## Main results

* `AnalysisBase.Lp.eLpNorm_smul_le_mul_eLpNorm_on`: the concrete form of Mathlib's
  `MeasureTheory.eLpNorm_smul_le_mul_eLpNorm`.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- Hölder's inequality on a subset of `ℝᵈ`, for a real function times a vector-valued one. The
hypothesis `1 ≤ r` isn't needed by the proof, and fixes the range of exponents this result is
for. -/
theorem eLpNorm_smul_le_mul_eLpNorm_on {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {p q r : ℝ≥0∞} (_hr : 1 ≤ r) (h : p⁻¹ + q⁻¹ = r⁻¹)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → E}
    (hφ : AEStronglyMeasurable φ (volume.restrict Ω))
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm (fun x => φ x • f x) r (volume.restrict Ω) ≤
      eLpNorm φ p (volume.restrict Ω) * eLpNorm f q (volume.restrict Ω) := by
  have : p.HolderTriple q r := ⟨h⟩
  exact MeasureTheory.eLpNorm_smul_le_mul_eLpNorm hφ hf

end AnalysisBase.Lp
