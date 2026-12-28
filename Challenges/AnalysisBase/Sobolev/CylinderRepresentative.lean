/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Spatial bounds for time integrals of cylinder functions

For `a, b ∈ [0, T]`, the spatial function `x ↦ ∫ s in a..b, g (s, x)` is bounded in
`L^p(𝕋ᵈ)` by `|b - a| ^ (1 - 1/p)` times the cylinder `L^p` norm of `g`, with `1/∞ = 0`.
At `p = 1` the exponent is zero, so a separate `L¹` bound by the integral of `‖g‖` over the
time interval is stated. These are local Hölder–Tonelli adaptations of the fibrewise
arguments of Brezis, Theorem 8.2 and Remark 5, p. 204, and Lemmas 8.1–8.2, pp. 204–205.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev.CylinderRepresentative

/-- Spatial `L^p` norm bound for the time integral of a cylinder `L^p` function over `[a, b]`
inside `[0, T]`. -/
theorem eLpNorm_intervalSlice_le {d : ℕ} {T a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : MemLp g p (cylinderMeasure d T)) :
    eLpNorm (fun x => ∫ s in a..b, g (s, x)) p (torusMeasure d) ≤
      ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹) * eLpNorm g p (cylinderMeasure d T) := by
  sorry

/-- The time integral over `[a, b] ⊆ [0, T]` of a cylinder `L^p` function belongs to spatial
`L^p(𝕋^d)`. -/
theorem memLp_intervalSlice {d : ℕ} {T a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : MemLp g p (cylinderMeasure d T)) :
    MemLp (fun x => ∫ s in a..b, g (s, x)) p (torusMeasure d) := by
  sorry

/-- Spatial `L¹` increment bound for the time integral of an integrable cylinder function. -/
theorem eLpNorm_one_intervalSlice_le {d : ℕ} {T a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : Integrable g (cylinderMeasure d T)) :
    eLpNorm (fun x => ∫ s in a..b, g (s, x)) 1 (torusMeasure d) ≤
      ENNReal.ofReal |∫ s in a..b, ∫ x, ‖g (s, x)‖ ∂torusMeasure d| := by
  sorry

end AnalysisBase.Sobolev.CylinderRepresentative
