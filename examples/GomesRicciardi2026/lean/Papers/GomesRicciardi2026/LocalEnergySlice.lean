/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergySlicePair
import Papers.GomesRicciardi2026.LocalEnergyCore

/-!
# Auxiliary facts on slices (packet P15, `lem81`)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`. No new definition.

* `eLpNorm_ofReal_eq`, `lintegral_enorm_rpow_eq`, `lintegral_enorm_rpow_eq_eLpNorm`: the `L^s` norm
  as the `s`-th root of the integral of the `s`-th power;
* `fderiv_slice_c1`: the derivative of a slice of a `C¹` function.

They are used by the proof of `slice_converge_simon` (`LocalEnergySimon*`), which follows the paper
(Simon's compactness theorem). The Sobolev-Poincare route that previously proved the slice
convergence without Simon's theorem was removed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

section Slice

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- `eLpNorm` for the exponent `ofReal r`, as the `r`-th root of the integral of the `r`-th
power. -/
theorem eLpNorm_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} {s : ℝ}
    (hs : 0 < s) (hgm : AEStronglyMeasurable g μ) :
    eLpNorm g (ENNReal.ofReal s) μ = (∫⁻ x, ‖g x‖ₑ ^ s ∂μ) ^ (1 / s) := by
  have h0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  rw [eLpNorm_eq_eLpNorm' h0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs.le,
    eLpNorm'_eq_lintegral_enorm]
  exact hgm

/-- The `lintegral` of `‖g‖ₑ^s` for an integrable `|g|^s`. -/
theorem lintegral_enorm_rpow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    {s : ℝ} (hs : 0 < s) (hg : Integrable (fun x => |g x| ^ s) μ) :
    ∫⁻ x, ‖g x‖ₑ ^ s ∂μ = ENNReal.ofReal (∫ x, |g x| ^ s ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le, ← Real.norm_eq_abs,
    ofReal_norm]

/-- `∫⁻ ‖g‖ₑ^s = (eLpNorm g (ofReal s))^s`. -/
theorem lintegral_enorm_rpow_eq_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {s : ℝ} (hs : 0 < s) (hgm : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖g x‖ₑ ^ s ∂μ = (eLpNorm g (ENNReal.ofReal s) μ) ^ s := by
  rw [eLpNorm_ofReal_eq hs hgm, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs.ne',
    ENNReal.rpow_one]

/-- The derivative of a slice of a `C¹` function. -/
theorem fderiv_slice_c1 {N : ℕ} {ζ : SpaceTime N → ℝ} (hζ : ContDiff ℝ 1 ζ) (t : ℝ)
    (x e : Point N) :
    fderiv ℝ (fun y : Point N => ζ (t, y)) x e = fderiv ℝ ζ (t, x) (0, e) := by
  have h : HasFDerivAt (fun y : Point N => ((t, y) : SpaceTime N))
      (ContinuousLinearMap.inr ℝ ℝ (Point N)) x := hasFDerivAt_prodMk_right t x
  have h2 := ((hζ.differentiable one_ne_zero (t, x)).hasFDerivAt).comp x h
  have h3 : fderiv ℝ (fun y : Point N => ζ (t, y)) x =
      (fderiv ℝ ζ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Point N)) := h2.fderiv
  rw [h3]
  simp

end Slice

end GomesRicciardiChallenge
end
