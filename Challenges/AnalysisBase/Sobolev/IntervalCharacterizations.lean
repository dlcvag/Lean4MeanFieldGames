/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Characterizations of `W^{1,p}` on a Bounded Interval and on the Real Line

Independent challenge statements for `AnalysisBase.Sobolev.IntervalCharacterizations`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Convolution

namespace AnalysisBase.Sobolev

/-- **Proposition 8.3 (Brezis, p. 206)**: duality characterization of `W^{1,p}(a, b)` for
`1 < p ≤ ∞`. -/
theorem interval_sobolev_duality_characterization {a b : ℝ} (hab : a < b)
    {p q : ℝ≥0∞} (hp : 1 < p) [ENNReal.HolderConjugate p q] {u : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b))) :
    ((∃ g : ℝ → ℝ,
        MemLp g p (volume.restrict (Set.Ioo a b)) ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          |∫ x in a..b, u x * deriv φ x| ≤
            C * (eLpNorm φ q (volume.restrict (Set.Ioo a b))).toReal) ∧
    (∀ g : ℝ → ℝ,
      MemLp g p (volume.restrict (Set.Ioo a b)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        |∫ x in a..b, u x * deriv φ x| ≤
          (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal *
            (eLpNorm φ q (volume.restrict (Set.Ioo a b))).toReal) ∧
    (∀ C : ℝ, 0 ≤ C →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        |∫ x in a..b, u x * deriv φ x| ≤
          C * (eLpNorm φ q (volume.restrict (Set.Ioo a b))).toReal) →
      ∃ g : ℝ → ℝ,
        MemLp g p (volume.restrict (Set.Ioo a b)) ∧
        eLpNorm g p (volume.restrict (Set.Ioo a b)) ≤ ENNReal.ofReal C ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) := by
  sorry

/-- **Lemma 8.4 (Brezis, p. 211)**: convolution with an `L^1(ℝ)` kernel commutes with weak
differentiation on `W^{1,p}(ℝ)` for `1 ≤ p ≤ ∞`. -/
theorem line_convolution_weak_derivative {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ρ v g : ℝ → ℝ} (hρ : MemLp ρ 1 volume)
    (hv : MemLp v p volume) (hg : MemLp g p volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, v x * deriv φ x = -∫ x, g x * φ x) :
    (∀ᵐ x, ConvolutionExistsAt ρ v x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
    (∀ᵐ x, ConvolutionExistsAt ρ g x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
    MemLp (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) p volume ∧
    MemLp (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) p volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x * deriv φ x =
        -∫ x, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x * φ x := by
  sorry

/-- Translation characterization of `W^{1,p}(ℝ)` for `1 < p ≤ ∞`: Brezis, Proposition 8.5
(p. 208) for finite `p`, and a project formulation of Proposition 8.4 (pp. 207–208) at `∞`,
with sharp constants in both directions. -/
theorem line_sobolev_translation_characterization {p : ℝ≥0∞} (hp : 1 < p)
    {u : ℝ → ℝ} (hu : MemLp u p volume) :
    ((∃ g : ℝ → ℝ,
        MemLp g p volume ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, u x * deriv φ x = -∫ x, g x * φ x) ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ h : ℝ,
          eLpNorm (fun x => u (x + h) - u x) p volume ≤ ENNReal.ofReal (C * |h|)) ∧
    (∀ g : ℝ → ℝ,
      MemLp g p volume →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, u x * deriv φ x = -∫ x, g x * φ x) →
      ∀ h : ℝ,
        eLpNorm (fun x => u (x + h) - u x) p volume ≤
          ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|)) ∧
    (∀ C : ℝ, 0 ≤ C →
      (∀ h : ℝ,
        eLpNorm (fun x => u (x + h) - u x) p volume ≤ ENNReal.ofReal (C * |h|)) →
      ∃ g : ℝ → ℝ,
        MemLp g p volume ∧
        eLpNorm g p volume ≤ ENNReal.ofReal C ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, u x * deriv φ x = -∫ x, g x * φ x) := by
  sorry

end AnalysisBase.Sobolev
