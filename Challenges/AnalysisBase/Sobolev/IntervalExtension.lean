/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Sobolev Extension, Cutoff Products, and Smooth Density on Bounded Intervals

Independent challenge statements for `AnalysisBase.Sobolev.IntervalExtension`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

/-- **Lemma 8.3 (Brezis, p. 210)** on a bounded interval `(a, b)`: multiplying `u ∈ W^{1,p}(a, b)`
(`1 ≤ p ≤ ∞`) by a `C¹` function `η : ℝ → ℝ` keeps `η u` in `W^{1,p}(a, b)` with weak derivative
`η' u + η u'`. -/
theorem interval_sobolev_cutoff_product {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g η : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hη : ContDiff ℝ 1 η) :
    MemLp (fun x => η x * u x) p (volume.restrict (Set.Ioo a b)) ∧
    MemLp (fun x => deriv η x * u x + η x * g x) p (volume.restrict (Set.Ioo a b)) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, (η x * u x) * deriv φ x =
        -∫ x in a..b, (deriv η x * u x + η x * g x) * φ x := by
  sorry

/-- **Theorem 8.6 (Brezis, p. 209)**, explicit reflection construction and linearity. -/
theorem interval_sobolev_extension_reflection {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Set.Ioo (2 * a - b) (2 * b - a))
    (hη_one : ∀ x ∈ Set.Icc a b, η x = 1) :
    (∀ {u g : ℝ → ℝ},
      MemLp u p (volume.restrict (Set.Ioo a b)) →
      MemLp g p (volume.restrict (Set.Ioo a b)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
      let U : ℝ → ℝ := fun x =>
        η x * if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)
      let G : ℝ → ℝ := fun x =>
        deriv η x * (if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)) +
        η x * (if x < a then -g (2 * a - x) else if x ≤ b then g x else -g (2 * b - x))
      MemLp U p volume ∧
      MemLp G p volume ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, U x * deriv φ x = -∫ x, G x * φ x) ∧
      (∀ x ∈ Set.Ioo a b, U x = u x ∧ G x = g x)) ∧
    (∀ (c₁ c₂ : ℝ) (u₁ u₂ g₁ g₂ : ℝ → ℝ) (x : ℝ),
      (η x * if x < a then (c₁ * u₁ (2 * a - x) + c₂ * u₂ (2 * a - x))
        else if x ≤ b then (c₁ * u₁ x + c₂ * u₂ x)
        else (c₁ * u₁ (2 * b - x) + c₂ * u₂ (2 * b - x))) =
        c₁ * (η x * if x < a then u₁ (2 * a - x) else if x ≤ b then u₁ x else u₁ (2 * b - x)) +
        c₂ * (η x * if x < a then u₂ (2 * a - x) else if x ≤ b then u₂ x else u₂ (2 * b - x)) ∧
      (deriv η x * (if x < a then (c₁ * u₁ (2 * a - x) + c₂ * u₂ (2 * a - x))
          else if x ≤ b then (c₁ * u₁ x + c₂ * u₂ x)
          else (c₁ * u₁ (2 * b - x) + c₂ * u₂ (2 * b - x))) +
        η x * (if x < a then -(c₁ * g₁ (2 * a - x) + c₂ * g₂ (2 * a - x))
          else if x ≤ b then (c₁ * g₁ x + c₂ * g₂ x)
          else -(c₁ * g₁ (2 * b - x) + c₂ * g₂ (2 * b - x)))) =
        c₁ * (deriv η x *
            (if x < a then u₁ (2 * a - x) else if x ≤ b then u₁ x else u₁ (2 * b - x)) +
          η x * (if x < a then -g₁ (2 * a - x) else if x ≤ b then g₁ x else -g₁ (2 * b - x))) +
        c₂ * (deriv η x *
            (if x < a then u₂ (2 * a - x) else if x ≤ b then u₂ x else u₂ (2 * b - x)) +
          η x * (if x < a then -g₂ (2 * a - x) else if x ≤ b then g₂ x else -g₂ (2 * b - x)))) := by
  sorry

/-- **Theorem 8.6 (Brezis, p. 209)** on a bounded interval `(a, b)`: extension to `W^{1,p}(ℝ)` with
norm constant depending only on the interval length `L = b - a`. -/
theorem interval_sobolev_extension {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b : ℝ}, b - a = L →
      ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {u g : ℝ → ℝ},
        MemLp u p (volume.restrict (Set.Ioo a b)) →
        MemLp g p (volume.restrict (Set.Ioo a b)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
        ∃ U G : ℝ → ℝ,
          MemLp U p volume ∧
          MemLp G p volume ∧
          (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
            ∫ x, U x * deriv φ x = -∫ x, G x * φ x) ∧
          (∀ x ∈ Set.Ioo a b, U x = u x ∧ G x = g x) ∧
          eLpNorm U p volume ≤
            ENNReal.ofReal C * eLpNorm u p (volume.restrict (Set.Ioo a b)) ∧
          eLpNorm U p volume + eLpNorm G p volume ≤
            ENNReal.ofReal C *
              (eLpNorm u p (volume.restrict (Set.Ioo a b)) +
                eLpNorm g p (volume.restrict (Set.Ioo a b))) := by
  sorry

/-- **Theorem 8.7 (Brezis, p. 211)**: for `1 ≤ p < ∞`, smooth compactly supported functions on `ℝ`
are dense in `W^{1,p}(a, b)`. -/
theorem interval_sobolev_density {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u g : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p (volume.restrict (Set.Ioo a b)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => deriv (φ n) x - g x) p (volume.restrict (Set.Ioo a b)))
        atTop (𝓝 0) := by
  sorry

end AnalysisBase.Sobolev
