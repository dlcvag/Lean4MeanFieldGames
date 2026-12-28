/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Cross estimates of Porretta type for viscous mean-field game systems

Independent target statements for the three public results in `MFG.Weak.CrossEstimates`,
following Gomes–Pimentel–Voskanyan (2016), Chapter 6, §§6.7–6.8:

* `MFG.Weak.porretta_cross_identity`: Lemma 6.15 (printed p. 68).
* `MFG.Weak.porretta_reorganized_cross_identity`: Lemma 6.20 (printed p. 70).
* `MFG.Weak.porretta_polynomial_cross_estimate`: Corollary 6.16 (printed p. 68).
-/

open MeasureTheory Set AnalysisBase.Domains
open scoped ContDiff BigOperators

namespace MFG.Weak

/-- **Porretta's auxiliary cross-identity** (Gomes–Pimentel–Voskanyan 2016, Lemma 6.15, p. 68). -/
theorem porretta_cross_identity
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m₀ u_T : EuclideanSpace ℝ (Fin d) → ℝ}
    {F φ ψ : ℝ → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_reg : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (m t))
    (hm₀ : ∀ x, m 0 x = m₀ x)
    (hu_T : ∀ x, u T x = u_T x)
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0)
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      ((∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => φ (u_T y))) x) -
        (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (fun y => φ (u_T y)) x) +
        F (m t x) * deriv φ (u t x) +
        (-deriv (deriv φ) (u t x) + deriv φ (u t x) / 2) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) *
        (ψ (m t x) - ψ (m₀ x))) =
    ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      ((∑ i : Fin d, partialDeriv i (fun y => ψ (m₀ y) * partialDeriv i (u t) y) x) +
        (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m₀ y))) x) -
        deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) -
        (ψ (m t x) - deriv ψ (m t x) * m t x) *
          (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x)) *
        (φ (u t x) - φ (u_T x)) := by
  sorry

/-- **Reorganized Porretta cross-identity** (Gomes–Pimentel–Voskanyan 2016, Lemma 6.20, p. 70). -/
theorem porretta_reorganized_cross_identity
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m₀ m_T u_T : EuclideanSpace ℝ (Fin d) → ℝ}
    {F φ ψ : ℝ → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_reg : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (m t))
    (hm₀ : ∀ x, m 0 x = m₀ x)
    (hm_T : ∀ x, m T x = m_T x)
    (hu_T : ∀ x, u T x = u_T x)
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0)
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      F (m t x) * deriv φ (u t x) * ψ (m t x)) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (deriv φ (u t x) / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) *
        (ψ (m t x) + ψ (m₀ x))) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) *
        φ (u t x)) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      m t x * deriv (deriv ψ) (m t x) *
        (∑ i : Fin d, partialDeriv i (m t) x * partialDeriv i (u t) x) * φ (u t x)) =
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      F (m t x) * deriv φ (u t x) * ψ (m₀ x)) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (deriv (deriv φ) (u t x) * (ψ (m t x) - ψ (m₀ x)) +
        (ψ (m t x) - deriv ψ (m t x) * m t x) * deriv φ (u t x)) *
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) +
    (∫ x in euclideanCell d, (ψ (m₀ x) - ψ (m_T x)) * φ (u_T x)) +
    ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m₀ y))) x) * φ (u t x) := by
  sorry

/-- **Polynomial Porretta cross-estimate**
(Gomes–Pimentel–Voskanyan 2016, Corollary 6.16, p. 68). -/
theorem porretta_polynomial_cross_estimate
    {d : ℕ} {T κ₀ M₁ M₂ : ℝ} (hT : 0 < T) (hκ₀ : 0 < κ₀)
    {F : ℝ → ℝ} (hF_mono : Monotone F) (hF_nonneg : ∀ z, 0 ≤ z → 0 ≤ F z) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → ∃ c_r > 0,
      ∀ (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (m₀ u_T : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ ∞ (Function.uncurry u) →
        ContDiff ℝ ∞ (Function.uncurry m) →
        (∀ t ∈ Icc 0 T, IsPeriodic (u t)) →
        (∀ t ∈ Icc 0 T, IsPeriodic (m t)) →
        (∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x) →
        (∀ x, m 0 x = m₀ x) →
        (∀ x, u T x = u_T x) →
        (∫ x in euclideanCell d, m₀ x) = 1 →
        (∀ x, κ₀ ≤ m₀ x) →
        ((∀ x, ‖m₀ x‖ ≤ M₁) ∧ (∀ i : Fin d, ∀ x, ‖partialDeriv i m₀ x‖ ≤ M₁)) →
        (∀ x, 1 ≤ u_T x) →
        ((∀ x, ‖u_T x‖ ≤ M₂) ∧ (∀ i : Fin d, ∀ x, ‖partialDeriv i u_T x‖ ≤ M₂) ∧
          (∀ i j : Fin d, ∀ x, ‖partialDeriv i (partialDeriv j u_T) x‖ ≤ M₂)) →
        (∀ t ∈ Icc 0 T, ∀ x,
          -deriv (fun s => u s x) t -
            (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
            (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x)) →
        (∀ t ∈ Icc 0 T, ∀ x,
          deriv (fun s => m s x) t -
            (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
            (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) →
        (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
          m t x * F (m t x) * (u t x) ^ (r - 1)) +
        (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
          (u t x) ^ (r - 1) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) *
            (m t x + m₀ x)) ≤
        C * (∫ t in Ioc 0 T, ∫ x in euclideanCell d, (u t x) ^ (r - 1)) + c_r := by
  sorry

end MFG.Weak
