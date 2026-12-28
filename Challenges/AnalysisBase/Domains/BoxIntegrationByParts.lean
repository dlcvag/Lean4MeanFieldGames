/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Gauss–Green theorem and integration by parts on a box

The three public targets of `AnalysisBase.Domains.BoxIntegrationByParts`.
-/

open MeasureTheory Set Filter Finset

namespace AnalysisBase.Domains

/-- **Gauss–Green theorem (divergence theorem) on a box** (Evans, §C.2, Theorem 1(ii),
printed p. 712): for a `C¹` vector field `F` near the closed box `Icc a b`, the integral of
`div F` over the box equals the sum over coordinates `i` of the integral of `F i` over the upper
face `x i = b i` minus its integral over the lower face `x i = a i`. -/
theorem box_gauss_green {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x) :
    (∫ x in Icc a b, ∑ i : Fin (n + 1), fderiv ℝ F x (Pi.single i 1) i) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) x) i) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) x) i) := by
  sorry

/-- **Integration by parts on a box** (Evans, §C.2, Theorem 2, printed p. 712):
for `C¹` functions `u, v` near the closed box `Icc a b`,
`∫ u ∂ᵢv = -∫ v ∂ᵢu + ∫_{xᵢ = bᵢ} u v - ∫_{xᵢ = aᵢ} u v`. -/
theorem box_integration_by_parts {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) (i : Fin (n + 1)) :
    (∫ x in Icc a b, u x * fderiv ℝ v x (Pi.single i 1)) =
      -(∫ x in Icc a b, v x * fderiv ℝ u x (Pi.single i 1)) +
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            u (i.insertNth (b i) x) * v (i.insertNth (b i) x)) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            u (i.insertNth (a i) x) * v (i.insertNth (a i) x)) := by
  sorry

/-- **Integration by parts on a box with zero boundary values** (corollary of Evans, §C.2,
Theorem 2, printed p. 712): if `u, v` are `C¹` near the closed box `Icc a b` and `u` vanishes on
the boundary `frontier (Icc a b)`, then `∫ u ∂ᵢv = -∫ v ∂ᵢu`. -/
theorem box_integration_by_parts_zero_boundary {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (hu_bdry : ∀ x ∈ frontier (Icc a b), u x = 0) (i : Fin (n + 1)) :
    (∫ x in Icc a b, u x * fderiv ℝ v x (Pi.single i 1)) =
      -(∫ x in Icc a b, v x * fderiv ℝ u x (Pi.single i 1)) := by
  sorry

end AnalysisBase.Domains
