/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Green's formulas and weak Poisson formulation on a box

Independent target statements for the four public results in `AnalysisBase.Domains.BoxGreen`.
The signatures use only Mathlib definitions.
-/

open MeasureTheory Set Filter Finset

namespace AnalysisBase.Domains

/-- **Green's Laplacian flux identity on a box** (Evans, §C.2, Theorem 3(i), printed p. 712):
for `u` of class `C²` near the closed box `Icc a b`, the integral of `Δu` over the box equals
the outward flux of the gradient through its faces. -/
theorem box_green_laplacian_flux {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x) :
    (∫ x in Icc a b,
        ∑ i : Fin (n + 1),
          fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1)) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1)) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1)) := by
  sorry

/-- **Green's first identity on a box** (Evans, §C.2, Theorem 3(ii), printed p. 712):
for `u` of class `C¹` and `v` of class `C²` near the closed box `Icc a b`,
`∫ Dv · Du = -∫ u Δv` plus the face integrals of `u ∂v/∂ν`. -/
theorem box_green_first_identity {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x) :
    (∫ x in Icc a b,
        ∑ i : Fin (n + 1),
          fderiv ℝ v x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) =
      -(∫ x in Icc a b,
          u x * ∑ i : Fin (n + 1),
            fderiv ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x (Pi.single i 1)) +
        ∑ i : Fin (n + 1),
          ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              u (i.insertNth (b i) x) *
                fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1)) -
            ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              u (i.insertNth (a i) x) *
                fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1)) := by
  sorry

/-- **Green's second identity on a box** (Evans, §C.2, Theorem 3(iii), printed p. 712):
for `u, v` of class `C²` near the closed box `Icc a b`, `∫ (u Δv - v Δu)` equals the face
integrals of `u ∂v/∂ν - v ∂u/∂ν`. -/
theorem box_green_second_identity {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x) :
    (∫ x in Icc a b,
        (u x * (∑ i : Fin (n + 1),
            fderiv ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x (Pi.single i 1)) -
          v x * (∑ i : Fin (n + 1),
            fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1)))) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (u (i.insertNth (b i) x) *
                fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1) -
              v (i.insertNth (b i) x) *
                fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1))) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (u (i.insertNth (a i) x) *
                fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1) -
              v (i.insertNth (a i) x) *
                fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1))) := by
  sorry

/-- **Weak formulation of Poisson's equation on a box** (Evans, §6.1.2, printed pp. 313–314):
if `u` is of class `C²` near the closed box `Icc a b` and `-Δu = f` on `Icc a b`, then
`∫ Du · Dφ = ∫ f φ` for every `C¹` function `φ` near `Icc a b` vanishing on the boundary
`frontier (Icc a b)`. -/
theorem box_poisson_weak_formulation {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u f φ : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hf : ∀ x ∈ Icc a b,
      -∑ i : Fin (n + 1),
        fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1) = f x)
    (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 φ x)
    (hφ_bdry : ∀ x ∈ frontier (Icc a b), φ x = 0) :
    (∫ x in Icc a b,
        ∑ i : Fin (n + 1),
          fderiv ℝ u x (Pi.single i 1) * fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x in Icc a b, f x * φ x := by
  sorry

end AnalysisBase.Domains
