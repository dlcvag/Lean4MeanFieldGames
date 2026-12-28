/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Poincaré inequalities for `C¹` functions on an interval and a box

The six targets use only Mathlib definitions. Their signatures match the public theorems
in `AnalysisBase.Sobolev.BoxPoincare`.
-/

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

namespace AnalysisBase.Sobolev

/-- Poincaré inequality for a function that is `C¹` near a closed interval and vanishes
at its left endpoint. -/
theorem interval_c1_poincare {a b : ℝ} (hle : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (hua : u a = 0) :
    eLpNorm u p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm (deriv u) p (volume.restrict (Icc a b)) := by
  sorry

/-- Poincaré inequality for a function that is `C¹` near a closed box and vanishes
on its lower `i`-th coordinate face. -/
theorem box_c1_poincare_face {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1))
    (hu_face : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0) :
    eLpNorm u p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b i - a i) *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p (volume.restrict (Icc a b)) := by
  sorry

/-- Poincaré–Wirtinger inequality for a function that is `C¹` near a closed box,
with the explicit constant `2 ^ n * ∑ j, (b j - a j)`. -/
theorem box_c1_poincare_wirtinger {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    eLpNorm (fun x => u x - ⨍ y in Icc a b, u y) p (volume.restrict (Icc a b)) ≤
      (2 ^ n : ℝ≥0∞) * (∑ j : Fin n, ENNReal.ofReal (b j - a j)) *
        ∑ i : Fin n,
          eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p (volume.restrict (Icc a b)) := by
  sorry

/-- Poincaré inequality at the endpoint p = ∞ for a function that is `C¹` near a closed box
and vanishes on its lower `i`-th coordinate face. -/
theorem box_c1_poincare_face_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1))
    (hu_face : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0) :
    eLpNorm u ⊤ (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b i - a i) *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤ (volume.restrict (Icc a b)) := by
  sorry

/-- Poincaré inequality at the endpoint p = ∞ for a function that is `C¹` near a closed
interval and vanishes at its left endpoint. -/
theorem interval_c1_poincare_top {a b : ℝ} (hle : a ≤ b)
    {u : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (hua : u a = 0) :
    eLpNorm u ⊤ (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm (deriv u) ⊤ (volume.restrict (Icc a b)) := by
  sorry

/-- Poincaré–Wirtinger inequality at the endpoint p = ∞ for a function that is `C¹` near a
closed box, with the explicit constant `2 ^ n * ∑ j, (b j - a j)`. -/
theorem box_c1_poincare_wirtinger_top {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b)
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    eLpNorm (fun x => u x - ⨍ y in Icc a b, u y) ⊤ (volume.restrict (Icc a b)) ≤
      (2 ^ n : ℝ≥0∞) * (∑ j : Fin n, ENNReal.ofReal (b j - a j)) *
        ∑ i : Fin n,
          eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤ (volume.restrict (Icc a b)) := by
  sorry

end AnalysisBase.Sobolev
