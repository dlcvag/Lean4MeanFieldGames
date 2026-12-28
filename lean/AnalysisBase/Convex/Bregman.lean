/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Bregman

/-!
# Bregman divergence

For a potential `Φ : X → ℝ` on a real normed space with derivative `DΦ : X → StrongDual ℝ X`
(given as data, so that no statement depends on the junk value of `fderiv`), the Bregman
divergence is `D_Φ(a, b) = Φ a - Φ b - DΦ b (a - b)`.

* `AnalysisBase.Convex.bregman`: the definition, in `AnalysisBase.Spec.Convex.Bregman`.
* `AnalysisBase.Convex.bregman_self`: `D_Φ(a, a) = 0`.
* `AnalysisBase.Convex.bregman_three_point`: the three-point identity
  `D_Φ(a, c) - D_Φ(a, b) - D_Φ(b, c) = (DΦ b - DΦ c)(a - b)`.
* `AnalysisBase.Convex.bregman_nonneg`: `0 ≤ D_Φ(a, b)` for a convex differentiable `Φ`.
* `AnalysisBase.Convex.bregman_eq_zero_iff`: `D_Φ(a, b) = 0 ↔ a = b` if `Φ` is strictly convex.

The proofs are adapted from a paper package. Nonnegativity is the tangent-line inequality for the
convex function `t ↦ Φ (b + t (a - b))` at `t = 0`.
-/

noncomputable section

namespace AnalysisBase.Convex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Bregman divergence of a point with itself is zero. -/
theorem bregman_self (Φ : X → ℝ) (DΦ : X → StrongDual ℝ X) (a : X) : bregman Φ DΦ a a = 0 := by
  simp [bregman]

/-- The three-point identity. -/
theorem bregman_three_point (Φ : X → ℝ) (DΦ : X → StrongDual ℝ X) (a b c : X) :
    bregman Φ DΦ a c - bregman Φ DΦ a b - bregman Φ DΦ b c = (DΦ b - DΦ c) (a - b) := by
  simp only [bregman, sub_apply, map_sub]
  ring

/-- The Bregman divergence of a convex function with derivative `DΦ` is nonnegative. -/
theorem bregman_nonneg {Φ : X → ℝ} {DΦ : X → StrongDual ℝ X} (hconv : ConvexOn ℝ Set.univ Φ)
    (hd : ∀ x, HasFDerivAt Φ (DΦ x) x) (a b : X) : 0 ≤ bregman Φ DΦ a b := by
  have hc : ConvexOn ℝ Set.univ (Φ ∘ AffineMap.lineMap b a) :=
    hconv.comp_affineMap (AffineMap.lineMap b a)
  have hder : HasDerivAt (Φ ∘ AffineMap.lineMap b a) (DΦ b (a - b)) (0 : ℝ) := by
    have h1 : HasFDerivAt Φ (DΦ b) (AffineMap.lineMap b a (0 : ℝ)) := by
      rw [AffineMap.lineMap_apply_zero]
      exact hd b
    exact h1.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have h := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hder
  have h2 : slope (Φ ∘ AffineMap.lineMap b a) (0 : ℝ) 1 = Φ a - Φ b := by
    simp [slope]
  rw [h2] at h
  unfold bregman
  linarith

/-- The Bregman divergence of a strictly convex function with derivative `DΦ` vanishes only on the
diagonal. -/
theorem bregman_eq_zero_iff {Φ : X → ℝ} {DΦ : X → StrongDual ℝ X}
    (hconv : StrictConvexOn ℝ Set.univ Φ) (hd : ∀ x, HasFDerivAt Φ (DΦ x) x) (a b : X) :
    bregman Φ DΦ a b = 0 ↔ a = b := by
  constructor
  · intro h0
    by_contra hne
    have hmid := hconv.2 (Set.mem_univ a) (Set.mem_univ b) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hnn := bregman_nonneg hconv.convexOn hd ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) b
    have e : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b - b = (1 / 2 : ℝ) • (a - b) := by
      rw [smul_sub]
      module
    simp only [bregman, e, map_smul, smul_eq_mul] at hnn h0 hmid
    linarith
  · rintro rfl
    exact bregman_self Φ DΦ a

end AnalysisBase.Convex
