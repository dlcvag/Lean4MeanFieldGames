/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.MaximalMonotoneLinear

/-!
# Uniqueness and contraction bound for the Hille–Yosida evolution problem

This module formalizes Step 1 (uniqueness and the `L^2` contraction bound) of Theorem 7.4
(Hille–Yosida) in H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (Universitext, Springer, 2011), Chapter 7, Section 7.2, printed pp. 185–186:

* `AnalysisBase.Monotone.hilleYosida_norm_le`: any solution `u` of `du/dt + A u = 0` on `[0, ∞)`
  for a monotone linear operator `A` satisfies `‖u t‖ ≤ ‖u 0‖` for all `t ≥ 0`.
* `AnalysisBase.Monotone.hilleYosida_unique`: any two solutions of `du/dt + A u = 0` on `[0, ∞)`
  with the same initial value at `0` coincide on `[0, ∞)`.
-/

open Filter Set Topology
open scoped RealInnerProductSpace

namespace AnalysisBase.Monotone

/-- **Brezis, Theorem 7.4, Step 1 (contraction bound, pp. 185–186):**
for any monotone linear operator `A : H →ₗ.[ℝ] H` on a real inner product space `H`, every
solution `u : ℝ → H` of `du/dt + A u = 0` on `[0, ∞)` has nonincreasing norm, hence
`‖u t‖ ≤ ‖u 0‖` for all `t ≥ 0`. -/
theorem hilleYosida_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ.[ℝ] H} (hA : IsMonotoneLinear A)
    {u : ℝ → H} (hu_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t ∈ A.domain)
    (hu_deriv : ∀ ⦃t : ℝ⦄ (ht : 0 ≤ t),
      HasDerivWithinAt u (-(A ⟨u t, hu_dom ht⟩)) (Set.Ici 0) t) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ‖u t‖ ≤ ‖u 0‖ := by
  let φ : ℝ → ℝ := fun t => ‖u t‖ ^ 2
  have hφ_eq : ∀ t : ℝ, φ t = ⟪u t, u t⟫ := fun t => (real_inner_self_eq_norm_sq (u t)).symm
  have hφ_deriv : ∀ t (ht : t ∈ Set.Ici (0 : ℝ)),
      HasDerivWithinAt φ (2 * ⟪-(A ⟨u t, hu_dom ht⟩), u t⟫) (Set.Ici 0) t := by
    intro t ht
    have hinner : HasDerivWithinAt (fun s => ⟪u s, u s⟫)
        (⟪u t, -(A ⟨u t, hu_dom ht⟩)⟫ + ⟪-(A ⟨u t, hu_dom ht⟩), u t⟫) (Set.Ici 0) t :=
      (hu_deriv ht).inner ℝ (hu_deriv ht)
    have hfun : φ = fun s => ⟪u s, u s⟫ := funext hφ_eq
    rw [hfun]
    convert hinner using 1
    rw [real_inner_comm (u t)]
    ring
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hφ_deriv t ht).continuousWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      have hd := (hφ_deriv t ht0).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      have hd := (hφ_deriv t ht0).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
      rw [hd.deriv, inner_neg_left]
      have hmono : 0 ≤ ⟪A ⟨u t, hu_dom ht0⟩, u t⟫ := hA ⟨u t, hu_dom ht0⟩
      linarith
  intro t ht
  have hsq : ‖u t‖ ^ 2 ≤ ‖u 0‖ ^ 2 := hφ_anti Set.self_mem_Ici ht ht
  nlinarith [norm_nonneg (u t), norm_nonneg (u 0)]

/-- **Brezis, Theorem 7.4, Step 1 (uniqueness, pp. 185–186):**
for any monotone linear operator `A : H →ₗ.[ℝ] H`, any two solutions `u, v : ℝ → H` of
`du/dt + A u = 0` on `[0, ∞)` with `u 0 = v 0` coincide on `[0, ∞)`. -/
theorem hilleYosida_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ.[ℝ] H} (hA : IsMonotoneLinear A)
    {u v : ℝ → H}
    (hu_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t ∈ A.domain)
    (hu_deriv : ∀ ⦃t : ℝ⦄ (ht : 0 ≤ t),
      HasDerivWithinAt u (-(A ⟨u t, hu_dom ht⟩)) (Set.Ici 0) t)
    (hv_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → v t ∈ A.domain)
    (hv_deriv : ∀ ⦃t : ℝ⦄ (ht : 0 ≤ t),
      HasDerivWithinAt v (-(A ⟨v t, hv_dom ht⟩)) (Set.Ici 0) t)
    (h0 : u 0 = v 0) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → u t = v t := by
  let w : ℝ → H := fun t => u t - v t
  have hw_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → w t ∈ A.domain := fun t ht =>
    A.domain.sub_mem (hu_dom ht) (hv_dom ht)
  have hw_deriv : ∀ ⦃t : ℝ⦄ (ht : 0 ≤ t),
      HasDerivWithinAt w (-(A ⟨w t, hw_dom ht⟩)) (Set.Ici 0) t := by
    intro t ht
    have hsub := (hu_deriv ht).sub (hv_deriv ht)
    have hlin : A ⟨w t, hw_dom ht⟩ = A ⟨u t, hu_dom ht⟩ - A ⟨v t, hv_dom ht⟩ := by
      have heq : (⟨w t, hw_dom ht⟩ : A.domain) = ⟨u t, hu_dom ht⟩ - ⟨v t, hv_dom ht⟩ := rfl
      rw [heq]
      exact A.toFun.map_sub _ _
    rw [hlin]
    convert hsub using 1
    abel
  intro t ht
  have hle := hilleYosida_norm_le hA hw_dom hw_deriv ht
  have hw0 : w 0 = 0 := sub_eq_zero.mpr h0
  rw [hw0, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end AnalysisBase.Monotone
