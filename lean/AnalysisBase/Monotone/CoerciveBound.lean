/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# A priori bound for solutions of a coercive variational inequality

For a coercive operator `A` on a convex set `K`, the weak variational inequality
`∀ v ∈ K, 0 ≤ ⟨A v, v - u⟩` confines its solutions `u ∈ K` to a ball. The proof is the midpoint
argument: test the inequality at `m = (u + v₀) / 2`.

* `AnalysisBase.Monotone.eventually_cobounded_inf_principal_iff`: eventual properties along the
  coercivity filter are exactly those holding on `K` outside some ball.
* `AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_single_midpoint`: the bound needs
  the inequality only at the midpoint.
* `AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_vi`: the bound for every solution
  of the weak variational inequality on a convex `K`.

Source: `StationaryMFG/Monotone/CoerciveBound.lean` (Diogo Gomes, Apache 2.0), repaired onto
`IsCoerciveOperator`; the library already had the single-midpoint bound as a private lemma of
`AnalysisBase.Monotone.VariationalInequality`, which this file makes public.
-/

open Filter Set
open scoped Topology

namespace AnalysisBase.Monotone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Eventual statements along the coercivity filter `cobounded ⊓ 𝓟 D` are exactly statements that
hold for every `v ∈ D` once `‖v‖` exceeds some threshold. -/
theorem eventually_cobounded_inf_principal_iff (D : Set X) (P : X → Prop) :
    (∀ᶠ v in Bornology.cobounded X ⊓ 𝓟 D, P v) ↔ ∃ R : ℝ, ∀ v ∈ D, R ≤ ‖v‖ → P v := by
  rw [eventually_inf_principal, Filter.hasBasis_cobounded_norm.eventually_iff]
  constructor
  · rintro ⟨R, -, hR⟩
    exact ⟨R, fun v hv hnorm => hR hnorm hv⟩
  · rintro ⟨R, hR⟩
    exact ⟨R, trivial, fun v hnorm hv => hR v hv hnorm⟩

/-- **A priori bound at a single midpoint.** If `A` is coercive on `K`, there is a radius `R`
such that every `u` whose midpoint with the base point lies in `K` and satisfies
`0 ≤ ⟨A m, m - u⟩` has norm at most `R`. -/
theorem IsCoerciveOperator.exists_radius_for_single_midpoint {K : Set X} {A : X → StrongDual ℝ X}
    (h : IsCoerciveOperator K A) :
    ∃ v₀ ∈ K, ∃ R : ℝ, ∀ u : X,
      ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀ ∈ K) →
      (0 ≤ A ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀)
            (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - u)) →
      ‖u‖ ≤ R := by
  obtain ⟨v₀, hv₀K, hv₀⟩ := h
  refine ⟨v₀, hv₀K, ?_⟩
  have hev : ∀ᶠ v in Bornology.cobounded X ⊓ 𝓟 K,
      ‖A v₀‖ + 1 ≤ (A v - A v₀) (v - v₀) / ‖v‖ :=
    hv₀.eventually_ge_atTop (‖A v₀‖ + 1)
  obtain ⟨R₀, hR₀⟩ := (eventually_cobounded_inf_principal_iff K _).1 hev
  set M : ℝ := max (max R₀ (‖A v₀‖ * ‖v₀‖)) 0
  refine ⟨2 * M + ‖v₀‖, ?_⟩
  intro u hm_K hVIm
  set m : X := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀
  have hid : m - u = -(m - v₀) := by
    change ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - u =
      -(((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - v₀)
    module
  have hid_u : u = (2 : ℝ) • m - v₀ := by
    change u = (2 : ℝ) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - v₀
    module
  have hAm_le : A m (m - v₀) ≤ 0 := by
    have hAm_eq : A m (m - u) = -A m (m - v₀) := by rw [hid, map_neg]
    linarith
  have hpair : (A m - A v₀) (m - v₀) ≤ ‖A v₀‖ * ‖m - v₀‖ := by
    have hsplit : (A m - A v₀) (m - v₀) = A m (m - v₀) - A v₀ (m - v₀) := by simp
    have hop : |A v₀ (m - v₀)| ≤ ‖A v₀‖ * ‖m - v₀‖ := by
      simpa [Real.norm_eq_abs] using (A v₀).le_opNorm (m - v₀)
    linarith [(abs_le.mp hop).1]
  have hM_R₀ : R₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_prod : ‖A v₀‖ * ‖v₀‖ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_norm_le_M : ‖m‖ ≤ M := by
    by_cases hcase : R₀ ≤ ‖m‖
    · have hquot := hR₀ m hm_K hcase
      have hmnn : 0 ≤ ‖m‖ := norm_nonneg _
      have hlhs : (‖A v₀‖ + 1) * ‖m‖ ≤ (A m - A v₀) (m - v₀) := by
        rcases lt_or_ge 0 ‖m‖ with hpos | hzero
        · rwa [le_div_iff₀ hpos] at hquot
        · have hmz : ‖m‖ = 0 := le_antisymm hzero hmnn
          rw [hmz, div_zero] at hquot
          linarith [norm_nonneg (A v₀)]
      have hrhs : (A m - A v₀) (m - v₀) ≤ ‖A v₀‖ * (‖m‖ + ‖v₀‖) :=
        hpair.trans (mul_le_mul_of_nonneg_left (norm_sub_le m v₀) (norm_nonneg (A v₀)))
      have habs' : ‖m‖ ≤ ‖A v₀‖ * ‖v₀‖ := by linarith
      exact le_trans habs' hM_prod
    · exact le_trans (lt_of_not_ge hcase).le hM_R₀
  have hu_norm : ‖u‖ ≤ 2 * ‖m‖ + ‖v₀‖ := by
    rw [hid_u]
    calc ‖(2 : ℝ) • m - v₀‖
        ≤ ‖(2 : ℝ) • m‖ + ‖v₀‖ := norm_sub_le _ _
      _ = 2 * ‖m‖ + ‖v₀‖ := by rw [norm_smul]; simp
  linarith

/-- **A priori bound for the weak variational inequality.** If `K` is convex and `A` is coercive
on `K`, every solution `u ∈ K` of `∀ v ∈ K, 0 ≤ ⟨A v, v - u⟩` lies in a fixed ball. -/
theorem IsCoerciveOperator.exists_radius_for_vi {K : Set X} (hK : Convex ℝ K)
    {A : X → StrongDual ℝ X} (h : IsCoerciveOperator K A) :
    ∃ R : ℝ, ∀ u ∈ K, (∀ v ∈ K, 0 ≤ A v (v - u)) → ‖u‖ ≤ R := by
  obtain ⟨v₀, hv₀K, R, hR⟩ := h.exists_radius_for_single_midpoint
  refine ⟨R, fun u huK hVI => hR u ?_ (hVI _ ?_)⟩ <;>
    exact hK huK hv₀K (by norm_num) (by norm_num) (by norm_num)

end AnalysisBase.Monotone
