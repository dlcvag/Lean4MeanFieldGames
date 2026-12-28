/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.RadialWellsInduction

/-!
# Large oscillation for radial Hamiltonians with several wells

Helper module for `EffectiveHamiltonianRadialWells`, proving Remark 4.36 (ii)
(`chapter-periodic.tex`, lines 2130–2152) directly from Theorem 4.35's formulas
(`radialWells_H_formula`
and `radialWells_k_formula`): when `φ (s (2 * m - 1)) - φ (s (2 * m)) ≤ V y₁ - V y₀`,
`k ≤ φ (s (2 * m - 1)) - V y₁ ≤ φ (s (2 * m)) - V y₀`, so
`H̄ₘ p = max (Φ̄₂ₘ p) (φ (s (2 * m)) - V y₀)`
and `H̄ₘ` is quasiconvex as the pointwise maximum of a quasiconvex effective Hamiltonian and a
constant.

No new `def` is introduced.
-/

set_option autoImplicit false

open Set Filter AnalysisBase.Domains

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Remark 4.36 (ii) (`chapter-periodic.tex`, lines 2130–2152)**: under large oscillation
`φ (s (2 * m - 1)) - φ (s (2 * m)) ≤ V y₁ - V y₀`, Theorem 4.35's formulas simplify to
`H̄ₘ p = max (Φ̄₂ₘ p) (φ (s (2 * m)) - V y₀)`, and `H̄ₘ` is quasiconvex on `ℝⁿ`. -/
lemma effectiveHamiltonian_eq_max_of_radialWells_large_oscillation_aux {n m : ℕ} {s : ℕ → ℝ}
    {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ} {V : E n → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : E n}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hosc : φ (s (2 * m - 1)) - φ (s (2 * m)) ≤ V y₁ - V y₀)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hΦV : IsPeriodicCoerciveHamiltonian (fun y q => φs (2 * m) ‖q‖ - V y)) :
    (∀ p, effectiveHamiltonian hHV p =
        max (effectiveHamiltonian hΦV p) (φ (s (2 * m)) - V y₀)) ∧
      QuasiconvexOn ℝ Set.univ (effectiveHamiltonian hHV) := by
  have hm1 : 1 ≤ m := hφ.one_le
  have h2m_1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  have h2m_2 : 2 * m - 2 = 2 * (m - 1) := by omega
  have hodd_cont : ContinuousOn (φs (2 * m - 1)) (Ici 0) := by
    rw [h2m_1]; exact hφs.continuousOn_odd (m - 1) (by omega)
  have hodd_lim : Tendsto (φs (2 * m - 1)) atTop atBot := by
    rw [h2m_1]; exact hφs.tendsto_odd (m - 1) (by omega)
  have heven_cont : ContinuousOn (φs (2 * m - 2)) (Ici 0) := by
    rw [h2m_2]; exact hφs.continuousOn_even (m - 1) (by omega)
  have hHm1V : IsPeriodicCoerciveHamiltonian
      (fun y q => max (φ ‖q‖) (φs (2 * m - 2) ‖q‖) - V y) :=
    isPeriodicCoerciveHamiltonian_of_radial (hφ.continuousOn.sup heven_cont)
      (tendsto_atTop_mono (fun r => le_max_left _ _) hφ.tendsto_atTop) hV hVp
  have hK_cont : Continuous (fun q : E n => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖)) :=
    (continuous_radial_of_continuousOn hφ.continuousOn).min
      (continuous_radial_of_continuousOn hodd_cont)
  have hK_lim : Tendsto (fun q : E n => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖))
      (cocompact (E n)) atBot :=
    tendsto_atBot_mono (fun q => min_le_right _ _) (tendsto_radial_atBot hodd_lim)
  have hodd_cont_r : Continuous (fun q : E n => φs (2 * m - 1) ‖q‖) :=
    continuous_radial_of_continuousOn hodd_cont
  have hodd_lim_r : Tendsto (fun q : E n => φs (2 * m - 1) ‖q‖) (cocompact (E n)) atBot :=
    tendsto_radial_atBot hodd_lim
  have heq : ∀ p, effectiveHamiltonian hHV p =
      max (effectiveHamiltonian hΦV p) (φ (s (2 * m)) - V y₀) := by
    intro p
    obtain ⟨k, hk, -⟩ := existsUnique_isCellConstant_of_antiCoercive hK_cont hK_lim hV hVp p
    obtain ⟨c, hc, -⟩ := existsUnique_isCellConstant_of_antiCoercive hodd_cont_r hodd_lim_r
      hV hVp p
    have h1 := radialWells_H_formula hφ hφs hV hVp hy₀ hy₁ hHV hΦV p hk
    have h2 := radialWells_k_formula hφ hφs hV hVp hy₀ hy₁ hHm1V p hk hc
    have hk_le : k ≤ φ (s (2 * m)) - V y₀ := by
      have hle1 : k ≤ φ (s (2 * m - 1)) - V y₁ := h2.le.trans (min_le_right _ _)
      linarith
    rw [h1]
    rcases le_total (effectiveHamiltonian hΦV p) (φ (s (2 * m)) - V y₀) with hle | hle
    · rw [max_eq_right hle, max_eq_right (max_le hk_le hle)]
    · rw [max_eq_left hle, max_eq_right (hk_le.trans hle), max_eq_left hle]
  refine ⟨heq, ?_⟩
  have hfun : effectiveHamiltonian hHV =
      fun p => max (effectiveHamiltonian hΦV p) (φ (s (2 * m)) - V y₀) := funext heq
  rw [hfun]
  exact quasiconvexOn_max_const_radial
    (hΦV.quasiconvexOn_effectiveHamiltonian fun y =>
      quasiconvexOn_sub_const_radial
        (quasiconvexOn_radial_of_monoOn (hφs.strictMonoOn_even m le_rfl).monotoneOn) (V y))
    (φ (s (2 * m)) - V y₀)

end PDEBase.HamiltonJacobi

end
