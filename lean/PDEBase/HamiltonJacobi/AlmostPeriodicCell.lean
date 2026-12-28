/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted
import PDEBase.HamiltonJacobi.CellProblem

/-!
# The almost periodic cell problem, `δ`-approximate correctors, and `H̄`

This file formalizes Theorem 5.7 (`thm: AP H bar`, statement lines 238–245, proof lines 248–275)
and Definition 5.8 (lines 277–296) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-almostperiodic.tex`).

As noted in `docs/proposals/TRAN-ALMOST-PERIODIC-CELL.md`, uniqueness here uses Remark 1.21 item 3
(`staticViscosity_comparison_of_lipschitz_left`), with the Lipschitz bound on a bounded continuous
subsolution `H(y, p + Dv) ≤ c` supplied by coercivity (`exists_lipschitz_of_subsolution`), filling
in the comparison step left implicit in lines 272 and 557 of the book.

## Main declarations

* `PDEBase.HamiltonJacobi.IsAlmostPeriodicApproxCorrector`,
  `PDEBase.HamiltonJacobi.IsAlmostPeriodicCellConstant` and
  `PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian` (definitions, in
  `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell`)
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.comparison_of_lt`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.le_of_subsolution_supersolution`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.exists_isAlmostPeriodicCellConstant`
* `PDEBase.HamiltonJacobi.isAlmostPeriodicCellConstant_unique`
* `IsAlmostPeriodicCoerciveHamiltonian.existsUnique_isAlmostPeriodicCellConstant`
* `isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian`
* `almostPeriodicEffectiveHamiltonian_eq_of_isAlmostPeriodicCellConstant`
* `IsAlmostPeriodicCoerciveHamiltonian.exists_almostPeriodicApproxCorrector`
* `tendsto_div_norm_of_isBounded`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Comparison for the almost periodic cell problem -/

/-- **Lipschitz bound for subsolutions** (coercivity step used in Theorem 5.7 and Theorem 5.13):
a continuous viscosity subsolution of `H(y, p + Dv) ≤ c` in `ℝⁿ` is globally Lipschitz. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    (hsub : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v) :
    ∃ L : ℝ≥0, LipschitzWith L v := by
  obtain ⟨R, hR⟩ := hH.coercive (c + 1)
  refine ⟨(R + ‖p‖).toNNReal, AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le
    hv fun y q hq => ?_⟩
  have h1 : H y (p + q) - c ≤ 0 := hsub.le_zero trivial hq
  have h2 : ‖p + q‖ < R := by
    by_contra hnot
    have := hR y (p + q) (not_lt.mp hnot)
    linarith
  have h3 : ‖q‖ ≤ ‖p + q‖ + ‖p‖ := by
    have := norm_sub_le (p + q) p
    simpa using this
  exact h3.trans ((by linarith : ‖p + q‖ + ‖p‖ ≤ R + ‖p‖).trans (Real.le_coe_toNNReal _))

/-- **Comparison for strict cell levels** (`chapter-almostperiodic.tex`, lines 264–272): if
`c₁ < c₂`, `v₁` is a bounded continuous subsolution of `H(y, p + Dv₁) ≤ c₁`, and `v₂` is a
bounded continuous supersolution of `H(y, p + Dv₂) ≥ c₂`, then `v₁ ≤ v₂`. Uses
`staticViscosity_comparison_of_lipschitz_left` with the Lipschitz bound on `v₁` from coercivity. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.comparison_of_lt {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₁_cont : Continuous v₁) (hv₁_bdd : Bornology.IsBounded (Set.range v₁))
    (hv₂_cont : Continuous v₂) (hv₂_bdd : Bornology.IsBounded (Set.range v₂))
    (h₁ : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c₁) v₁)
    (h₂ : IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c₂) v₂) :
    ∀ x, v₁ x ≤ v₂ x := by
  obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution p c₁ hv₁_cont h₁
  exact cellComparison_of_discountedComparison hH.uniformContinuousOn_ball p hc hv₁_bdd hv₂_bdd
    h₁ h₂ fun _ hG hsub hsup =>
      staticViscosity_comparison_of_lipschitz_left hG hv₁_bdd hL hv₂_bdd hv₂_cont hsub hsup

/-- **No bounded subsolution lies below a higher supersolution** (`chapter-almostperiodic.tex`,
lines 272–274): shifting `v₁` by any constant contradicts boundedness if `c₁ < c₂`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.le_of_subsolution_supersolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c₁ c₂ : ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₁_cont : Continuous v₁) (hv₁_bdd : Bornology.IsBounded (Set.range v₁))
    (hv₂_cont : Continuous v₂) (hv₂_bdd : Bornology.IsBounded (Set.range v₂))
    (h₁ : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c₁) v₁)
    (h₂ : IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c₂) v₂) :
    c₂ ≤ c₁ := by
  by_contra hcon
  push Not at hcon
  let C : ℝ := v₂ 0 - v₁ 0 + 1
  have hv₁C_bdd : Bornology.IsBounded (Set.range fun y => v₁ y + C) := by
    obtain ⟨B, hB⟩ := hv₁_bdd.subset_closedBall (0 : ℝ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨B + |C|, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := hB ⟨x, rfl⟩
    simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at this ⊢
    linarith [abs_add_le (v₁ x) C]
  have hcomp := hH.comparison_of_lt p hcon (v₁ := fun y => v₁ y + C) (v₂ := v₂)
    (hv₁_cont.add continuous_const) hv₁C_bdd hv₂_cont hv₂_bdd
    (subsolution_add_const (fun _ _ _ _ => rfl) C h₁) h₂ 0
  dsimp only [C] at hcomp
  linarith

/-! ### Theorem 5.7: existence and uniqueness of the cell constant -/

/-- **Existence half of Theorem 5.7** (Tran, `thm: AP H bar`, `chapter-almostperiodic.tex`,
statement lines 238–245, proof lines 249–258): for every `p`, there exists `c : ℝ` admitting a
`δ`-approximate corrector for every `δ > 0`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.exists_isAlmostPeriodicCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, IsAlmostPeriodicCellConstant H p c := by
  obtain ⟨C, K, hdisc⟩ := hH.exists_discounted_solution p
  let v : ℝ → Eu n → ℝ := fun lam =>
    if h : 0 < lam then (hdisc lam h).choose else 0
  have hv_spec : ∀ lam : ℝ, 0 < lam →
      Continuous (v lam) ∧ Bornology.IsBounded (Set.range (v lam)) ∧
      LipschitzWith K (v lam) ∧ (∀ y, |lam * v lam y| ≤ C) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) (v lam) := by
    intro lam hlam
    dsimp only [v]
    split_ifs
    exact (hdisc lam hlam).choose_spec
  have hv_fam : ∀ lam : ℝ, 0 < lam →
      Continuous (v lam) ∧ Bornology.IsBounded (Set.range (v lam)) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) (v lam) := by
    intro lam hlam
    obtain ⟨h1, h2, -, -, h5⟩ := hv_spec lam hlam
    exact ⟨h1, h2, h5⟩
  let lam : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hlam_pos : ∀ j, 0 < lam j := fun j => by dsimp only [lam]; positivity
  have hlam_tend : Tendsto lam atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let a : ℕ → ℝ := fun j => -(lam j * v (lam j) 0)
  have ha_mem : ∀ j, a j ∈ Metric.closedBall (0 : ℝ) |C| := fun j => by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_neg]
    exact ((hv_spec (lam j) (hlam_pos j)).2.2.2.1 0).trans (le_abs_self C)
  obtain ⟨c, -, φ, hφ, hc⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall ha_mem
  refine ⟨c, fun δ hδ => ?_⟩
  obtain ⟨lam₀, hlam₀, hosc⟩ := hH.discounted_osc_small p hv_fam (δ / 2) (half_pos hδ)
  have hlamφ : Tendsto (fun k => lam (φ k)) atTop (𝓝 0) := hlam_tend.comp hφ.tendsto_atTop
  have hev1 : ∀ᶠ k in atTop, lam (φ k) < lam₀ := hlamφ (Iio_mem_nhds hlam₀)
  have hev2 : ∀ᶠ k in atTop, |a (φ k) - c| < δ / 2 := by
    filter_upwards [hc (Metric.ball_mem_nhds c (half_pos hδ))] with k hk
    simpa [Metric.mem_ball, Real.dist_eq] using hk
  obtain ⟨k, hk_lt, hk_c⟩ := (hev1.and hev2).exists
  let l : ℝ := lam (φ k)
  have hl_pos : 0 < l := hlam_pos (φ k)
  have hl_mem : l ∈ Set.Ioo (0 : ℝ) lam₀ := ⟨hl_pos, hk_lt⟩
  obtain ⟨-, hwb, hwL, -, hws⟩ := hv_spec l hl_pos
  have h_unif : ∀ y, |l * v l y + c| ≤ δ := fun y => by
    have h1 := hosc l hl_mem y
    have h2 : |l * v l y + c| ≤ l * |v l y - v l 0| + |a (φ k) - c| := by
      have hid : l * v l y + c = l * (v l y - v l 0) - (a (φ k) - c) := by
        dsimp only [a, l]
        ring
      rw [hid]
      calc |l * (v l y - v l 0) - (a (φ k) - c)|
          ≤ |l * (v l y - v l 0)| + |a (φ k) - c| := abs_sub _ _
        _ = l * |v l y - v l 0| + |a (φ k) - c| := by rw [abs_mul, abs_of_pos hl_pos]
    linarith
  refine ⟨v l, hwb, hwL.uniformContinuous, ?_, ?_⟩
  · rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro y _ q hq
    have h1 : l * v l y + H y (p + q) ≤ 0 := hws.1.le_zero trivial hq
    have h2 := (abs_le.mp (h_unif y)).1
    change H y (p + q) - (c + δ) ≤ 0
    linarith
  · rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro y _ q hq
    have h1 : 0 ≤ l * v l y + H y (p + q) := hws.2.nonneg trivial hq
    have h2 := (abs_le.mp (h_unif y)).2
    change 0 ≤ H y (p + q) - (c - δ)
    linarith

/-- **Uniqueness half of Theorem 5.7** (Tran, `thm: AP H bar`, `chapter-almostperiodic.tex`,
statement lines 238–245, proof lines 261–275): at most one constant `c` admits `δ`-approximate
correctors for every `δ > 0`. -/
theorem isAlmostPeriodicCellConstant_unique {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {c₁ c₂ : ℝ} (h₁ : IsAlmostPeriodicCellConstant H p c₁)
    (h₂ : IsAlmostPeriodicCellConstant H p c₂) : c₁ = c₂ := by
  have key : ∀ {c₁ c₂ : ℝ}, IsAlmostPeriodicCellConstant H p c₁ →
      IsAlmostPeriodicCellConstant H p c₂ → ¬ c₁ < c₂ := by
    intro c₁ c₂ h₁ h₂ hc
    let δ : ℝ := (c₂ - c₁) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨w₁, hw₁b, hw₁u, hw₁s, -⟩ := h₁ δ hδ
    obtain ⟨w₂, hw₂b, hw₂u, -, hw₂p⟩ := h₂ δ hδ
    have hle := hH.le_of_subsolution_supersolution p hw₁u.continuous hw₁b hw₂u.continuous hw₂b
      hw₁s hw₂p
    dsimp only [δ] at hle
    linarith
  rcases lt_trichotomy c₁ c₂ with h | h | h
  · exact absurd h (key h₁ h₂)
  · exact h
  · exact absurd h (key h₂ h₁)

/-- **Theorem 5.7** (Tran, `thm: AP H bar`, `chapter-almostperiodic.tex`, lines 238–245): for
each `p ∈ ℝⁿ`, there is a unique constant `c ∈ ℝ` admitting bounded uniformly continuous
`δ`-approximate correctors for every `δ > 0`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.existsUnique_isAlmostPeriodicCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃! c : ℝ, IsAlmostPeriodicCellConstant H p c := by
  obtain ⟨c, hc⟩ := hH.exists_isAlmostPeriodicCellConstant p
  exact ⟨c, hc, fun c' hc' => isAlmostPeriodicCellConstant_unique hH p hc' hc⟩

/-! ### Definition 5.8: the almost periodic effective Hamiltonian -/

/-- `almostPeriodicEffectiveHamiltonian hH p` is a cell constant at `p` (Definition 5.8). -/
theorem isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsAlmostPeriodicCellConstant H p (almostPeriodicEffectiveHamiltonian hH p) :=
  Classical.epsilon_spec (hH.exists_isAlmostPeriodicCellConstant p)

/-- `almostPeriodicEffectiveHamiltonian hH p` is the unique cell constant at `p`
(Definition 5.8). -/
theorem almostPeriodicEffectiveHamiltonian_eq_of_isAlmostPeriodicCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : IsAlmostPeriodicCellConstant H p c) :
    almostPeriodicEffectiveHamiltonian hH p = c :=
  isAlmostPeriodicCellConstant_unique hH p
    (isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian hH p) hc

/-- Existence of a `δ`-approximate corrector of the cell problem at `p` for every `δ > 0`
(Tran, Definition 5.8, `chapter-almostperiodic.tex`, lines 281–289). -/
theorem IsAlmostPeriodicCoerciveHamiltonian.exists_almostPeriodicApproxCorrector {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      IsAlmostPeriodicApproxCorrector H p (almostPeriodicEffectiveHamiltonian hH p) δ w :=
  isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian hH p δ hδ

/-- **Sublinearity of bounded functions** (Tran, `chapter-almostperiodic.tex`, line 296): any
function `w` with bounded range (in particular, every `δ`-approximate corrector) is sublinear as
`‖y‖ → ∞`. -/
theorem tendsto_div_norm_of_isBounded {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : Bornology.IsBounded (Set.range w)) :
    Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin n) => w y / ‖y‖)
      (Filter.comap norm Filter.atTop) (nhds 0) := by
  obtain ⟨B, hB⟩ := hw.subset_closedBall (0 : ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Filter.eventually_ge_atTop (max 1 ((|B| + 1) / ε))).comap norm] with y hy
  have hy1 : 1 ≤ ‖y‖ := (le_max_left _ _).trans hy
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy1
  have hy_big : (|B| + 1) / ε ≤ ‖y‖ := (le_max_right _ _).trans hy
  have hwB : |w y| ≤ |B| := by
    have := hB ⟨y, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact this.trans (le_abs_self B)
  have heps : |B| + 1 ≤ ε * ‖y‖ := by linarith [(div_le_iff₀ hε).mp hy_big]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hy_pos, div_lt_iff₀ hy_pos]
  linarith

end PDEBase.HamiltonJacobi
