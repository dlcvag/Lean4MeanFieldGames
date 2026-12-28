/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.DiscountedCellEstimates
import PDEBase.HamiltonJacobi.HomogenizationRate.Basic
import PDEBase.HamiltonJacobi.HomogenizationRate.Family
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.DiscountedCellTools

/-!
# Discounted correctors as a corrector family, for a `C¹` Hamiltonian

Lemma 4.38 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 2431–2487) is proved on main for a Hamiltonian that is globally
Lipschitz in `p`. The rate of convergence theorem 4.37 assumes only that `H` is `C¹`. Here the
estimates of Lemma 4.38 are proved for a `C¹` periodic coercive Hamiltonian, on a ball `‖p‖ ≤ R`
and for `λ ∈ (0, 1]`, where the gradients of the discounted solutions stay in a bounded set by
coercivity and `H` is Lipschitz on that set. They are packaged as an `IsCorrectorFamily`.

## Main declarations

* `PDEBase.HamiltonJacobi.exists_discounted_corrector_family`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (isSubgradient_sub_const isSupergradient_sub_const
  norm_le_of_isSubgradient_lipschitz norm_le_of_isSupergradient_lipschitz)

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Bounds uniform over balls in `p` -/

/-- `H̄` is bounded on every ball. -/
private lemma exists_bound_effectiveHamiltonian {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Eu n, ‖p‖ ≤ R → |effectiveHamiltonian hH p| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Eu n) R).exists_bound_of_continuousOn
    hH.continuous_effectiveHamiltonian.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
  have := hM p (by simpa using hp)
  have h2 : |effectiveHamiltonian hH p| ≤ M := by simpa using this
  exact h2.trans (le_max_left _ _)

/-! ### The rate `|λ v^λ + H̄(p)| ≤ K λ`, uniformly on balls, for a `C⁰` Hamiltonian -/

/-- **Lemma 4.38 (ii) without the Lipschitz hypothesis on `H`**: for every `R` there is `K ≥ 0`
with `|λ w y + H̄(p)| ≤ K λ` for `‖p‖ ≤ R`, `λ > 0` and every bounded continuous solution `w` of
the discounted equation. The Lipschitz hypothesis of `exists_discounted_rate_uniform` only gave
a bound on `H̄` on the ball, which here comes from continuity. -/
theorem exists_discounted_rate_ball {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Eu n, ‖p‖ ≤ R → ∀ lam : ℝ, 0 < lam → ∀ w : Eu n → ℝ,
      Continuous w → Bornology.IsBounded (Set.range w) →
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w →
      ∀ y, |lam * w y + effectiveHamiltonian hH p| ≤ K * lam := by
  obtain ⟨Rc, hRc⟩ := exists_cell_norm_bound n
  have hRc0 : 0 ≤ Rc := by
    obtain ⟨k, hk⟩ := hRc 0
    exact (norm_nonneg _).trans hk
  obtain ⟨MH, hMH0, hMH⟩ := exists_bound_effectiveHamiltonian hH R
  obtain ⟨R', hR'⟩ := hH.coercive (MH + 1)
  set K₁ : ℝ≥0 := (R' + max R 0).toNNReal
  set K₂ : ℝ := (K₁ : ℝ) * Rc
  have hK₂0 : 0 ≤ K₂ := mul_nonneg K₁.coe_nonneg hRc0
  refine ⟨2 * K₂, by positivity, fun p hp lam hlam w hwc hwb hws y => ?_⟩
  obtain ⟨v, hvc, hvp, hvs⟩ := isCellConstant_effectiveHamiltonian hH p
  have hHbar : effectiveHamiltonian hH p ≤ MH := (le_abs_self _).trans (hMH p hp)
  let v₀ : Eu n → ℝ := fun z => v z - v 0
  have hv₀c : Continuous v₀ := hvc.sub continuous_const
  have hv₀p : IsPeriodic v₀ := fun k x => by
    simp only [v₀]
    rw [hvp k x]
  have hv₀0 : v₀ 0 = 0 := by simp [v₀]
  have hv₀s : IsCellSolution H p (effectiveHamiltonian hH p) v₀ := by
    rw [IsCellSolution, isStaticViscositySolution_iff_of_isOpen isOpen_univ]
    exact ⟨fun y' _ q hq => hvs.1.le_zero trivial ((isSupergradient_sub_const v (v 0) y' q).mp hq),
      fun y' _ q hq => hvs.2.nonneg trivial ((isSubgradient_sub_const v (v 0) y' q).mp hq)⟩
  have hv₀L : LipschitzWith K₁ v₀ := by
    refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hv₀c
      fun y' q hq => ?_
    have h1 : H y' (p + q) - effectiveHamiltonian hH p ≤ 0 := hv₀s.1.le_zero trivial hq
    have h2 : ‖p + q‖ < R' := by
      by_contra hnot
      have := hR' y' (p + q) (not_lt.mp hnot)
      linarith
    have h3 : ‖q‖ ≤ ‖p + q‖ + ‖p‖ := by
      have := norm_sub_le (p + q) p
      simpa using this
    have h4 : ‖p‖ ≤ max R 0 := hp.trans (le_max_left _ _)
    exact h3.trans ((by linarith : ‖p + q‖ + ‖p‖ ≤ R' + max R 0).trans
      (Real.le_coe_toNNReal _))
  have hv₀M : ∀ z, |v₀ z| ≤ K₂ := fun z => abs_le_of_periodic_lipschitz hRc hv₀p hv₀L hv₀0 z
  exact discounted_rate_of_cell_solution_bound hH p hv₀c hv₀M hv₀s hlam hwc hwb hws y

/-! ### Gradient bounds -/

/-- The discounted solutions `v^λ(·, p)`, `‖p‖ ≤ R`, `λ ≤ 1`, are Lipschitz with one constant. -/
theorem exists_discounted_lipschitz_xi {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (R : ℝ) :
    ∃ G : ℝ≥0, ∀ p : Eu n, ‖p‖ ≤ R → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      LipschitzWith G (discountedCellSolution hH lam p) := by
  obtain ⟨K, hK0, hK⟩ := exists_discounted_rate_ball hH R
  obtain ⟨MH, hMH0, hMH⟩ := exists_bound_effectiveHamiltonian hH R
  obtain ⟨R', hR'⟩ := hH.coercive (MH + K + 1)
  refine ⟨(R' + max R 0).toNNReal, fun p hp lam hlam hlam1 => ?_⟩
  have hc := continuous_discountedCellSolution hH hlam p
  refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hc fun y q hq => ?_
  have h1 : lam * discountedCellSolution hH lam p y + H y (p + q) ≤ 0 :=
    (isStaticViscositySolution_discountedCellSolution hH hlam p).1.le_zero trivial hq
  have hrate := hK p hp lam hlam _ hc (isBounded_range_discountedCellSolution hH hlam p)
    (isStaticViscositySolution_discountedCellSolution hH hlam p) y
  have hM := hMH p hp
  have h2 : ‖p + q‖ < R' := by
    by_contra hnot
    have h5 := hR' y (p + q) (not_lt.mp hnot)
    have h3 := (abs_le.mp hrate).1
    have h4 := (abs_le.mp hM).2
    nlinarith
  have h3 : ‖q‖ ≤ ‖p + q‖ + ‖p‖ := by
    have := norm_sub_le (p + q) p
    simpa using this
  have h4 : ‖p‖ ≤ max R 0 := hp.trans (le_max_left _ _)
  exact h3.trans ((by linarith : ‖p + q‖ + ‖p‖ ≤ R' + max R 0).trans (Real.le_coe_toNNReal _))

/-- Lipschitz dependence of `v^λ` on `p`, locally uniformly: `λ |v^λ(y, p) - v^λ(y, q)| ≤ C ‖p - q‖`
for `‖p‖, ‖q‖ ≤ R` and `λ ≤ 1`. The constant is the Lipschitz constant of `H` on
`ℝⁿ × B̄(0, R + G)`,
where `G` bounds the gradients of the `v^λ(·, p)`. -/
theorem exists_discounted_lipschitz_p {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hC1 : ContDiff ℝ 1 (Function.uncurry H)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : Eu n, ‖p‖ ≤ R → ‖q‖ ≤ R → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∀ y, lam * |discountedCellSolution hH lam p y - discountedCellSolution hH lam q y| ≤
        C * ‖p - q‖ := by
  obtain ⟨G, hG⟩ := exists_discounted_lipschitz_xi hH R
  obtain ⟨LH, hLH0, hLH⟩ := exists_lipschitz_of_periodic_contDiff hH.periodic hC1 (R + G)
  refine ⟨LH, hLH0, fun p q hp hq lam hlam hlam1 y => ?_⟩
  set wp := discountedCellSolution hH lam p with hwp_def
  set wq := discountedCellSolution hH lam q with hwq_def
  have hwp_cont := continuous_discountedCellSolution hH hlam p
  have hwq_cont := continuous_discountedCellSolution hH hlam q
  have hwp_bdd := isBounded_range_discountedCellSolution hH hlam p
  have hwq_bdd := isBounded_range_discountedCellSolution hH hlam q
  have hwp := isStaticViscositySolution_discountedCellSolution hH hlam p
  have hwq := isStaticViscositySolution_discountedCellSolution hH hlam q
  have hKp : LipschitzWith G wp := hG p hp lam hlam hlam1
  have hKq : LipschitzWith G wq := hG q hq lam hlam hlam1
  set a : ℝ := LH * ‖p - q‖ / lam with ha_def
  have ha : lam * a = LH * ‖p - q‖ := by
    rw [ha_def]
    field_simp
  have hHdiff : ∀ x z : Eu n, ‖z‖ ≤ G → |H x (p + z) - H x (q + z)| ≤ LH * ‖p - q‖ := by
    intro x z hz
    have h1 : ‖p + z‖ ≤ R + G := (norm_add_le _ _).trans (by linarith)
    have h2 : ‖q + z‖ ≤ R + G := (norm_add_le _ _).trans (by linarith)
    have := hLH x x (p + z) (q + z) h1 h2
    have e : p + z - (q + z) = p - q := by abel
    simpa [e] using this
  have hsubq : IsStaticViscositySubsolution Set.univ (fun y r q' => lam * r + H y (p + q'))
      (fun z => wq z - a) := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro x _ z hz
    have hz' := (isSupergradient_sub_const wq a x z).mp hz
    have h1 : lam * wq x + H x (q + z) ≤ 0 := hwq.1.le_zero trivial hz'
    have h2 := hHdiff x z (norm_le_of_isSupergradient_lipschitz hKq hz')
    have h3 : H x (p + z) - H x (q + z) ≤ LH * ‖p - q‖ := (abs_le.mp h2).2
    change lam * (wq x - a) + H x (p + z) ≤ 0
    nlinarith
  have hsupq : IsStaticViscositySupersolution Set.univ (fun y r q' => lam * r + H y (p + q'))
      (fun z => wq z - (-a)) := by
    rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro x _ z hz
    have hz' := (isSubgradient_sub_const wq (-a) x z).mp hz
    have h1 : 0 ≤ lam * wq x + H x (q + z) := hwq.2.nonneg trivial hz'
    have h2 := hHdiff x z (norm_le_of_isSubgradient_lipschitz hKq hz')
    have h3 : -(LH * ‖p - q‖) ≤ H x (p + z) - H x (q + z) := (abs_le.mp h2).1
    change 0 ≤ lam * (wq x - (-a)) + H x (p + z)
    nlinarith
  have hsubp : IsStaticViscositySubsolution Set.univ (fun y r q' => lam * r + H y (q + q'))
      (fun z => wp z - a) := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro x _ z hz
    have hz' := (isSupergradient_sub_const wp a x z).mp hz
    have h1 : lam * wp x + H x (p + z) ≤ 0 := hwp.1.le_zero trivial hz'
    have h2 := hHdiff x z (norm_le_of_isSupergradient_lipschitz hKp hz')
    have h3 : -(LH * ‖p - q‖) ≤ H x (p + z) - H x (q + z) := (abs_le.mp h2).1
    change lam * (wp x - a) + H x (q + z) ≤ 0
    nlinarith
  have hlow := discounted_comparison hH p hlam (isBounded_range_sub_const hwq_bdd a)
    (hwq_cont.sub continuous_const) hwp_bdd hKp hsubq hwp.2 y
  have hup : wp y ≤ wq y + a := by
    have := discounted_comparison hH q hlam (isBounded_range_sub_const hwp_bdd a)
      (hwp_cont.sub continuous_const) hwq_bdd hKq hsubp hwq.2 y
    have h' : wp y - a ≤ wq y := this
    linarith
  have hlow' : wq y - a ≤ wp y := hlow
  have h1 := mul_le_mul_of_nonneg_left hlow' hlam.le
  have h2 := mul_le_mul_of_nonneg_left hup hlam.le
  rw [← abs_of_pos hlam, ← abs_mul, abs_le]
  constructor <;> nlinarith

/-- **The discounted correctors form a corrector family** (Tran, Lemma 4.38,
`chapter-periodic.tex`, lines 2431–2487, for a `C¹` Hamiltonian): for every `R` there are
constants `K, G, C, B ≥ 0` such that for every `λ ∈ (0, 1]` the family
`v(ξ, p) = v^λ(ξ, p)` is a corrector family on `‖p‖ ≤ R` with error `K λ`, `ξ`-Lipschitz constant
`G`, `p`-Lipschitz constant `C / λ` and bound `B / λ`. -/
theorem exists_discounted_corrector_family {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hC1 : ContDiff ℝ 1 (Function.uncurry H)) (R : ℝ) :
    ∃ K G C B : ℝ, 0 ≤ K ∧ 0 ≤ G ∧ 0 ≤ C ∧ 0 ≤ B ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      IsCorrectorFamily H (effectiveHamiltonian hH) R (K * lam) G (C / lam) (B / lam)
        (fun ξ p => discountedCellSolution hH lam p ξ) := by
  obtain ⟨K, hK0, hK⟩ := exists_discounted_rate_ball hH R
  obtain ⟨MH, hMH0, hMH⟩ := exists_bound_effectiveHamiltonian hH R
  obtain ⟨G, hG⟩ := exists_discounted_lipschitz_xi hH R
  obtain ⟨C, hC0, hC⟩ := exists_discounted_lipschitz_p hH hC1 R
  refine ⟨K, G, C, MH + K, hK0, G.coe_nonneg, hC0, by positivity, fun lam hlam hlam1 => ?_⟩
  have hrate : ∀ p : Eu n, ‖p‖ ≤ R → ∀ y,
      |lam * discountedCellSolution hH lam p y + effectiveHamiltonian hH p| ≤ K * lam :=
    fun p hp y => hK p hp lam hlam _ (continuous_discountedCellSolution hH hlam p)
      (isBounded_range_discountedCellSolution hH hlam p)
      (isStaticViscositySolution_discountedCellSolution hH hlam p) y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ ξ' p p' hp hp'
    have h1 := (hG p hp lam hlam hlam1).dist_le_mul ξ ξ'
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 : |discountedCellSolution hH lam p ξ' - discountedCellSolution hH lam p' ξ'| ≤
        C / lam * ‖p - p'‖ := by
      have := hC p p' hp hp' lam hlam hlam1 ξ'
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      linarith
    calc |discountedCellSolution hH lam p ξ - discountedCellSolution hH lam p' ξ'|
        ≤ |discountedCellSolution hH lam p ξ - discountedCellSolution hH lam p ξ'| +
          |discountedCellSolution hH lam p ξ' - discountedCellSolution hH lam p' ξ'| := by
          have :=
              abs_add_le (discountedCellSolution hH lam p ξ - discountedCellSolution hH lam p ξ')
            (discountedCellSolution hH lam p ξ' - discountedCellSolution hH lam p' ξ')
          simpa using this
      _ ≤ _ := by
          have : (G : ℝ) * ‖ξ - ξ'‖ ≤ (G : ℝ) * ‖ξ - ξ'‖ := le_rfl
          linarith
  · intro ξ p hp
    have h1 := hrate p hp ξ
    have h2 := hMH p hp
    rw [le_div_iff₀ hlam]
    have h3 : |lam * discountedCellSolution hH lam p ξ| ≤ MH + K := by
      have := abs_sub (lam * discountedCellSolution hH lam p ξ + effectiveHamiltonian hH p)
        (effectiveHamiltonian hH p)
      have e : lam * discountedCellSolution hH lam p ξ + effectiveHamiltonian hH p -
          effectiveHamiltonian hH p = lam * discountedCellSolution hH lam p ξ := by ring
      rw [e] at this
      have : K * lam ≤ K := by nlinarith
      linarith [this]
    rw [abs_mul, abs_of_pos hlam] at h3
    linarith
  · intro ξ p q hp hq
    have h1 : 0 ≤ lam * discountedCellSolution hH lam p ξ + H ξ (p + q) :=
      (isStaticViscositySolution_discountedCellSolution hH hlam p).2.nonneg trivial hq
    have h2 := (abs_le.mp (hrate p hp ξ)).2
    linarith
  · intro ξ p q hp hq
    have h1 : lam * discountedCellSolution hH lam p ξ + H ξ (p + q) ≤ 0 :=
      (isStaticViscositySolution_discountedCellSolution hH hlam p).1.le_zero trivial hq
    have h2 := (abs_le.mp (hrate p hp ξ)).1
    linarith

end PDEBase.HamiltonJacobi

end
