/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonian
import PDEBase.Spec.HamiltonJacobi.DiscountedCell
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.DiscountedCellTools

/-!
# Estimates for the discounted cell problem

This file formalizes Lemma 4.38 (`lem: estimates for discount E-p`) and the named discounted cell
solution `v^λ(y, p)` from Section 4.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-periodic.tex`, lines 2431–2455, proof lines 2458–2488).

The "in particular" claim of part (i), `|H̄(p) - H̄(q)| ≤ C |p - q|`, is already on `main` as
`IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian` (`EffectiveHamiltonian.lean`),
and part (ii) for a single `p` is `IsPeriodicCoerciveHamiltonian.exists_discounted_rate`. Here we
prove Lipschitz dependence on `p` for bounded continuous discounted solutions, uniformity of the
convergence rate over balls `p ∈ B̄(0, R)`, uniqueness of bounded continuous discounted solutions,
and the properties of the canonical solution `discountedCellSolution`, which is defined in
`PDEBase.Spec.HamiltonJacobi.DiscountedCell`.

## Proof outline (the book's)

1. For Lemma 4.38 (i), when `p ↦ H(y, p)` is `C`-Lipschitz uniformly in `y`, adding or
   subtracting `C ‖p - q‖ / λ` to a solution at `q` gives a super- and a subsolution of the
   discounted problem at `p`; comparison for the discounted equation yields the estimate.
2. For Lemma 4.38 (ii), fix `R`. For `p ∈ B̄(0, R)`, take a continuous periodic cell solution `v`
   at level `H̄(p)`. The Lipschitz bound on `H̄` gives `H̄(p) ≤ H̄(0) + C R`, coercivity bounds `Dv`
   uniformly in `p` on the ball, normalizing by `v - v 0` gives a uniform `L^∞` bound `K₂(R)` via
   periodicity, and comparison against `v - H̄(p)/λ ± K₂(R)` gives the uniform rate `2 K₂(R) λ`.
3. Uniqueness follows from comparison both ways, yielding `discountedCellSolution` and direct
   corollaries of Lemma 4.38 (i)–(ii) for it.

## Main declarations

* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.discounted_lipschitz_in_p`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate_uniform`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution`
* `PDEBase.HamiltonJacobi.discountedCellSolution`
* `PDEBase.HamiltonJacobi.continuous_discountedCellSolution`
* `PDEBase.HamiltonJacobi.isBounded_range_discountedCellSolution`
* `PDEBase.HamiltonJacobi.isStaticViscositySolution_discountedCellSolution`
* `PDEBase.HamiltonJacobi.eq_discountedCellSolution`
* `PDEBase.HamiltonJacobi.isPeriodic_discountedCellSolution`
* `PDEBase.HamiltonJacobi.discountedCellSolution_lipschitz_in_p`
* `PDEBase.HamiltonJacobi.exists_discountedCellSolution_rate_uniform`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (isSubgradient_sub_const isSupergradient_sub_const)

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### The rate from a bounded cell solution -/

/-- Step 5 of Lemma 4.38 (ii): a continuous cell solution `v` at `p` with `|v y| ≤ M` everywhere
gives `|λ w y + H̄(p)| ≤ 2 M λ` for every bounded continuous discounted solution `w`. -/
lemma discounted_rate_of_cell_solution_bound {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) {v : Eu n → ℝ} {M : ℝ}
    (hvc : Continuous v) (hvM : ∀ y, |v y| ≤ M)
    (hvs : IsCellSolution H p (effectiveHamiltonian hH p) v)
    {lam : ℝ} (hlam : 0 < lam) {w : Eu n → ℝ}
    (hwc : Continuous w) (hwb : Bornology.IsBounded (Set.range w))
    (hws : IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w)
    (y : Eu n) :
    |lam * w y + effectiveHamiltonian hH p| ≤ 2 * M * lam := by
  set c : ℝ := effectiveHamiltonian hH p
  obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution p c hvc hvs.1
  have hvb : Bornology.IsBounded (Set.range v) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hvM z
  obtain ⟨K, hK⟩ := lipschitz_of_discounted_subsolution hH p hlam hwc hwb hws.1
  have hcl : lam * (c / lam) = c := by field_simp
  have hsubv : IsStaticViscositySubsolution Set.univ (fun y r q => lam * r + H y (p + q))
      (fun z => v z - (M + c / lam)) := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro x _ q hq
    have hq' := (isSupergradient_sub_const v _ x q).mp hq
    have h : H x (p + q) - c ≤ 0 := hvs.1.le_zero trivial hq'
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hvM x)).2 hlam.le
    change lam * (v x - (M + c / lam)) + H x (p + q) ≤ 0
    nlinarith
  have hsupv : IsStaticViscositySupersolution Set.univ (fun y r q => lam * r + H y (p + q))
      (fun z => v z - (c / lam - M)) := by
    rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro x _ q hq
    have hq' := (isSubgradient_sub_const v _ x q).mp hq
    have h : 0 ≤ H x (p + q) - c := hvs.2.nonneg trivial hq'
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hvM x)).1 hlam.le
    change 0 ≤ lam * (v x - (c / lam - M)) + H x (p + q)
    nlinarith
  have hlow := discounted_comparison hH p hlam (isBounded_range_sub_const hvb _)
    (hvc.sub continuous_const) hwb hK hsubv hws.2 y
  have hup := discounted_comparison hH p hlam hwb hwc (isBounded_range_sub_const hvb _)
    (lipschitzWith_sub_const hL _) hws.1 hsupv y
  have hlow' : v y - (M + c / lam) ≤ w y := hlow
  have hup' : w y ≤ v y - (c / lam - M) := hup
  have h1 := mul_le_mul_of_nonneg_left hlow' hlam.le
  have h2 := mul_le_mul_of_nonneg_left hup' hlam.le
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (hvM y)).1 hlam.le
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp (hvM y)).2 hlam.le
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Lemma 4.38 (i) and (ii) -/

/-- **Lemma 4.38 (i), Lipschitz dependence on `p`** (Tran, `lem: estimates for discount E-p`,
`chapter-periodic.tex`, statement lines 2443–2447, proof lines 2459–2466): if `H(y, ·)` is
`C`-Lipschitz for every `y`, then for `λ > 0` and any bounded continuous viscosity solutions
`wp, wq` of `λ w + H(y, p + Dw) = 0` and `λ w + H(y, q + Dw) = 0`, we have
`λ |wp y - wq y| ≤ C ‖p - q‖`. No explicit periodicity assumption is needed because bounded
continuous solutions on `ℝⁿ` are unique (hence periodic). The "in particular" bound
`|H̄(p) - H̄(q)| ≤ C ‖p - q‖` is already `lipschitzWith_effectiveHamiltonian`. -/
theorem IsPeriodicCoerciveHamiltonian.discounted_lipschitz_in_p {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    {lam : ℝ} (hlam : 0 < lam) {p q : EuclideanSpace ℝ (Fin n)}
    {wp wq : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwp_cont : Continuous wp) (hwp_bdd : Bornology.IsBounded (Set.range wp))
    (hwp : IsStaticViscositySolution Set.univ (fun y r q' => lam * r + H y (p + q')) wp)
    (hwq_cont : Continuous wq) (hwq_bdd : Bornology.IsBounded (Set.range wq))
    (hwq : IsStaticViscositySolution Set.univ (fun y r q' => lam * r + H y (q + q')) wq)
    (y : EuclideanSpace ℝ (Fin n)) :
    lam * |wp y - wq y| ≤ C * ‖p - q‖ := by
  set a : ℝ := (C : ℝ) * ‖p - q‖ / lam
  have ha : lam * a = (C : ℝ) * ‖p - q‖ := by
    dsimp [a]
    field_simp
  obtain ⟨Kp, hKp⟩ := lipschitz_of_discounted_subsolution hH p hlam hwp_cont hwp_bdd hwp.1
  obtain ⟨Kq, hKq⟩ := lipschitz_of_discounted_subsolution hH q hlam hwq_cont hwq_bdd hwq.1
  -- `wq - C ‖p - q‖ / λ` is a subsolution and `wq + C ‖p - q‖ / λ` a supersolution at `p`
  have hsubq : IsStaticViscositySubsolution Set.univ (fun y r q' => lam * r + H y (p + q'))
      (fun z => wq z - a) := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro x _ z hz
    have hz' := (isSupergradient_sub_const wq a x z).mp hz
    have h1 : lam * wq x + H x (q + z) ≤ 0 := hwq.1.le_zero trivial hz'
    have h2 := (hLip x).dist_le_mul (p + z) (q + z)
    rw [dist_add_right, Real.dist_eq, dist_eq_norm] at h2
    have h3 : H x (p + z) - H x (q + z) ≤ C * ‖p - q‖ := (abs_le.mp h2).2
    change lam * (wq x - a) + H x (p + z) ≤ 0
    nlinarith
  have hsupq : IsStaticViscositySupersolution Set.univ (fun y r q' => lam * r + H y (p + q'))
      (fun z => wq z - (-a)) := by
    rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro x _ z hz
    have hz' := (isSubgradient_sub_const wq (-a) x z).mp hz
    have h1 : 0 ≤ lam * wq x + H x (q + z) := hwq.2.nonneg trivial hz'
    have h2 := (hLip x).dist_le_mul (p + z) (q + z)
    rw [dist_add_right, Real.dist_eq, dist_eq_norm] at h2
    have h3 : -((C : ℝ) * ‖p - q‖) ≤ H x (p + z) - H x (q + z) := (abs_le.mp h2).1
    change 0 ≤ lam * (wq x - (-a)) + H x (p + z)
    nlinarith
  have hlow := discounted_comparison hH p hlam (isBounded_range_sub_const hwq_bdd a)
    (hwq_cont.sub continuous_const) hwp_bdd hKp hsubq hwp.2 y
  have hup := discounted_comparison hH p hlam hwp_bdd hwp_cont
    (isBounded_range_sub_const hwq_bdd (-a)) (lipschitzWith_sub_const hKq (-a)) hwp.1 hsupq y
  have hlow' : wq y - a ≤ wp y := hlow
  have hup' : wp y ≤ wq y - (-a) := hup
  have h1 := mul_le_mul_of_nonneg_left hlow' hlam.le
  have h2 := mul_le_mul_of_nonneg_left hup' hlam.le
  rw [← abs_of_pos hlam, ← abs_mul, abs_le]
  constructor <;> nlinarith

/-- **Lemma 4.38 (ii), rate of the discounted approximation uniformly on balls** (Tran,
`lem: estimates for discount E-p`, `chapter-periodic.tex`, statement lines 2448–2452, proof
lines 2468–2487): for every `R`, there is `K ≥ 0` (independent of `p ∈ B̄(0, R)`, `λ > 0`, `w`,
`y`) such that every bounded continuous viscosity solution `w` of `λ w + H(y, p + Dw) = 0`
satisfies `|λ w y + H̄(p)| ≤ K λ`. The book states the open ball `B(0, R)`; the closed ball is
slightly stronger by the same proof. In step 4 of the book's proof, the cell solution `v` is
normalized by subtracting `v 0` (`v - v 0`) rather than `min v`, which gives the same uniform
bound via `exists_cell_norm_bound`. -/
theorem IsPeriodicCoerciveHamiltonian.exists_discounted_rate_uniform {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ lam : ℝ, 0 < lam → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        Continuous w → Bornology.IsBounded (Set.range w) →
        IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w →
        ∀ y, |lam * w y + effectiveHamiltonian hH p| ≤ K * lam := by
  obtain ⟨Rc, hRc⟩ := exists_cell_norm_bound n
  have hRc0 : 0 ≤ Rc := by
    obtain ⟨k, hk⟩ := hRc 0
    exact (norm_nonneg _).trans hk
  obtain ⟨R', hR'⟩ := hH.coercive (effectiveHamiltonian hH 0 + C * R + 1)
  set K₁ : ℝ≥0 := (R' + R).toNNReal
  set K₂ : ℝ := (K₁ : ℝ) * Rc
  have hK₂0 : 0 ≤ K₂ := mul_nonneg K₁.coe_nonneg hRc0
  refine ⟨2 * K₂, by positivity, fun p hp lam hlam w hwc hwb hws y => ?_⟩
  -- Step 1: periodic continuous cell solution at `H̄(p)`
  obtain ⟨v, hvc, hvp, hvs⟩ := isCellConstant_effectiveHamiltonian hH p
  -- Step 2: `H̄(p) ≤ H̄(0) + C R`
  have hpR : ‖p‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hp
  have hHbar : effectiveHamiltonian hH p ≤ effectiveHamiltonian hH 0 + C * R := by
    have hdist := (hH.lipschitzWith_effectiveHamiltonian hLip).dist_le_mul p 0
    rw [Real.dist_eq, dist_zero_right] at hdist
    have h1 := (abs_le.mp hdist).2
    have h2 : (C : ℝ) * ‖p‖ ≤ C * R := mul_le_mul_of_nonneg_left hpR C.coe_nonneg
    linarith
  -- Step 3: normalize `v₀ = v - v 0` and obtain uniform Lipschitz constant `K₁` by coercivity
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
    exact h3.trans ((by linarith : ‖p + q‖ + ‖p‖ ≤ R' + R).trans (Real.le_coe_toNNReal _))
  -- Step 4: uniform `L^∞` bound `K₂ = K₁ * Rc`
  have hv₀M : ∀ z, |v₀ z| ≤ K₂ := fun z => abs_le_of_periodic_lipschitz hRc hv₀p hv₀L hv₀0 z
  -- Step 5: discounted comparison gives `|λ w y + H̄(p)| ≤ 2 K₂ λ`
  exact discounted_rate_of_cell_solution_bound hH p hv₀c hv₀M hv₀s hlam hwc hwb hws y

/-! ### Uniqueness and the named discounted cell solution `v^λ(y, p)` -/

/-- **Uniqueness for the discounted cell problem** (`chapter-periodic.tex`, lines 2431–2434): for
every `p` and `λ > 0`, the discounted equation `λ v + H(y, p + Dv) = 0` has a unique bounded
continuous viscosity solution in `ℝⁿ`. -/
theorem IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! v : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous v ∧ Bornology.IsBounded (Set.range v) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v := by
  obtain ⟨_, _, hsol⟩ := hH.exists_discounted_solution p
  obtain ⟨v, hvc, hvp, hvL, -, hvs⟩ := hsol lam hlam
  have hvb : Bornology.IsBounded (Set.range v) := isBounded_range_of_periodic hvc hvp
  refine ⟨v, ⟨hvc, hvb, hvs⟩, fun w ⟨hwc, hwb, hws⟩ => funext fun y => ?_⟩
  obtain ⟨Kw, hKw⟩ := lipschitz_of_discounted_subsolution hH p hlam hwc hwb hws.1
  exact le_antisymm
    (discounted_comparison hH p hlam hwb hwc hvb hvL hws.1 hvs.2 y)
    (discounted_comparison hH p hlam hvb hvc hwb hKw hvs.1 hws.2 y)

private lemma discountedCellSolution_spec {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam) (p : Eu n) :
    Continuous (discountedCellSolution hH lam p) ∧
      Bornology.IsBounded (Set.range (discountedCellSolution hH lam p)) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q))
        (discountedCellSolution hH lam p) := by
  have h := Classical.epsilon_spec (hH.existsUnique_discounted_solution p hlam).exists
  simpa [discountedCellSolution, hlam] using h

/-- For `λ > 0`, `discountedCellSolution hH lam p` is continuous (`chapter-periodic.tex`,
line 2434). -/
theorem continuous_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) :
    Continuous (discountedCellSolution hH lam p) :=
  (discountedCellSolution_spec hH hlam p).1

/-- For `λ > 0`, `discountedCellSolution hH lam p` has bounded range (`chapter-periodic.tex`,
line 2434). -/
theorem isBounded_range_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (Set.range (discountedCellSolution hH lam p)) :=
  (discountedCellSolution_spec hH hlam p).2.1

/-- For `λ > 0`, `discountedCellSolution hH lam p` is a static viscosity solution of
`λ v + H(y, p + Dv) = 0` (`chapter-periodic.tex`, lines 2431–2434). -/
theorem isStaticViscositySolution_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) :
    IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q))
      (discountedCellSolution hH lam p) :=
  (discountedCellSolution_spec hH hlam p).2.2

/-- Every bounded continuous viscosity solution `w` of `λ w + H(y, p + Dw) = 0` (`λ > 0`) equals
`discountedCellSolution hH lam p` (`chapter-periodic.tex`, line 2434). -/
theorem eq_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : Continuous w) (hw_bdd : Bornology.IsBounded (Set.range w))
    (hw : IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w) :
    w = discountedCellSolution hH lam p :=
  (hH.existsUnique_discounted_solution p hlam).unique ⟨hw_cont, hw_bdd, hw⟩
    (discountedCellSolution_spec hH hlam p)

/-- For `λ > 0`, `discountedCellSolution hH lam p` is `ℤⁿ`-periodic (`chapter-periodic.tex`,
lines 2431–2434). -/
theorem isPeriodic_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) :
    IsPeriodic (discountedCellSolution hH lam p) := by
  intro k x
  set s : Eu n := WithLp.toLp 2 (fun i => (k i : ℝ))
  let w : Eu n → ℝ := fun y => discountedCellSolution hH lam p (y + s)
  have hwc : Continuous w :=
    (continuous_discountedCellSolution hH hlam p).comp (continuous_id.add continuous_const)
  have hwb : Bornology.IsBounded (Set.range w) :=
    (isBounded_range_discountedCellSolution hH hlam p).subset
      (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩)
  have hF : ∀ y r q, (fun y r q => lam * r + H y (p + q)) (y + s) r q =
      (fun y r q => lam * r + H y (p + q)) y r q := by
    intro y r q
    change lam * r + H (y + s) (p + q) = lam * r + H y (p + q)
    rw [hH.periodic k y (p + q)]
  have hws := isStaticViscositySolution_translate s hF
    (isStaticViscositySolution_discountedCellSolution hH hlam p)
  exact congrFun (eq_discountedCellSolution hH hlam p hwc hwb hws) x

/-- **Lemma 4.38 (i)** specialized to `discountedCellSolution` (Tran,
`lem: estimates for discount E-p`, `chapter-periodic.tex`, lines 2443–2447). -/
theorem discountedCellSolution_lipschitz_in_p {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    {lam : ℝ} (hlam : 0 < lam) (p q y : EuclideanSpace ℝ (Fin n)) :
    lam * |discountedCellSolution hH lam p y - discountedCellSolution hH lam q y| ≤
      C * ‖p - q‖ :=
  hH.discounted_lipschitz_in_p hLip hlam
    (continuous_discountedCellSolution hH hlam p)
    (isBounded_range_discountedCellSolution hH hlam p)
    (isStaticViscositySolution_discountedCellSolution hH hlam p)
    (continuous_discountedCellSolution hH hlam q)
    (isBounded_range_discountedCellSolution hH hlam q)
    (isStaticViscositySolution_discountedCellSolution hH hlam q) y

/-- **Lemma 4.38 (ii)** specialized to `discountedCellSolution` (Tran,
`lem: estimates for discount E-p`, `chapter-periodic.tex`, lines 2448–2452). -/
theorem exists_discountedCellSolution_rate_uniform {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ lam : ℝ, 0 < lam → ∀ y : EuclideanSpace ℝ (Fin n),
        |lam * discountedCellSolution hH lam p y + effectiveHamiltonian hH p| ≤ K * lam := by
  obtain ⟨K, hK0, hK⟩ := hH.exists_discounted_rate_uniform hLip R
  exact ⟨K, hK0, fun p hp lam hlam y =>
    hK p hp lam hlam _ (continuous_discountedCellSolution hH hlam p)
      (isBounded_range_discountedCellSolution hH hlam p)
      (isStaticViscositySolution_discountedCellSolution hH hlam p) y⟩

end PDEBase.HamiltonJacobi

end
