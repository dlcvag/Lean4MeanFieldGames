/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.CellProblem

/-!
# Shared tools for the cell problem and its discounted approximation

Facts used by every file on the cell problem `H(y, p + Dv) = c` and on the discounted problem
`λ w + H(y, p + Dw) = 0`: comparison and the Lipschitz bound for the discounted problem, the sup
bound for a periodic Lipschitz function that vanishes at `0`, and translation of solutions.

## Main declarations

* `PDEBase.HamiltonJacobi.mul_add_le_zero_iff`, `PDEBase.HamiltonJacobi.zero_le_mul_add_iff`
* `PDEBase.HamiltonJacobi.isBounded_range_sub_const`
* `PDEBase.HamiltonJacobi.lipschitzWith_sub_const`
* `PDEBase.HamiltonJacobi.exists_cell_norm_bound`
* `PDEBase.HamiltonJacobi.abs_le_of_periodic_lipschitz`
* `PDEBase.HamiltonJacobi.isStaticViscositySolution_translate`
* `PDEBase.HamiltonJacobi.discounted_comparison`
* `PDEBase.HamiltonJacobi.lipschitz_of_discounted_subsolution`
-/

open Set Filter Topology Metric
open scoped NNReal

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains AnalysisBase.Convex

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Dividing the inequality `λ r + h ≤ 0` by `λ > 0`. -/
lemma mul_add_le_zero_iff {lam : ℝ} (hlam : 0 < lam) (r h : ℝ) :
    lam * r + h ≤ 0 ↔ r + h / lam ≤ 0 := by
  rw [show r + h / lam = (lam * r + h) / lam by field_simp, div_le_iff₀ hlam, zero_mul]

/-- Dividing the inequality `0 ≤ λ r + h` by `λ > 0`. -/
lemma zero_le_mul_add_iff {lam : ℝ} (hlam : 0 < lam) (r h : ℝ) :
    0 ≤ lam * r + h ↔ 0 ≤ r + h / lam := by
  rw [show r + h / lam = (lam * r + h) / lam by field_simp, le_div_iff₀ hlam, zero_mul]

/-- A bounded function stays bounded when a constant is subtracted. -/
lemma isBounded_range_sub_const {n : ℕ} {f : Eu n → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (a : ℝ) :
    Bornology.IsBounded (Set.range fun z => f z - a) := by
  obtain ⟨B, hB⟩ := hf.subset_closedBall (0 : ℝ)
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨B + |a|, ?_⟩
  rintro _ ⟨x, rfl⟩
  have := hB ⟨x, rfl⟩
  simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at this ⊢
  rw [abs_le] at this ⊢
  constructor <;> linarith [le_abs_self a, neg_abs_le a]

/-- A Lipschitz function keeps its constant when a constant is subtracted. -/
lemma lipschitzWith_sub_const {n : ℕ} {f : Eu n → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f)
    (a : ℝ) : LipschitzWith L (fun z => f z - a) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using hL.dist_le_mul x y

/-- Every point is within a fixed distance `R` of the integer lattice. -/
lemma exists_cell_norm_bound (n : ℕ) :
    ∃ R : ℝ, ∀ y : Eu n, ∃ k : Fin n → ℤ, ‖y - WithLp.toLp 2 (fun i => (k i : ℝ))‖ ≤ R := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (isCompact_cellCube n).isBounded
  exact ⟨R, fun y => let ⟨k, hk⟩ := exists_cellCube_shift y; ⟨k, hR _ hk⟩⟩

/-- A periodic `K`-Lipschitz function that vanishes at `0` is bounded by `K R`, where every point is
within `R` of the integer lattice. -/
lemma abs_le_of_periodic_lipschitz {n : ℕ} {R : ℝ}
    (hR : ∀ y : Eu n, ∃ k : Fin n → ℤ, ‖y - WithLp.toLp 2 (fun i => (k i : ℝ))‖ ≤ R)
    {K : ℝ≥0} {f : Eu n → ℝ} (hP : IsPeriodic f) (hL : LipschitzWith K f) (h0 : f 0 = 0)
    (y : Eu n) : |f y| ≤ K * R := by
  obtain ⟨k, hk⟩ := hR y
  have e : f y = f (y - WithLp.toLp 2 (fun i => (k i : ℝ))) := by
    have := hP k (y - WithLp.toLp 2 (fun i => (k i : ℝ)))
    rwa [sub_add_cancel] at this
  have := hL.dist_le_mul (y - WithLp.toLp 2 (fun i => (k i : ℝ))) 0
  rw [Real.dist_eq, h0, sub_zero, dist_zero_right] at this
  rw [e]
  exact this.trans (mul_le_mul_of_nonneg_left hk K.coe_nonneg)

/-- If `F` is invariant under translation by `s` in `y`, the translate of a viscosity solution by
`s` is a viscosity solution. -/
lemma isStaticViscositySolution_translate {n : ℕ}
    {F : Eu n → ℝ → Eu n → ℝ} (s : Eu n) (hF : ∀ y r q, F (y + s) r q = F y r q)
    {u : Eu n → ℝ} (h : IsStaticViscositySolution Set.univ F u) :
    IsStaticViscositySolution Set.univ F (fun y => u (y + s)) := by
  rw [isStaticViscositySolution_iff_of_isOpen isOpen_univ]
  refine ⟨fun y _ q hq => ?_, fun y _ q hq => ?_⟩
  · have hq' : AnalysisBase.Convex.IsSupergradient u (y + s) q :=
      (isSupergradient_translate u s y q).mp hq
    have := h.1.le_zero trivial hq'
    rw [hF] at this
    exact this
  · have hq' : AnalysisBase.Convex.IsSubgradient u (y + s) q :=
      (isSubgradient_translate u s y q).mp hq
    have := h.2.nonneg trivial hq'
    rw [hF] at this
    exact this

/-- **Comparison for the discounted problem** `λ w + H(y, p + Dw) = 0`: a bounded continuous
subsolution lies below a bounded Lipschitz supersolution. -/
theorem discounted_comparison {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) {lam : ℝ} (hlam : 0 < lam)
    {u v : Eu n → ℝ} {L : ℝ≥0}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v)) (hv_lip : LipschitzWith L v)
    (hu : IsStaticViscositySubsolution Set.univ (fun y r q => lam * r + H y (p + q)) u)
    (hv : IsStaticViscositySupersolution Set.univ (fun y r q => lam * r + H y (p + q)) v) :
    ∀ x, u x ≤ v x := by
  have hG_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry fun y q => H y (p + q) / lam)
      (Set.univ ×ˢ Metric.ball (0 : Eu n) R) := by
    intro R _
    have hshift : UniformContinuous (fun z : Eu n × Eu n => (z.1, p + z.2)) :=
      uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
    have hcomp : UniformContinuousOn (fun z : Eu n × Eu n => H z.1 (p + z.2))
        (Set.univ ×ˢ Metric.ball (0 : Eu n) R) := by
      refine (hH.uniformContinuousOn_ball (R + ‖p‖)).comp hshift.uniformContinuousOn ?_
      rintro ⟨y, q⟩ ⟨-, hq⟩
      refine ⟨trivial, ?_⟩
      rw [mem_ball_zero_iff] at hq ⊢
      have := norm_add_le p q
      simp only at hq ⊢
      linarith
    have haff : UniformContinuous (fun t : ℝ => t / lam) :=
      (LipschitzWith.of_dist_le_mul (K := (lam⁻¹).toNNReal) fun a b => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hlam.le)]
        have : a / lam - b / lam = (a - b) * lam⁻¹ := by ring
        rw [this, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
        exact le_of_eq (mul_comm _ _)).uniformContinuous
    exact haff.comp_uniformContinuousOn hcomp
  refine staticViscosity_comparison_of_lipschitz_right (H := fun y q => H y (p + q) / lam)
    hG_uc hu_bdd hu_cont hv_bdd hv_lip ?_ ?_
  · intro y _ q hq
    exact (mul_add_le_zero_iff hlam _ _).mp (hu y trivial q hq)
  · intro y _ q hq
    exact (zero_le_mul_add_iff hlam _ _).mp (hv y trivial q hq)

/-- A bounded continuous subsolution of the discounted problem is Lipschitz, by coercivity. -/
lemma lipschitz_of_discounted_subsolution {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) {lam : ℝ} (hlam : 0 < lam)
    {w : Eu n → ℝ} (hw : Continuous w) (hb : Bornology.IsBounded (Set.range w))
    (hsub : IsStaticViscositySubsolution Set.univ (fun y r q => lam * r + H y (p + q)) w) :
    ∃ K : ℝ≥0, LipschitzWith K w := by
  obtain ⟨B, hB⟩ := hb.subset_closedBall (0 : ℝ)
  obtain ⟨R, hR⟩ := hH.coercive (lam * B + 1)
  refine ⟨(R + ‖p‖).toNNReal, AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le
    hw fun y q hq => ?_⟩
  have h1 : lam * w y + H y (p + q) ≤ 0 := hsub.le_zero trivial hq
  have hy := hB ⟨y, rfl⟩
  simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy
  have h2 : -(lam * B) ≤ lam * w y := by nlinarith [abs_le.mp hy]
  have h3 : ‖p + q‖ < R := by
    by_contra hnot
    have := hR y (p + q) (not_lt.mp hnot)
    linarith
  have h4 : ‖q‖ ≤ ‖p + q‖ + ‖p‖ := by
    have := norm_sub_le (p + q) p
    simpa using this
  exact h4.trans ((by linarith : ‖p + q‖ + ‖p‖ ≤ R + ‖p‖).trans (Real.le_coe_toNNReal _))

end PDEBase.HamiltonJacobi
