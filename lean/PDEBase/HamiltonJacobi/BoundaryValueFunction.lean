/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Finite discounted actions on a bounded domain

Preparatory results for Tran, Theorem E.3 (`appendix-boundary-value.tex`, lines 133–148).
The admissible cost set is exactly the finite-action class in the representation challenge.
Constant paths show nonemptiness; a uniform Fenchel lower bound makes its infimum genuine.
Compactness localizes the existing whole-space Legendre bounds without imposing assumptions
on the Hamiltonian outside the domain. These results do not assert continuity or the
viscosity properties of the value function.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory AnalysisBase.Convex
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Uniform superlinearity on a set implies superlinearity at each of its points. -/
theorem boundary_hamiltonian_superlinear {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U) : Superlinear (H x) := by
  rw [Superlinear, Filter.tendsto_atTop]
  intro K
  obtain ⟨R, hR⟩ := hH_sup K
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (max R 1)] with r hr p hp
  subst hp
  have hpos : 0 < ‖p‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
  rw [le_div_iff₀ hpos]
  exact hR x hx p ((le_max_left R 1).trans hr)

/-- The Fenchel inequality at a point of the closed domain, with finiteness justified by
convexity and superlinearity rather than by the totalized real supremum. -/
theorem boundary_inner_sub_le_lagrangian {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U)
    (p v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ p v - H x p ≤ lagrangianOfHamiltonian H x v := by
  have hle : ((inner ℝ p v - H x p : ℝ) : EReal) ≤
      conjugate (fun q => (H x q : EReal)) (innerSL ℝ v) := by
    unfold conjugate
    simpa only [innerSL_apply_apply, real_inner_comm, ← EReal.coe_sub] using
      (le_iSup (fun q => ((innerSL ℝ v) q : EReal) - (H x q : EReal)) p)
  rw [conjugate_coe_toReal_of_superlinear (hH_conv x hx)
    (boundary_hamiltonian_superlinear hH_sup hx) v] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- Continuity on the closed domain gives a uniform bound on every bounded momentum ball. -/
theorem boundary_hamiltonian_bounded_on_ball {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ)) (R : ℝ) :
    ∃ M : ℝ, ∀ x ∈ closure U, ∀ p, ‖p‖ ≤ R → |H x p| ≤ M := by
  have hcompact := hU_bdd.isCompact_closure.prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn
    (hH.mono (fun z hz => ⟨hz.1, mem_univ z.2⟩))
  refine ⟨M, fun x hx p hp => ?_⟩
  simpa only [Real.norm_eq_abs] using
    hM (x, p) ⟨hx, by simpa only [Metric.mem_closedBall, dist_zero_right] using hp⟩

/-- The Legendre transform is uniformly bounded on bounded velocity balls over the closed
domain. The proof reuses the whole-space theorem by extending the spatial parameter with
a fixed point of the domain; this extension need not be continuous. -/
theorem boundary_lagrangian_bounded_on_ball {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, ∀ x ∈ closure U, ∀ v, ‖v‖ < R →
      |lagrangianOfHamiltonian H x v| ≤ M := by
  classical
  obtain ⟨x₀, hx₀⟩ := hU_ne
  let e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => if x ∈ closure U then x else x₀
  have he : ∀ x, e x ∈ closure U := by
    intro x
    by_cases hx : x ∈ closure U
    · simp [e, hx]
    · simpa [e, hx] using subset_closure hx₀
  let H' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x p => H (e x) p
  have hH'_bdd : ∀ S > 0, ∃ M, ∀ x p, ‖p‖ < S → |H' x p| ≤ M := by
    intro S _
    obtain ⟨M, hM⟩ := boundary_hamiltonian_bounded_on_ball hU_bdd hH S
    exact ⟨M, fun x p hp => hM (e x) (he x) p hp.le⟩
  have hH'_conv : ∀ x, ConvexOn ℝ univ (H' x) := fun x => hH_conv (e x) (he x)
  have hH'_sup : ∀ K : ℝ, ∃ S : ℝ, ∀ x p, S ≤ ‖p‖ → K * ‖p‖ ≤ H' x p := by
    intro K
    obtain ⟨S, hS⟩ := hH_sup K
    exact ⟨S, fun x p hp => hS (e x) (he x) p hp⟩
  obtain ⟨M, hM⟩ := lagrangianOfHamiltonian_bounded_on_ball
    hH'_bdd hH'_conv hH'_sup hR
  refine ⟨M, fun x hx v hv => ?_⟩
  have h := hM x v hv
  change |lagrangianOfHamiltonian H (e x) v| ≤ M at h
  simpa [e, hx] using h

/-- A constant lower bound for the Lagrangian on all velocities over the closed domain. -/
theorem boundary_lagrangian_lower_bound {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ m : ℝ, ∀ x ∈ closure U, ∀ v, m ≤ lagrangianOfHamiltonian H x v := by
  obtain ⟨M, hM⟩ := boundary_hamiltonian_bounded_on_ball hU_bdd hH 0
  refine ⟨-M, fun x hx v => ?_⟩
  have hzero := boundary_inner_sub_le_lagrangian hH_conv hH_sup hx 0 v
  have hH0 := (abs_le.mp (hM x hx 0 (by simp))).2
  simp only [inner_zero_left, zero_sub] at hzero
  exact (neg_le_neg hH0).trans hzero

/-- The finite discounted actions in the state-constraint representation formula. Paths
are locally absolutely continuous and remain in the closed domain for nonnegative time. -/
def boundaryDiscountedCosts {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {A | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧
    (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
    (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
    IntegrableOn (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
      (Ici 0) ∧
    A = ∫ s in Ici (0 : ℝ),
      Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)}

/-- The value of the finite-action state-constraint problem. Its nonempty, bounded-below
cost set is established below under the hypotheses of the representation challenge. -/
def boundaryDiscountedValue {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := sInf (boundaryDiscountedCosts U H x)

/-- A constant running cost is integrable after multiplication by the unit discount. -/
theorem boundary_integrableOn_exp_neg_mul (c : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * c) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [IntegrableOn, neg_one_mul] using
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mul_const c

/-- The discounted integral of a constant running cost is that constant. -/
theorem boundary_integral_exp_neg_mul (c : ℝ) :
    (∫ s in Ici (0 : ℝ), Real.exp (-s) * c) = c := by
  rw [integral_mul_const, integral_Ici_eq_integral_Ioi]
  have h := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  simpa only [neg_one_mul, mul_zero, Real.exp_zero, neg_div, div_neg, div_one,
    neg_neg, one_mul] using congrArg (fun a : ℝ => a * c) h

/-- The constant path has finite action `L(x,0)` and belongs to the exact challenge class. -/
theorem boundary_lagrangian_zero_mem_costs {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U) :
    lagrangianOfHamiltonian H x 0 ∈ boundaryDiscountedCosts U H x := by
  refine ⟨fun _ => x, rfl, fun _ _ => hx, fun T _ => ?_, ?_, ?_⟩
  · exact (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval
  · simpa only [deriv_const, neg_zero] using
      boundary_integrableOn_exp_neg_mul (lagrangianOfHamiltonian H x 0)
  · simpa only [deriv_const, neg_zero] using
      (boundary_integral_exp_neg_mul (lagrangianOfHamiltonian H x 0)).symm

/-- The state-constraint cost set is nonempty at every point of the closed domain. -/
theorem boundaryDiscountedCosts_nonempty {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U) :
    (boundaryDiscountedCosts U H x).Nonempty :=
  ⟨_, boundary_lagrangian_zero_mem_costs H hx⟩

/-- A lower bound for the running Lagrangian is also a lower bound for every finite action. -/
theorem boundaryDiscountedCosts_lower_bound {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {m : ℝ} (hm : ∀ x ∈ closure U, ∀ v, m ≤ lagrangianOfHamiltonian H x v)
    (x : EuclideanSpace ℝ (Fin n)) : m ∈ lowerBounds (boundaryDiscountedCosts U H x) := by
  rintro A ⟨γ, _, hγU, _, hγint, rfl⟩
  rw [← boundary_integral_exp_neg_mul m]
  refine setIntegral_mono_on (boundary_integrableOn_exp_neg_mul m) hγint
    measurableSet_Ici fun s hs => ?_
  exact mul_le_mul_of_nonneg_left (hm (γ s) (hγU s hs) (-deriv γ s))
    (Real.exp_pos _).le

/-- Under the challenge's Hamiltonian hypotheses the finite-action set is bounded below. -/
theorem boundaryDiscountedCosts_bddBelow {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow (boundaryDiscountedCosts U H x) := by
  obtain ⟨m, hm⟩ := boundary_lagrangian_lower_bound hU_bdd hH hH_conv hH_sup
  exact ⟨m, boundaryDiscountedCosts_lower_bound hm x⟩

/-- The value is a genuine greatest lower bound whenever the cost set is bounded below. -/
theorem boundaryDiscountedValue_isGLB {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U)
    (hbdd : BddBelow (boundaryDiscountedCosts U H x)) :
    IsGLB (boundaryDiscountedCosts U H x) (boundaryDiscountedValue U H x) :=
  isGLB_csInf (boundaryDiscountedCosts_nonempty H hx) hbdd

/-- Constant paths give the upper bound by `L(x,0)`. -/
theorem boundaryDiscountedValue_le_lagrangian_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U)
    (hbdd : BddBelow (boundaryDiscountedCosts U H x)) :
    boundaryDiscountedValue U H x ≤ lagrangianOfHamiltonian H x 0 :=
  csInf_le hbdd (boundary_lagrangian_zero_mem_costs H hx)

/-- Finite admissible actions can be chosen arbitrarily close above the value. -/
theorem boundaryDiscountedValue_exists_cost_lt {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U)
    (hbdd : BddBelow (boundaryDiscountedCosts U H x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ boundaryDiscountedCosts U H x,
      boundaryDiscountedValue U H x ≤ A ∧ A < boundaryDiscountedValue U H x + ε := by
  obtain ⟨A, hA, hlt⟩ := exists_lt_of_csInf_lt
    (boundaryDiscountedCosts_nonempty H hx)
    (show sInf (boundaryDiscountedCosts U H x) < boundaryDiscountedValue U H x + ε from
      lt_add_of_pos_right _ hε)
  exact ⟨A, hA, csInf_le hbdd hA, hlt⟩

/-- The finite-action value is uniformly bounded on the closed domain. -/
theorem boundaryDiscountedValue_bounded {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ C : ℝ, ∀ x ∈ closure U, |boundaryDiscountedValue U H x| ≤ C := by
  obtain ⟨m, hm⟩ := boundary_lagrangian_lower_bound hU_bdd hH hH_conv hH_sup
  obtain ⟨M, hM⟩ := boundary_lagrangian_bounded_on_ball hU_ne hU_bdd hH hH_conv hH_sup
    (R := 1) zero_lt_one
  refine ⟨max (-m) M, fun x hx => ?_⟩
  have hbdd := boundaryDiscountedCosts_bddBelow hU_bdd hH hH_conv hH_sup x
  have hlo : m ≤ boundaryDiscountedValue U H x :=
    (boundaryDiscountedValue_isGLB hx hbdd).2 (boundaryDiscountedCosts_lower_bound hm x)
  have hup := (boundaryDiscountedValue_le_lagrangian_zero hx hbdd).trans
    (abs_le.mp (hM x hx 0 (by simp))).2
  rw [abs_le]
  exact ⟨by linarith [le_max_left (-m) M], hup.trans (le_max_right (-m) M)⟩

/-- Maximizing momenta for bounded velocities can be chosen in one fixed ball, uniformly
over the closed domain. This is the compact-domain form of the cutoff used in Lemma 2.20
of Tran (`chapter2-HJ.tex`, lines 711–740). -/
theorem boundary_lagrangian_maximizer_on_ball {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) (R : ℝ) :
    ∃ S > 0, ∀ x ∈ closure U, ∀ v, ‖v‖ < R →
      ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S,
        lagrangianOfHamiltonian H x v = inner ℝ p v - H x p := by
  obtain ⟨M, hM⟩ := boundary_hamiltonian_bounded_on_ball hU_bdd hH 0
  obtain ⟨S₀, hS₀⟩ := hH_sup (R + 1)
  let S : ℝ := max S₀ (max 1 (M + 1)) + 1
  have hS : 0 < S := by
    have := (le_max_left 1 (M + 1)).trans (le_max_right S₀ (max 1 (M + 1)))
    dsimp [S]
    linarith
  refine ⟨S, hS, fun x hx v hv => ?_⟩
  have hs := boundary_hamiltonian_superlinear hH_sup hx
  obtain ⟨p, hp⟩ := exists_conjugate_maximizer (hH_conv x hx) hs v
  have hp' : ∀ q, inner ℝ q v - H x q ≤ inner ℝ p v - H x p := by
    intro q
    simpa only [real_inner_comm] using hp q
  have hp_mem : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S := by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hge
    push Not at hge
    have hS₀p : S₀ ≤ ‖p‖ := by
      have := le_max_left S₀ (max 1 (M + 1))
      dsimp [S] at hge
      linarith
    have hMp : M + 1 < ‖p‖ := by
      have := (le_max_right 1 (M + 1)).trans (le_max_right S₀ (max 1 (M + 1)))
      dsimp [S] at hge
      linarith
    have hHp := hS₀ x hx p hS₀p
    have hinner := real_inner_le_norm p v
    have hmul := mul_le_mul_of_nonneg_left hv.le (norm_nonneg p)
    have hmax := hp' 0
    have hH0 := (abs_le.mp (hM x hx 0 (by simp))).2
    simp only [inner_zero_left, zero_sub] at hmax
    nlinarith
  refine ⟨p, hp_mem, ?_⟩
  rw [lagrangianOfHamiltonian_eq_iSup (hH_conv x hx) hs v]
  apply le_antisymm (ciSup_le hp')
  have hbdd : BddAbove (range fun q : EuclideanSpace ℝ (Fin n) => inner ℝ q v - H x q) :=
    ⟨inner ℝ p v - H x p, by rintro _ ⟨q, rfl⟩; exact hp' q⟩
  exact le_ciSup hbdd p

/-- The Lagrangian is uniformly continuous on each bounded velocity ball over the closed
domain. Only continuity of `H` on that domain is used; no regular extension is assumed. -/
theorem boundary_lagrangian_uniformContinuousOn_ball {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) (R : ℝ) :
    UniformContinuousOn (Function.uncurry (lagrangianOfHamiltonian H))
      (closure U ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  obtain ⟨S, hS, hmax⟩ :=
    boundary_lagrangian_maximizer_on_ball hU_bdd hH hH_conv hH_sup R
  have hcompact := hU_bdd.isCompact_closure.prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) S)
  have huc := hcompact.uniformContinuousOn_of_continuous
    (hH.mono (fun z hz => ⟨hz.1, mem_univ z.2⟩))
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / (2 * S)), lt_min hδ (by positivity), ?_⟩
  rintro ⟨x, v⟩ ⟨hx, hv⟩ ⟨y, w⟩ ⟨hy, hw⟩ hxy
  have hv' : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hw' : ‖w‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hdx : dist x y < δ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hxy (min_le_left _ _))
  have hdv : ‖v - w‖ < ε / (2 * S) := by
    have : dist v w < ε / (2 * S) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hxy (min_le_right _ _))
    rwa [dist_eq_norm] at this
  have hstep : ∀ a ∈ closure U, ∀ b ∈ closure U,
      ∀ c d : EuclideanSpace ℝ (Fin n), ‖c‖ < R → dist a b < δ →
        ‖c - d‖ < ε / (2 * S) →
        lagrangianOfHamiltonian H a c - lagrangianOfHamiltonian H b d < ε := by
    intro a ha b hb c d hc hab hcd
    obtain ⟨p, hp, hpeq⟩ := hmax a ha c hc
    have hp' : ‖p‖ < S := by simpa only [Metric.mem_ball, dist_zero_right] using hp
    have hfenchel := boundary_inner_sub_le_lagrangian hH_conv hH_sup hb p d
    have hHdiff : |H a p - H b p| < ε / 2 := by
      have hpair : dist (a, p) (b, p) < δ := by
        simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hab
      have hpclosed : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) S :=
        Metric.ball_subset_closedBall hp
      simpa only [Real.dist_eq] using
        hdist (a, p) ⟨ha, hpclosed⟩ (b, p) ⟨hb, hpclosed⟩ hpair
    have hinner : inner ℝ p (c - d) < ε / 2 := by
      have hcs := real_inner_le_norm p (c - d)
      have h₁ := mul_le_mul_of_nonneg_right hp'.le (norm_nonneg (c - d))
      have h₂ := mul_lt_mul_of_pos_left hcd hS
      have h₃ : S * (ε / (2 * S)) = ε / 2 := by field_simp [hS.ne']
      linarith
    have hsub : inner ℝ p (c - d) = inner ℝ p c - inner ℝ p d := inner_sub_right p c d
    have hHlow := (abs_lt.mp hHdiff).1
    linarith
  have h₁ := hstep x hx y hy v w hv' hdx hdv
  have h₂ := hstep y hy x hx w v hw' (by rwa [dist_comm]) (by rwa [norm_sub_rev])
  rw [Real.dist_eq]
  dsimp only [Function.uncurry]
  exact abs_lt.mpr ⟨by linarith, h₁⟩

end PDEBase.HamiltonJacobi

end
