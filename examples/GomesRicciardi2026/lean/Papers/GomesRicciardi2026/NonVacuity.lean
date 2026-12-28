/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesRicciardi2026.Spec.Definitions
import Papers.GomesRicciardi2026.MainTheorems

/-!
# The hypotheses of the rectangular theorem can all hold

The paper's example of data satisfying its assumptions (`final_version.tex` 770–774) has two
errors, recorded in the misprint list and the paper's record: the coupling it gives grows like
`m^q` rather than `m^{q-1}`, and its Hamiltonian is not differentiable at `p = 0` when
`1 < r ≤ 2`. The owner decided on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 21) that
the project proves a corrected instance instead, so that the main theorems are not vacuous.

The instance is one-dimensional: the box `(0,1)`, `T = 1`, `H(x,p) = p²` with `H_p = 2p`,
`f(t,x,m) = m`, `m₀ = 1`, `j = 1`, `u_T = 0`, `q = r = 2` and the constants `C = C_d = 1`. It
satisfies `Hypothesis`, `HypothesisPositive`, `HypothesisEven`, `HypothesisHolder` and
`HypothesisUniqueness` together (`hypotheses_satisfiable`), and the existence theorem then gives a
weak solution for it (`exists_weak_solution_example`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace GomesRicciardiChallenge

namespace NonVacuity

/-- The lower corner `0` of the box `(0,1)`. -/
def lo : Point 1 := fun _ => 0

/-- The upper corner `1` of the box `(0,1)`. -/
def hi : Point 1 := fun _ => 1

/-- The Hamiltonian `H(x,p) = p²`. -/
def ham (_x p : Point 1) : ℝ := p 0 * p 0

/-- Its gradient in `p`, `H_p(x,p) = 2p`. -/
def hamGrad (_x p : Point 1) : Point 1 := fun _ => 2 * p 0

/-- The coupling `f(t,x,m) = m`. -/
def coupling (_t : ℝ) (_x : Point 1) (m : ℝ) : ℝ := m

/-- In dimension one the Euclidean norm is the absolute value. -/
theorem vnorm_eq_abs (p : Point 1) : vnorm p = |p 0| := by
  unfold vnorm
  rw [show dotProduct p p = p 0 * p 0 by simp [dotProduct]]
  exact Real.sqrt_mul_self_eq_abs _

theorem ham_strictConvex (x : Point 1) : StrictConvexOn ℝ univ (ham x) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ p' _ hne s t hs ht hst
  have h0 : p 0 ≠ p' 0 := by
    intro h
    apply hne
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact h
  have hsq : 0 < (p 0 - p' 0) ^ 2 := by
    have : p 0 - p' 0 ≠ 0 := sub_ne_zero.mpr h0
    positivity
  have key : s * (p 0 * p 0) + t * (p' 0 * p' 0) - (s * p 0 + t * p' 0) * (s * p 0 + t * p' 0)
      = s * t * (p 0 - p' 0) ^ 2 := by
    have ht' : t = 1 - s := by linarith
    subst ht'
    ring
  have hpos : 0 < s * t * (p 0 - p' 0) ^ 2 := mul_pos (mul_pos hs ht) hsq
  simp only [ham, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

theorem ham_hasFDerivAt (x p : Point 1) :
    HasFDerivAt (ham x) (dotFunctional (hamGrad x p)) p := by
  have h1 : HasFDerivAt (fun y : Point 1 => y 0)
      (ContinuousLinearMap.proj 0 : Point 1 →L[ℝ] ℝ) p := hasFDerivAt_apply 0 p
  refine (h1.mul h1).congr_fderiv ?_
  ext v
  simp [dotFunctional, hamGrad]
  ring

/-- The data satisfy the standing assumptions `hp`. -/
theorem hypothesis :
    Hypothesis lo hi 1 ham hamGrad coupling (fun _ => 1) (fun _ => 1) (fun _ => 0) 2 2 1 where
  dim_pos := by norm_num
  time_pos := by norm_num
  box_nondeg := fun _ => by norm_num [lo, hi]
  q_gt := by norm_num
  r_gt := by norm_num
  C_pos := by norm_num
  m0_continuous := continuousOn_const
  m0_nonneg := fun _ _ => zero_le_one
  uT_c1 := contDiffOn_const
  j_continuous := continuousOn_const
  j_nonneg := fun _ _ => zero_le_one
  H_continuous := by
    have : Continuous fun xp : Point 1 × Point 1 => xp.2 0 * xp.2 0 := by fun_prop
    exact this.continuousOn
  H_strictConvex := fun x _ => ham_strictConvex x
  H_deriv := fun x _ p => ham_hasFDerivAt x p
  H_growth := by
    intro x _ p
    rw [vnorm_eq_abs, Real.rpow_two, sq_abs, inv_one, one_mul, one_mul]
    simp only [ham]
    constructor <;> nlinarith [sq_nonneg (p 0)]
  f_continuous := by
    have : Continuous fun s : ℝ × Point 1 × ℝ => s.2.2 := by fun_prop
    exact this.continuousOn
  f_strictMono := by
    intro t _ x _ a _ b _ h
    exact h
  f_growth := by
    intro t _ x _ m _
    simp only [coupling]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    constructor <;> norm_num
  f_vacuum := fun _ _ _ _ => tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto _)

/-- The data satisfy Assumption `hp3`. -/
theorem hypothesisPositive : HypothesisPositive lo hi 1 (fun _ => 1) (fun _ => 1) 1 where
  C_pos := by norm_num
  m0_bounds := fun _ _ => ⟨by norm_num, le_rfl⟩
  j_bounds := fun _ _ => ⟨by norm_num, le_rfl⟩

/-- `H` is even in the momentum. -/
theorem hypothesisEven : HypothesisEven lo hi ham := by
  intro x _ i p
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [ham]

/-- `H` does not depend on `x`, and `N (q - 1) = 1 < 2 = r`. -/
theorem hypothesisHolder : HypothesisHolder lo hi ham 2 2 := by
  refine ⟨⟨1 / 2, 1, 0, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩, by norm_num⟩
  intro x _ y _ ξ
  simp [ham]

/-- `N q / (N q + q - N) = 2/3 < 2 = r`. -/
theorem hypothesisUniqueness : HypothesisUniqueness 1 2 2 := by
  unfold HypothesisUniqueness
  norm_num

/-- The hypotheses of `thm_mainalt_existence` and `thm_mainalt_uniqueness` can all hold at once. -/
theorem hypotheses_satisfiable :
    ∃ (a b : Point 1) (T : ℝ) (H : Point 1 → Point 1 → ℝ) (Hp : Point 1 → Point 1 → Point 1)
      (f : ℝ → Point 1 → ℝ → ℝ) (m0 : Point 1 → ℝ) (j : SpaceTime 1 → ℝ) (uT : Point 1 → ℝ)
      (q r C Cd : ℝ),
      Hypothesis a b T H Hp f m0 j uT q r C ∧ HypothesisPositive a b T m0 j Cd ∧
        HypothesisEven a b H ∧ HypothesisHolder a b H q r ∧ HypothesisUniqueness 1 q r :=
  ⟨lo, hi, 1, ham, hamGrad, coupling, fun _ => 1, fun _ => 1, fun _ => 0, 2, 2, 1, 1,
    hypothesis, hypothesisPositive, hypothesisEven, hypothesisHolder, hypothesisUniqueness⟩

/-- The existence theorem applies to this instance: it has a weak solution. -/
theorem exists_weak_solution_example :
    ∃ (u m : SpaceTime 1 → ℝ) (g : SpaceTime 1 → Point 1) (τ : SignedMeasure (SpaceTime 1))
      (u0 uEnd : Point 1 → ℝ) (uLat : SpaceTime 1 → ℝ),
      IsWeakSolution lo hi 1 ham hamGrad coupling (fun _ => 1) (fun _ => 1) (fun _ => 0) 2 2
        u m g τ u0 uEnd uLat :=
  thm_mainalt_existence lo hi 1 ham hamGrad coupling (fun _ => 1) (fun _ => 1) (fun _ => 0) 2 2
    1 1 hypothesis hypothesisPositive hypothesisEven hypothesisHolder hypothesisUniqueness

end NonVacuity

end GomesRicciardiChallenge

end
