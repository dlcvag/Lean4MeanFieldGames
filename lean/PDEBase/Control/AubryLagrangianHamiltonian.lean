/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.PeriodicActionCompactness
import PDEBase.Control.MinimizerRegularity
import PDEBase.Control.EulerLagrangeHamiltonian
import PDEBase.HamiltonJacobi.ActionInequality
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.AubrySet

/-!
# The Hamiltonian of a periodic Tonelli Lagrangian satisfies the standing hypotheses of Chapter 2

Helper file for `PDEBase.Control.AubryLagrangian`. For a periodic Tonelli Lagrangian `L`
(`IsPeriodicTonelli L θ`) the Hamiltonian `H = hamOfTonelli L` is continuous, `ℤⁿ`-periodic in
`x` and coercive (`IsPeriodicCoerciveHamiltonian`), convex and uniformly superlinear in `p`, and
the Legendre transform of `H` in `p` is `L` again. So the library's results on Lipschitz periodic
subsolutions, in particular the action inequality along Lipschitz curves
(`PDEBase.HamiltonJacobi.action_inequality_of_isStaticViscositySubsolution`), apply to `H`, with
Lagrangian `L`. This file collects those facts and the form of the action inequality used in
Chapter 7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*.

## Main declarations

* `PDEBase.Control.inner_sub_le_hamOfTonelli`: the Fenchel inequality `⟪p, w⟫ - L(y, w) ≤ H(y, p)`.
* `PDEBase.Control.isPeriodicCoerciveHamiltonian_hamOfTonelli`.
* `PDEBase.Control.lagrangianOfHamiltonian_hamOfTonelli`: `lagrangianOfHamiltonian H = L`.
* `PDEBase.Control.action_inequality_Icc`: `u(γ(b)) - u(γ(a)) ≤ ∫ₐᵇ (L(γ, γ') + c)` for a
  periodic Lipschitz subsolution `u` of `H(x, Du) = c` and a `C¹` curve `γ`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- The pairing of the velocity gradient with `w` is the derivative of `L y` at `v` in the
direction `w`. -/
lemma inner_DvL (L : Euc n → Euc n → ℝ) (y v w : Euc n) :
    inner ℝ (DvL L y v) w = fderiv ℝ (L y) v w :=
  inner_gradL L y v w

/-- **Fenchel's inequality** `⟪p, w⟫ - L(y, w) ≤ H(y, p)` for the Hamiltonian of a periodic
Tonelli Lagrangian, from the convexity of `L(y, ·)`. -/
lemma inner_sub_le_hamOfTonelli (hL : IsPeriodicTonelli L θ) (y p w : Euc n) :
    inner ℝ p w - L y w ≤ hamOfTonelli L y p := by
  have h := hL.tangent_le y w (velOfMom L y p)
  have hp : fderiv ℝ (L y) (velOfMom L y p) = fun z => inner ℝ p z := by
    ext z
    rw [← inner_DvL, DvL_velOfMom' hL]
  have h2 : fderiv ℝ (L y) (velOfMom L y p) (w - velOfMom L y p) =
      inner ℝ p (w - velOfMom L y p) := by rw [hp]
  rw [h2] at h
  unfold hamOfTonelli
  have := inner_sub_right (𝕜 := ℝ) p w (velOfMom L y p)
  linarith

/-- The Hamiltonian of a periodic Tonelli Lagrangian is continuous. -/
lemma continuous_hamOfTonelli (hL : IsPeriodicTonelli L θ) :
    Continuous (Function.uncurry (hamOfTonelli L)) := by
  have hv : Continuous (Function.uncurry (velOfMom L)) := (contDiff_velOfMom hL).continuous
  have hLc : Continuous (Function.uncurry L) := hL.continuous_L
  unfold hamOfTonelli
  have h1 : Continuous fun z : Euc n × Euc n => (z.1, velOfMom L z.1 z.2) :=
    continuous_fst.prodMk hv
  have h2 : Continuous fun z : Euc n × Euc n => L z.1 (velOfMom L z.1 z.2) :=
    hLc.comp h1
  have h3 : Continuous fun z : Euc n × Euc n => inner ℝ z.2 (velOfMom L z.1 z.2) :=
    continuous_snd.inner hv
  exact h3.sub h2

/-- The Hamiltonian of a periodic Tonelli Lagrangian is `ℤⁿ`-periodic in `x`. -/
lemma hamOfTonelli_periodic (hL : IsPeriodicTonelli L θ) (k : Fin n → ℤ) (y p : Euc n) :
    hamOfTonelli L (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = hamOfTonelli L y p := by
  unfold hamOfTonelli
  have h1 := velOfMom_periodic hL k y p
  have h2 : L (y + WithLp.toLp 2 (fun i => (k i : ℝ))) (velOfMom L y p) =
      L y (velOfMom L y p) := hL.periodic (velOfMom L y p) k y
  simp only [latVec] at h1
  rw [h1, h2]

/-- A bound of the Lagrangian on a ball of velocities, uniform in the position. -/
lemma exists_bound_L_ball (hL : IsPeriodicTonelli L θ) (R : ℝ) :
    ∃ M : ℝ, ∀ y v : Euc n, ‖v‖ ≤ R → L y v ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_periodic_prod (f := fun z : Euc n × Euc n => L z.1 z.2)
    hL.continuous_L (fun k y v => hL.periodic v k y) R
  exact ⟨M, fun y v hv => (le_abs_self _).trans (hM y v hv)⟩

/-- **Superlinearity** of `H = hamOfTonelli L`, uniform in `x`. -/
lemma hamOfTonelli_superlinear (hL : IsPeriodicTonelli L θ) (K : ℝ) :
    ∃ R : ℝ, ∀ y p : Euc n, R ≤ ‖p‖ → K * ‖p‖ ≤ hamOfTonelli L y p := by
  obtain ⟨M, hM⟩ := exists_bound_L_ball hL (|K| + 1)
  refine ⟨max M 1, fun y p hp => ?_⟩
  have hp1 : 1 ≤ ‖p‖ := (le_max_right _ _).trans hp
  have hp0 : 0 < ‖p‖ := lt_of_lt_of_le one_pos hp1
  set w : Euc n := ((|K| + 1) / ‖p‖) • p with hw
  have hwn : ‖w‖ = |K| + 1 := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have h1 := inner_sub_le_hamOfTonelli hL y p w
  have h2 : inner ℝ p w = (|K| + 1) * ‖p‖ := by
    rw [hw, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h3 := hM y w hwn.le
  have h4 : M ≤ ‖p‖ := (le_max_left _ _).trans hp
  nlinarith [le_abs_self K, abs_nonneg K]

/-- `H = hamOfTonelli L` is convex in `p`. -/
lemma convexOn_hamOfTonelli (hL : IsPeriodicTonelli L θ) (y : Euc n) :
    ConvexOn ℝ Set.univ (hamOfTonelli L y) := by
  refine ⟨convex_univ, fun p _ q _ s t hs ht hst => ?_⟩
  set r : Euc n := s • p + t • q with hr
  have hH : hamOfTonelli L y r =
      inner ℝ r (velOfMom L y r) - L y (velOfMom L y r) := rfl
  have h1 := inner_sub_le_hamOfTonelli hL y p (velOfMom L y r)
  have h2 := inner_sub_le_hamOfTonelli hL y q (velOfMom L y r)
  have h3 : inner ℝ r (velOfMom L y r) = s * inner ℝ p (velOfMom L y r) +
      t * inner ℝ q (velOfMom L y r) := by
    rw [hr, inner_add_left, inner_smul_left, inner_smul_left]; simp
  rw [smul_eq_mul, smul_eq_mul]
  have h4 : L y (velOfMom L y r) = (s + t) * L y (velOfMom L y r) := by rw [hst]; ring
  rw [hH, h3, h4]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

/-- The Hamiltonian of a periodic Tonelli Lagrangian is periodic and coercive. -/
theorem isPeriodicCoerciveHamiltonian_hamOfTonelli (hL : IsPeriodicTonelli L θ) :
    IsPeriodicCoerciveHamiltonian (hamOfTonelli L) where
  continuous := continuous_hamOfTonelli hL
  periodic := hamOfTonelli_periodic hL
  coercive M := by
    obtain ⟨P, _, hP⟩ := exists_bound_of_energy_le hL M
    refine ⟨P + 1, fun y p hp => ?_⟩
    by_contra h
    have := hP y p (not_le.mp h).le
    linarith

/-- `H = hamOfTonelli L` is bounded on `ℝⁿ × B(0, R)`. -/
lemma hamOfTonelli_bdd (hL : IsPeriodicTonelli L θ) :
    ∀ R > 0, ∃ M, ∀ x q : Euc n, ‖q‖ < R → |hamOfTonelli L x q| ≤ M := by
  intro R _
  obtain ⟨M, hM⟩ := exists_bound_periodic_prod
    (f := fun z : Euc n × Euc n => hamOfTonelli L z.1 z.2)
    (continuous_hamOfTonelli hL) (fun k y p => hamOfTonelli_periodic hL k y p) R
  exact ⟨M, fun x q hq => by simpa using hM x q hq.le⟩

lemma superlinear_hamOfTonelli (hL : IsPeriodicTonelli L θ) (x : Euc n) :
    Superlinear (hamOfTonelli L x) := by
  rw [Superlinear, Filter.tendsto_atTop]
  intro K
  obtain ⟨R, hR⟩ := hamOfTonelli_superlinear hL K
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (max R 1)] with r hr p hp
  subst hp
  have h1 : R ≤ ‖p‖ := (le_max_left R 1).trans hr
  have hpos : 0 < ‖p‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
  rw [le_div_iff₀ hpos]
  exact hR x p h1

/-- **The Legendre transform of `H = hamOfTonelli L` is `L`**: `lagrangianOfHamiltonian H = L`. -/
theorem lagrangianOfHamiltonian_hamOfTonelli (hL : IsPeriodicTonelli L θ) :
    lagrangianOfHamiltonian (hamOfTonelli L) = L := by
  funext x v
  rw [lagrangianOfHamiltonian_eq_iSup (convexOn_hamOfTonelli hL x) (superlinear_hamOfTonelli hL x)]
  apply le_antisymm
  · refine ciSup_le fun p => ?_
    have := inner_sub_le_hamOfTonelli hL x p v
    linarith
  · have hbdd : BddAbove (Set.range fun p : Euc n => inner ℝ p v - hamOfTonelli L x p) :=
      ⟨L x v, by
        rintro _ ⟨p, rfl⟩
        have := inner_sub_le_hamOfTonelli hL x p v
        linarith⟩
    refine le_trans ?_ (le_ciSup hbdd (DvL L x v))
    have h1 : hamOfTonelli L x (DvL L x v) = inner ℝ (DvL L x v) v - L x v := by
      unfold hamOfTonelli
      rw [velOfMom_DvL' hL]
    rw [h1]
    linarith

/-- **The action inequality along a `C¹` curve** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Lemma 6.14 with Remark 6.15, `chapter-convextorus.tex`, lines 741–790, for
`H = hamOfTonelli L` and `p = 0`): if `u` is a Lipschitz periodic subsolution of `H(x, Du) = c` and
`γ` is `C¹` on `[a, b]`, then `u(γ(b)) - u(γ(a)) ≤ ∫ₐᵇ (L(γ, γ') + c)`. -/
theorem action_inequality_Icc (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → Euc n} (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    u (γ b) - u (γ a) ≤ ∫ s in a..b, (L (γ s) (derivWithin γ (Set.Icc a b) s) + c) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨⟨K, hK⟩, _, hsub⟩ := hu
  set η : ℝ → Euc n := fun s => γ (s + b) with hη
  have hmaps : Set.MapsTo (fun s : ℝ => s + b) (Set.Icc (-(b - a)) 0) (Set.Icc a b) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hηC : ContDiffOn ℝ 1 η (Set.Icc (-(b - a)) 0) :=
    hγ.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  obtain ⟨M, hM⟩ := hηC.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hT : 0 < b - a := by linarith
  have hact := action_inequality_of_isStaticViscositySubsolution
    (hamOfTonelli_bdd hL)
    (fun R _ => (isPeriodicCoerciveHamiltonian_hamOfTonelli hL).uniformContinuousOn_ball R)
    (convexOn_hamOfTonelli hL) (hamOfTonelli_superlinear hL) 0 c hK
    (by simpa only [zero_add] using hsub) hT hM
  rw [lagrangianOfHamiltonian_hamOfTonelli hL] at hact
  simp only [inner_zero_left, zero_add] at hact
  have hη0 : η 0 = γ b := by simp [hη]
  have hηT : η (-(b - a)) = γ a := by simp [hη]
  rw [hη0, hηT] at hact
  refine hact.trans (le_of_eq ?_)
  have hcongr : ∫ t in (-(b - a))..0, (L (η t) (deriv η t) + c) =
      ∫ t in (-(b - a))..0, (L (γ (t + b)) (derivWithin γ (Set.Icc a b) (t + b)) + c) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
      simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem MeasureTheory.volume
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have htlt : t < 0 := lt_of_le_of_ne hmem.2 ht
    have hint : t + b ∈ Set.Ioo a b := ⟨by linarith [hmem.1], by linarith⟩
    have hdiff : DifferentiableAt ℝ γ (t + b) :=
      (hγ.contDiffAt (Icc_mem_nhds hint.1 hint.2)).differentiableAt one_ne_zero
    have h1 : deriv η t = deriv γ (t + b) := by
      simp only [hη]; exact deriv_comp_add_const _ _ _
    have h2 : derivWithin γ (Set.Icc a b) (t + b) = deriv γ (t + b) :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hint.1 hint.2)
    change L (γ (t + b)) (deriv η t) + c = _
    rw [h1, h2]
  rw [hcongr]
  have := intervalIntegral.integral_comp_add_right
    (fun s => L (γ s) (derivWithin γ (Set.Icc a b) s) + c) b
    (a := -(b - a)) (b := 0)
  rw [this]
  congr 1 <;> ring

end PDEBase.Control

end
