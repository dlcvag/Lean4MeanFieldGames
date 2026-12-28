/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateAcAction
import PDEBase.HamiltonJacobi.OptimalRateHopfLax
import PDEBase.HamiltonJacobi.OptimalRateOsc
import PDEBase.HamiltonJacobi.OptimalRateValue
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex
import PDEBase.HamiltonJacobi.CellProblemExistence
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Lagrangian

/-!
# The lower bound `u^ε ≥ u - C ε` in convex periodic homogenization

The lower bound in the proof of Theorem 6.19 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory
and Applications* (`chapter-convextorus.tex`, lines 1040–1085), stated for the Cauchy value
function `cauchyValue L^ε u₀`, `L^ε(y, v) = L(y/ε, v)`, which is the solution of the oscillating
problem (`solution_eq_cauchyValue`), and with a constant `C` that depends on `H` and the Lipschitz
constant `K` of the data only.

The proof follows the book: a near-minimal curve for the value function has displacement at most
`R t` (superlinearity of `L`), the Legendre transform `L̄` of `H̄` is a supremum over a ball of
momenta on velocities of size at most `R`, and the action inequality along absolutely continuous
curves (`action_inequality_cauchyAdmissible`) for the cell solutions `v_p` at these momenta, whose
oscillation is bounded uniformly (`cell_solution_oscillation_bound`), gives the action at least
`t L̄((x - y)/t) - C ε`; the Hopf–Lax formula for `u` finishes.

## Main declarations

* `PDEBase.HamiltonJacobi.lower_bound_quantitative`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open PDEBase.Control
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev EL (n : ℕ) := EuclideanSpace ℝ (Fin n)

section
variable {n : ℕ} {θ : ℝ} {H : EL n → EL n → ℝ}

/-- The Lagrangian of a periodic Tonelli Hamiltonian grows superlinearly, uniformly in `y`. -/
theorem lagrangian_growth_uniform (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y v, K * ‖v‖ - C ≤ lagrangianOfHamiltonian H y v := by
  have hb : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M := fun R hR =>
    IsTonelliHamiltonian.bdd_ball hH R hR
  have hc : ∀ x, ConvexOn ℝ univ (H x) := fun x => IsTonelliHamiltonian.convexOn hH hT x
  have hs : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p := fun K =>
    IsTonelliHamiltonian.superlinear hH hT K
  obtain ⟨R, hR⟩ := lagrangianOfHamiltonian_uniform_superlinear hb hc hs K
  obtain ⟨M₁, hM₁⟩ := lagrangianOfHamiltonian_bounded_on_ball hb hc hs
    (R := max R 1 + 1) (by positivity)
  refine ⟨|K| * (max R 1 + 1) + |M₁|, by positivity, fun z v => ?_⟩
  rcases le_or_gt R ‖v‖ with hRv | hRv
  · have := hR z v hRv
    have : 0 ≤ |K| * (max R 1 + 1) + |M₁| := by positivity
    linarith
  · have h1 := (abs_le.mp (hM₁ z v (by linarith [le_max_left R 1]))).1
    have h2 : K * ‖v‖ ≤ |K| * (max R 1 + 1) := by
      have : ‖v‖ ≤ max R 1 + 1 := by linarith [le_max_left R 1]
      calc K * ‖v‖ ≤ |K| * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
        _ ≤ |K| * (max R 1 + 1) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have h3 := le_abs_self M₁
    linarith

end

section
variable {n : ℕ} {Hb : EL n → ℝ}

private lemma bdd_ball_of_continuous (hcont : Continuous Hb) :
    ∀ R > 0, ∃ M, ∀ (_ : EL n) q, ‖q‖ < R → |Hb q| ≤ M := by
  intro R _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EL n) R).exists_bound_of_continuousOn
    hcont.continuousOn
  exact ⟨M, fun _ q hq => by simpa using hM q (by simpa using hq.le)⟩

/-- The Fenchel inequality for an effective-type Hamiltonian that does not depend on `y`. -/
theorem fenchel_const (hcont : Continuous Hb) (hconv : ConvexOn ℝ univ Hb)
    (hsup : ∀ K : ℝ, ∃ R : ℝ, ∀ p : EL n, R ≤ ‖p‖ → K * ‖p‖ ≤ Hb p) (q v : EL n) :
    inner ℝ q v ≤ lagrangianOfHamiltonian (fun _ => Hb) 0 v + Hb q :=
  inner_le_lagrangianOfHamiltonian_add (H := fun _ q => Hb q) (bdd_ball_of_continuous hcont)
    (fun _ => hconv) (fun K => by obtain ⟨R, hR⟩ := hsup K; exact ⟨R, fun _ q hq => hR q hq⟩)
    0 q v

/-- On velocities of size at most `R`, the Legendre transform of `Hb` is, up to any `η > 0`,
attained at a momentum in a fixed ball. -/
theorem exists_momentum_ball (hcont : Continuous Hb) (hconv : ConvexOn ℝ univ Hb)
    (hsup : ∀ K : ℝ, ∃ R : ℝ, ∀ p : EL n, R ≤ ‖p‖ → K * ‖p‖ ≤ Hb p) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ w : EL n, ‖w‖ ≤ R → ∀ η : ℝ, 0 < η →
      ∃ p : EL n, ‖p‖ ≤ C₁ ∧
        lagrangianOfHamiltonian (fun _ => Hb) 0 w - η ≤ inner ℝ p w - Hb p := by
  obtain ⟨R₁, hR₁⟩ := hsup (R + 1)
  refine ⟨max R₁ (|Hb 0| + 2), le_trans (by positivity) (le_max_right _ _), ?_⟩
  intro w hw η hη
  have hsupx : Superlinear ((fun (_ : EL n) q => Hb q) 0) := by
    refine superlinear_of_uniform (H := fun (_ : EL n) q => Hb q) ?_ 0
    intro K; obtain ⟨R, hR⟩ := hsup K; exact ⟨R, fun _ q hq => hR q hq⟩
  have hLeq := lagrangianOfHamiltonian_eq_iSup (H := fun (_ : EL n) q => Hb q) (x := 0)
    hconv hsupx w
  have h0 := fenchel_const hcont hconv hsup 0 w
  simp only [inner_zero_left] at h0
  have hη' : 0 < min η 1 := lt_min hη one_pos
  have hlt : lagrangianOfHamiltonian (fun _ => Hb) 0 w - min η 1 <
      ⨆ q : EL n, (inner ℝ q w - Hb q) := by
    rw [← hLeq]; linarith
  obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup hlt
  refine ⟨q, ?_, ?_⟩
  · by_contra hcon
    replace hcon := not_le.mp hcon
    have h1 : R₁ ≤ ‖q‖ := (le_max_left _ _).trans hcon.le
    have h2 := hR₁ q h1
    have h3 : inner ℝ q w ≤ ‖q‖ * ‖w‖ := real_inner_le_norm q w
    have h4 : ‖q‖ * ‖w‖ ≤ ‖q‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    have h5 : |Hb 0| + 2 < ‖q‖ := (le_max_right _ _).trans_lt hcon
    have h6 := le_abs_self (Hb 0)
    have h7 := min_le_right η 1
    nlinarith
  · have := min_le_left η 1
    linarith

end

section Main
variable {n : ℕ} {θ : ℝ} {H : EL n → EL n → ℝ}

/-- **The lower bound `u^ε ≥ u - C ε`** (Tran, proof of Theorem 6.19, `chapter-convextorus.tex`,
lines 1040–1085). Let `H` be periodic, coercive and Tonelli and `K ≥ 0`. There is `C ≥ 0`,
depending on `H` and `K` only, such that for every bounded `K`-Lipschitz `u₀`, every solution
`u` of the effective problem with initial value `u₀`, bounded and Lipschitz on strips, every
`ε > 0`, `t ≥ 0` and `x`, `u(t, x) - C ε` is at most the Cauchy value `cauchyValue L^ε u₀ x t`,
`L^ε(y, v) = L(y/ε, v)`. -/
theorem lower_bound_quantitative (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u₀ : EL n → ℝ, Bornology.IsBounded (Set.range u₀) →
      LipschitzWith K u₀ → ∀ u : ℝ × EL n → ℝ,
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (EL n)).symm ℓ)) u →
      (∀ x, u (0, x) = u₀ x) → IsBoundedLipschitzOnStrips u →
      ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x : EL n,
        u (t, x) - C * ε ≤ cauchyValue (fun y v => lagrangianOfHamiltonian H (ε⁻¹ • y) v) u₀ x t
            := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := lagrangian_growth_uniform hH hT ((K : ℝ) + 1)
  have hconv := hH.convexOn_effectiveHamiltonian (hT.convexOn hH)
  have hcont := hH.continuous_effectiveHamiltonian
  have hsup := effectiveHamiltonian_superlinear_bound hH hT
  set Hb := effectiveHamiltonian hH with hHb
  set A : ℝ := lagrangianOfHamiltonian (fun _ => Hb) 0 0 with hA
  set R : ℝ := C₂ + |A| with hRdef
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_momentum_ball hcont hconv hsup hR0
  obtain ⟨M, hM0, hM⟩ := cell_solution_oscillation_bound hH C₁
  refine ⟨M, hM0, ?_⟩
  intro u₀ hb hL u hu hinit hstrip ε hε t ht x
  rcases ht.eq_or_lt with rfl | htpos
  · rw [cauchyValue_zero, hinit]
    have : 0 ≤ M * ε := by positivity
    linarith
  have hLeast := hopfLax_formula_of_strips hconv hcont hsup hb hL hu hinit hstrip t htpos x
  unfold cauchyValue
  refine le_csInf ⟨_, 0, cauchyAdmissible_zero _ x t, rfl⟩ ?_
  rintro r ⟨ω, hω, rfl⟩
  unfold cauchyAction
  set y := path x t ω 0 with hy
  set I := ∫ r in (0 : ℝ)..t, lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r) with hI
  have hxy : x - y = ∫ σ in (0 : ℝ)..t, ω σ := by
    have : y = x + ∫ σ in t..0, ω σ := rfl
    rw [this, intervalIntegral.integral_symm]; abel
  have hnorm : ‖x - y‖ ≤ ∫ σ in (0 : ℝ)..t, ‖ω σ‖ := by
    rw [hxy]; exact intervalIntegral.norm_integral_le_integral_norm ht
  have hIlow : (K + 1 : ℝ) * ‖x - y‖ - C₂ * t ≤ I := by
    have hint : IntervalIntegrable (fun σ => ((K : ℝ) + 1) * ‖ω σ‖ - C₂) MeasureTheory.volume
        0 t := (hω.1.norm.const_mul _).sub intervalIntegrable_const
    have hmono : ∫ σ in (0 : ℝ)..t, (((K : ℝ) + 1) * ‖ω σ‖ - C₂) ≤ I :=
      intervalIntegral.integral_mono_on ht hint hω.2 fun σ _ => hC₂ _ _
    have hcalc : ∫ σ in (0 : ℝ)..t, (((K : ℝ) + 1) * ‖ω σ‖ - C₂) =
        (((K : ℝ) + 1) * ∫ σ in (0 : ℝ)..t, ‖ω σ‖) - C₂ * t := by
      rw [intervalIntegral.integral_sub (hω.1.norm.const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul]
      simp [mul_comm]
    have hK1 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hnorm hK1]
  have hu0 : u₀ x - K * ‖x - y‖ ≤ u₀ y := by
    have := hL.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at this
    have := (abs_le.mp this).2
    linarith
  have hux : u (t, x) ≤ t * A + u₀ x := by
    have := hLeast.2 ⟨x, rfl⟩
    simpa [hA] using this
  have hCε : 0 ≤ M * ε := by positivity
  change u (t, x) - M * ε ≤ I + u₀ y
  by_cases hbig : R * t ≤ ‖x - y‖
  · have h1 : |A| * t ≤ ‖x - y‖ - C₂ * t := by
      have : R * t = C₂ * t + |A| * t := by rw [hRdef]; ring
      linarith
    have h2 : t * A ≤ |A| * t := by nlinarith [le_abs_self A]
    nlinarith
  · replace hbig := not_le.mp hbig
    have hw : ‖t⁻¹ • (x - y)‖ ≤ R := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos htpos, inv_mul_le_iff₀ htpos]
      linarith
    have hup : u (t, x) ≤ t * lagrangianOfHamiltonian (fun _ => Hb) 0 (t⁻¹ • (x - y)) + u₀ y :=
      hLeast.2 ⟨y, rfl⟩
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨p, hp, hpw⟩ := hC₁ _ hw (δ / t) (div_pos hδ htpos)
    obtain ⟨c, v, K', hvL, hvP, -, hvs⟩ := hH.exists_lipschitz_cell_solution p
    have hcc : effectiveHamiltonian hH p = c :=
      effectiveHamiltonian_eq_of_isCellConstant hH p ⟨v, hvL.continuous, hvP, hvs⟩
    have hosc := hM p hp v hvL.continuous hvP (by rw [hcc]; exact hvs)
    have hact := action_inequality_cauchyAdmissible hH hT hε hvL hvs ht hω
    have hv' := hosc (ε⁻¹ • x) (ε⁻¹ • path x t ω 0)
    have hv'' := (abs_le.mp hv').1
    have hpw' : t * (inner ℝ p (t⁻¹ • (x - y)) - Hb p) = inner ℝ p (x - y) - t * c := by
      rw [inner_smul_right, ← hcc, mul_sub, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
    have hε' : ε * (-M) ≤ ε * (v (ε⁻¹ • x) - v (ε⁻¹ • path x t ω 0)) :=
      mul_le_mul_of_nonneg_left hv'' hε.le
    have hmul : t * (lagrangianOfHamiltonian (fun _ => Hb) 0 (t⁻¹ • (x - y)) - δ / t) ≤
        t * (inner ℝ p (t⁻¹ • (x - y)) - Hb p) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
    have hdt : t * (δ / t) = δ := by field_simp
    have hp1 : inner ℝ p (x - y) + ε * (v (ε⁻¹ • x) - v (ε⁻¹ • path x t ω 0)) ≤ I + t * c := by
      have := hact; simpa [hy, hI] using this
    rw [mul_sub, hdt] at hmul
    linarith

end Main

end PDEBase.HamiltonJacobi

end
