/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.QuadraticSupConvolutionDifferentials
import PDEBase.HamiltonJacobi.StaticViscosity

/-!
# The Quadratic Sup-Convolution of a Viscosity Subsolution

This file formalizes Example F.3 (`appendix-sup-convolution.tex`, lines 115–144) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:

Given `ε > 0`, `M ∈ ℝ`, a continuous Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ`, and an upper semicontinuous
function `u : ℝⁿ → ℝ` with `|u y| ≤ M` that is a static viscosity subsolution of `H(x, Du) ≤ 0`
on `ℝⁿ`, let `u^ε = quadraticSupConvolution ε u` and `δ = 2 * √(M * ε)`. Then:

1. `quadraticSupConvolution_isStaticViscositySubsolution_shift` (`eq: HJ sup-conv 2`, lines
   128–130): `u^ε` is a static viscosity subsolution of `H(x + ε • Du^ε, Du^ε) ≤ 0` on `ℝⁿ`.
2. `quadraticSupConvolution_isStaticViscositySubsolution_norm_le` (lines 132–134): `u^ε` is a
   static viscosity subsolution of `‖Du^ε‖ - δ / ε ≤ 0` on `ℝⁿ`.
3. `lipschitzWith_quadraticSupConvolution` (line 135): `u^ε` is globally Lipschitz on `ℝⁿ` with
   Lipschitz constant `δ / ε`.
4. `quadraticSupConvolution_isStaticViscositySubsolution_min` (lines 136–143): `u^ε` is a static
   viscosity subsolution of `H̃(x, Du^ε) ≤ 0` on `ℝⁿ`, where
   `H̃(x, p) = inf { H(x + z, p) : ‖z‖ ≤ δ }` (attained as a minimum by continuity of `H` on the
   compact closed ball).
5. `quadraticSupConvolution_isStaticViscositySubsolution_modulus`: explicit spatial-modulus error
   corollary `H(x, Du^ε) - ω ≤ 0`.
-/

set_option autoImplicit false

open Set Metric AnalysisBase.Convex
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma two_sqrt_div_eq {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    2 * Real.sqrt (M / ε) = 2 * Real.sqrt (M * ε) / ε := by
  rw [Real.sqrt_div hM, Real.sqrt_mul hM]
  have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  field_simp [hε.ne', hne]
  rw [Real.sq_sqrt hε.le]

/-! ### Shifted-argument and gradient-bound subsolution properties -/

/-- **Example F.3, shifted equation `eq: HJ sup-conv 2`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `appendix-sup-convolution.tex`, lines 128–130):
If `u` is upper semicontinuous, `|u| ≤ M`, and `u` is a static viscosity subsolution of
`H(x, Du) ≤ 0` on `ℝⁿ`, then `u^ε` is a static viscosity subsolution of
`H(x + ε • Du^ε, Du^ε) ≤ 0` on `ℝⁿ`. -/
theorem quadraticSupConvolution_isStaticViscositySubsolution_shift {n : ℕ} {ε M : ℝ}
    (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M)
    (hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p) u) :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H (x + ε • p) p)
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
  intro x _ p hp
  have hshift := (quadraticSupConvolution_isSupergradient_norm_le_and_shift hε husc hbound hp).2
  exact hsub.le_zero (Set.mem_univ _) hshift

/-- **Example F.3, gradient bound** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 132–134):
If `u` is upper semicontinuous and `|u| ≤ M`, then `u^ε` is a static viscosity subsolution of
`‖Du^ε‖ - δ / ε ≤ 0` on `ℝⁿ`, where `δ = 2 * √(M * ε)`. -/
theorem quadraticSupConvolution_isStaticViscositySubsolution_norm_le {n : ℕ} {ε M : ℝ}
    (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M) :
    IsStaticViscositySubsolution Set.univ (fun _ _ p => ‖p‖ - 2 * Real.sqrt (M * ε) / ε)
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
  intro x _ p hp
  have hM : 0 ≤ M := le_trans (abs_nonneg (u x)) (hbound x)
  have hnorm := (quadraticSupConvolution_isSupergradient_norm_le_and_shift hε husc hbound hp).1
  rw [two_sqrt_div_eq hM hε] at hnorm
  linarith

/-! ### Global Lipschitz regularity of `u^ε` -/

/-- **Example F.3, Lipschitz regularity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `appendix-sup-convolution.tex`, line 135):
If `u` is upper semicontinuous and `|u| ≤ M`, then `u^ε` is globally Lipschitz on `ℝⁿ` with
Lipschitz constant `δ / ε = 2 * √(M * ε) / ε`. -/
theorem lipschitzWith_quadraticSupConvolution {n : ℕ} {ε M : ℝ}
    (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M) :
    LipschitzWith ⟨2 * Real.sqrt (M * ε) / ε, by positivity⟩
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hbound 0)
  let δ : ℝ := 2 * Real.sqrt (M * ε)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  -- Single-step estimate: u^ε(z₁) - u^ε(z₂) ≤ (δ / ε) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖² / (2 * ε)
  have hstep : ∀ z₁ z₂ : E n,
      quadraticSupConvolution ε u z₁ - quadraticSupConvolution ε u z₂ ≤
        (δ / ε) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ ^ 2 / (2 * ε) := by
    intro z₁ z₂
    obtain ⟨y₁, hy₁_eq, hy₁_ctl⟩ := exists_quadraticSupConvolution_eq_sub hε husc hbound z₁
    have hbdd : BddAbove (Set.range fun y : E n => u y - ‖y - z₂‖ ^ 2 / (2 * ε)) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hu : u y ≤ M := (abs_le.mp (hbound y)).2
      have hnn : 0 ≤ ‖y - z₂‖ ^ 2 / (2 * ε) := by positivity
      linarith
    have hle₂ : u y₁ - ‖y₁ - z₂‖ ^ 2 / (2 * ε) ≤ quadraticSupConvolution ε u z₂ :=
      le_ciSup hbdd y₁
    have hy₁_norm : ‖y₁ - z₁‖ ≤ δ := by
      have hsq : ‖y₁ - z₁‖ ^ 2 ≤ δ ^ 2 := by
        have h1 : ‖y₁ - z₁‖ ^ 2 ≤ 4 * M * ε := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hy₁_ctl
          linarith
        have h2 : δ ^ 2 = 4 * M * ε := by
          dsimp [δ]
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hM hε.le)]
          ring
        linarith
      nlinarith [norm_nonneg (y₁ - z₁), hδ_nn]
    have htri : ‖y₁ - z₂‖ ≤ ‖y₁ - z₁‖ + ‖z₁ - z₂‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y₁ - z₁) (z₁ - z₂)
    have hsq_diff : ‖y₁ - z₂‖ ^ 2 - ‖y₁ - z₁‖ ^ 2 ≤
        2 * δ * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ ^ 2 := by
      have h1 : ‖y₁ - z₂‖ ^ 2 ≤ (‖y₁ - z₁‖ + ‖z₁ - z₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [norm_nonneg (z₁ - z₂), hy₁_norm]
    have hdiv : (‖y₁ - z₂‖ ^ 2 - ‖y₁ - z₁‖ ^ 2) / (2 * ε) ≤
        (δ / ε) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ ^ 2 / (2 * ε) := by
      have h := div_le_div_of_nonneg_right hsq_diff (by positivity : 0 ≤ 2 * ε)
      have heq : (2 * δ * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ ^ 2) / (2 * ε) =
          (δ / ε) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ ^ 2 / (2 * ε) := by
        field_simp [hε.ne']
      linarith
    have hsub_eq : ‖y₁ - z₂‖ ^ 2 / (2 * ε) - ‖y₁ - z₁‖ ^ 2 / (2 * ε) =
        (‖y₁ - z₂‖ ^ 2 - ‖y₁ - z₁‖ ^ 2) / (2 * ε) := by ring
    linarith
  -- Subdivide [x₁, x₂] into N equal segments and let N → ∞ to drop the quadratic error
  have honesided : ∀ x₁ x₂ : E n,
      quadraticSupConvolution ε u x₁ - quadraticSupConvolution ε u x₂ ≤ (δ / ε) * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have hforN : ∀ N : ℕ, 0 < N →
        quadraticSupConvolution ε u x₁ - quadraticSupConvolution ε u x₂ ≤
          (δ / ε) * ‖x₁ - x₂‖ + ‖x₁ - x₂‖ ^ 2 / (2 * ε * (N : ℝ)) := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      let z : ℕ → E n := fun k => x₁ + ((k : ℝ) / (N : ℝ)) • (x₂ - x₁)
      have hz0 : z 0 = x₁ := by simp [z]
      have hzN : z N = x₂ := by simp [z, div_self hN_pos.ne']
      have hdiff_k : ∀ k : ℕ, z k - z (k + 1) = (1 / (N : ℝ)) • (x₁ - x₂) := fun k => by
        dsimp [z]
        rw [Nat.cast_add, Nat.cast_one, add_div, add_smul]
        module
      have hnorm_k : ∀ k : ℕ, ‖z k - z (k + 1)‖ = ‖x₁ - x₂‖ / (N : ℝ) := fun k => by
        rw [hdiff_k k, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
      have htele : quadraticSupConvolution ε u (z 0) - quadraticSupConvolution ε u (z N) =
          ∑ k ∈ Finset.range N,
            (quadraticSupConvolution ε u (z k) - quadraticSupConvolution ε u (z (k + 1))) := by
        have h := Finset.sum_range_sub' (fun k => quadraticSupConvolution ε u (z k)) N
        exact h.symm
      conv_lhs => rw [← hz0, ← hzN, htele]
      calc ∑ k ∈ Finset.range N,
              (quadraticSupConvolution ε u (z k) - quadraticSupConvolution ε u (z (k + 1)))
          ≤ ∑ k ∈ Finset.range N,
              ((δ / ε) * ‖z k - z (k + 1)‖ + ‖z k - z (k + 1)‖ ^ 2 / (2 * ε)) :=
            Finset.sum_le_sum fun k _ => hstep (z k) (z (k + 1))
        _ = ∑ _k ∈ Finset.range N,
              ((δ / ε) * (‖x₁ - x₂‖ / (N : ℝ)) + (‖x₁ - x₂‖ / (N : ℝ)) ^ 2 / (2 * ε)) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hnorm_k k]
        _ = (N : ℝ) * ((δ / ε) * (‖x₁ - x₂‖ / (N : ℝ)) +
              (‖x₁ - x₂‖ / (N : ℝ)) ^ 2 / (2 * ε)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ = (δ / ε) * ‖x₁ - x₂‖ + ‖x₁ - x₂‖ ^ 2 / (2 * ε * (N : ℝ)) := by
            field_simp [hN_pos.ne', hε.ne']
    by_contra hlt
    push Not at hlt
    set gap : ℝ := (quadraticSupConvolution ε u x₁ - quadraticSupConvolution ε u x₂) -
      (δ / ε) * ‖x₁ - x₂‖
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x₁ - x₂‖ ^ 2 / (2 * ε * gap))
    have hN1_pos : 0 < N + 1 := Nat.succ_pos N
    have hN1_real : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN1_pos
    have hboundN := hforN (N + 1) hN1_pos
    have herr_lt : ‖x₁ - x₂‖ ^ 2 / (2 * ε * ((N + 1 : ℕ) : ℝ)) < gap := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : ‖x₁ - x₂‖ ^ 2 / (2 * ε * gap) < ((N + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * ε * gap)).mp h1
      linarith
    dsimp [gap] at herr_lt
    linarith
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |quadraticSupConvolution ε u x₁ - quadraticSupConvolution ε u x₂| ≤ (δ / ε) * ‖x₁ - x₂‖
  rw [abs_le]
  refine ⟨?_, honesided x₁ x₂⟩
  have h := honesided x₂ x₁
  rw [norm_sub_rev] at h
  linarith

/-! ### Perturbed-Hamiltonian subsolution (minimum over `closedBall 0 δ`) -/

/-- **Example F.3, perturbed Hamiltonian** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `appendix-sup-convolution.tex`, lines 136–143):
For continuous `H : ℝⁿ → ℝⁿ → ℝ`, upper semicontinuous `u` with `|u| ≤ M`, and `u` a static
viscosity subsolution of `H(x, Du) ≤ 0` on `ℝⁿ`, `u^ε` is a static viscosity subsolution of
`H̃(x, Du^ε) ≤ 0` on `ℝⁿ`, where `H̃(x, p) = inf { H(x + z, p) : ‖z‖ ≤ 2 √(M ε) }` (attained as a
minimum by continuity of `H` on the compact closed ball). -/
theorem quadraticSupConvolution_isStaticViscositySubsolution_min {n : ℕ} {ε M : ℝ}
    (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M)
    (hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p) u) :
    IsStaticViscositySubsolution Set.univ
      (fun x _ p => sInf ((fun z => H (x + z) p) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt (M * ε))))
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
  intro x _ p hp
  have hM : 0 ≤ M := le_trans (abs_nonneg (u x)) (hbound x)
  obtain ⟨hnorm, hshift⟩ :=
    quadraticSupConvolution_isSupergradient_norm_le_and_shift hε husc hbound hp
  have hmem : ε • p ∈ Metric.closedBall (0 : E n) (2 * Real.sqrt (M * ε)) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
    rw [two_sqrt_div_eq hM hε] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm hε.le
    have hcancel : ε * (2 * Real.sqrt (M * ε) / ε) = 2 * Real.sqrt (M * ε) := by
      field_simp [hε.ne']
    linarith
  have hcont_z : Continuous (fun z : E n => H (x + z) p) :=
    hH_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)
  have hbdd : BddBelow ((fun z => H (x + z) p) ''
      Metric.closedBall (0 : E n) (2 * Real.sqrt (M * ε))) :=
    ((isCompact_closedBall (0 : E n) (2 * Real.sqrt (M * ε))).image hcont_z).bddBelow
  have hle : sInf ((fun z => H (x + z) p) ''
      Metric.closedBall (0 : E n) (2 * Real.sqrt (M * ε))) ≤ H (x + ε • p) p :=
    csInf_le hbdd ⟨ε • p, hmem, rfl⟩
  exact hle.trans (hsub.le_zero (Set.mem_univ _) hshift)

/-- **Spatial-modulus corollary of Example F.3**:
If `H` satisfies `|H(x + z, p) - H(x, p)| ≤ ω` whenever `‖z‖ ≤ 2 √(M ε)` and
`‖p‖ ≤ 2 √(M ε) / ε`, then `u^ε` is a static viscosity subsolution of `H(x, Du^ε) - ω ≤ 0` on
`ℝⁿ`. -/
theorem quadraticSupConvolution_isStaticViscositySubsolution_modulus {n : ℕ} {ε M ω : ℝ}
    (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M)
    (hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p) u)
    (hmod : ∀ x z p : EuclideanSpace ℝ (Fin n),
      ‖z‖ ≤ 2 * Real.sqrt (M * ε) → ‖p‖ ≤ 2 * Real.sqrt (M * ε) / ε →
        |H (x + z) p - H x p| ≤ ω) :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - ω)
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
  intro x _ p hp
  have hM : 0 ≤ M := le_trans (abs_nonneg (u x)) (hbound x)
  obtain ⟨hnorm, hshift⟩ :=
    quadraticSupConvolution_isSupergradient_norm_le_and_shift hε husc hbound hp
  rw [two_sqrt_div_eq hM hε] at hnorm
  have hz : ‖ε • p‖ ≤ 2 * Real.sqrt (M * ε) := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    have hmul := mul_le_mul_of_nonneg_left hnorm hε.le
    have hcancel : ε * (2 * Real.sqrt (M * ε) / ε) = 2 * Real.sqrt (M * ε) := by
      field_simp [hε.ne']
    linarith
  have hdiff := (abs_le.mp (hmod x (ε • p) p hz hnorm)).1
  have hle := hsub.le_zero (Set.mem_univ _) hshift
  linarith

end PDEBase.HamiltonJacobi
