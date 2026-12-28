/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HopfLaxSolution
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.ViscosityOpen
import PDEBase.HamiltonJacobi.HopfLaxValue
import PDEBase.HamiltonJacobi.CauchyExistenceNoStructure

/-!
# The Hopf–Lax Formula Gives a Viscosity Solution

This file proves the existence / viscosity-solution half of Theorem 2.26 (`chapter2-HJ.tex`,
lines 880–894) from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: for a
convex, superlinear Hamiltonian `H : ℝⁿ → ℝ` with Legendre transform `L = H*` and Lipschitz
initial datum `g : ℝⁿ → ℝ`, the Hopf–Lax function `(t, x) ↦ hopfLax L g x t` is a viscosity
solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ` with initial value `u(0, x) = g(x)`.

## Proof outline

Following Tran's Chapter 2 dynamic programming proof with `hopfLaxInf_semigroup` in place of the
general DPP:
* **Subsolution**: for a `C¹` test function `φ` touching `u` from above at `(t₀, x₀)` and any
  velocity `v ∈ ℝⁿ`, comparing with the straight-line path `y = x₀ - h • v` via
  `hopfLaxInf_semigroup` and letting `h → 0⁺` yields `∂_t φ(t₀, x₀) + ⟪D_x φ(t₀, x₀), v⟫ ≤ L(v)`,
  hence `∂_t φ(t₀, x₀) + H(D_x φ(t₀, x₀)) ≤ 0`.
* **Supersolution**: for a `C¹` test function `φ` touching `u` from below at `(t₀, x₀)` and small
  `h > 0`, a minimizer `z_h` of `hopfLaxInf L (u (t₀ - h, ·)) x₀ h` (from `hopfLaxInf_attained`)
  has uniformly bounded velocity `v_h = h⁻¹ • (x₀ - z_h)`; comparing `u - φ` at `(t₀ - h, z_h)` and
  `(t₀, x₀)` and using Fréchet differentiability of `φ` at `(t₀, x₀)` gives
  `0 ≤ ∂_t φ(t₀, x₀) + H(D_x φ(t₀, x₀))`.

## Main results

* `hopfLax_isViscositySubsolution`, `hopfLax_isViscositySupersolution`,
  `hopfLax_isViscositySolution_of_lagrangian`: Lagrangian-first formulation (`H = L*`).
* `hopfLax_isViscositySolution`: Hamiltonian-first formulation (Theorem 2.26, `L = H*`).
* `isViscositySolution_eq_hopfLax_of_lipschitz`: Theorem 2.26 in the book's direction, for
  bounded Lipschitz data: the Lipschitz viscosity solution is the Hopf–Lax minimum.
-/

open Set Filter Topology Metric AnalysisBase.Convex
open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma conjugate_toReal_eq_and_le {n : ℕ} {L : E n → ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (p : E n) :
    (∀ v : E n, inner ℝ p v - L v ≤
      (conjugate (fun w => (L w : EReal)) (innerSL ℝ p)).toReal) ∧
    ∃ v : E n, (conjugate (fun w => (L w : EReal)) (innerSL ℝ p)).toReal =
      inner ℝ p v - L v := by
  obtain ⟨v₀, hv₀⟩ := exists_conjugate_maximizer hL hs p
  have heq : conjugate (fun w => (L w : EReal)) (innerSL ℝ p) =
      ((inner ℝ p v₀ - L v₀ : ℝ) : EReal) := by
    unfold conjugate
    apply le_antisymm
    · refine iSup_le fun w => ?_
      simpa only [innerSL_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] using hv₀ w
    · simpa only [innerSL_apply_apply, ← EReal.coe_sub] using
        (le_iSup (fun w => ((innerSL ℝ p) w : EReal) - (L w : EReal)) v₀)
  rw [heq, EReal.toReal_coe]
  exact ⟨hv₀, v₀, rfl⟩

private lemma hopfLaxInf_le_term_of_superlinear {n : ℕ} {K : ℝ≥0} {L ψ : E n → ℝ} {τ : ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hψ : LipschitzWith K ψ) (hτ : 0 < τ)
    (x y : E n) :
    hopfLaxInf L ψ x τ ≤ τ * L (τ⁻¹ • (x - y)) + ψ y := by
  obtain ⟨M, hM⟩ := Superlinear.exists_bound hL hs ((K : ℝ) + 1)
  refine ciInf_le ⟨ψ x - τ * M, ?_⟩ y
  rintro _ ⟨z, rfl⟩
  have h1 : ψ x - ψ z ≤ (K : ℝ) * ‖x - z‖ := by
    have hd := hψ.dist_le_mul x z
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hd
    exact (le_abs_self _).trans hd
  have h2 : ‖τ⁻¹ • (x - z)‖ = τ⁻¹ * ‖x - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
  have h3 := mul_le_mul_of_nonneg_left (hM (τ⁻¹ • (x - z))) hτ.le
  rw [h2] at h3
  have h4 : τ * (((K : ℝ) + 1) * (τ⁻¹ * ‖x - z‖) - M) = ((K : ℝ) + 1) * ‖x - z‖ - τ * M := by
    field_simp [hτ.ne']
  rw [h4] at h3
  have hn : 0 ≤ ‖x - z‖ := norm_nonneg _
  linarith

/-- **Subsolution half of Theorem 2.26** (`chapter2-HJ.tex`, lines 880–894):
For convex, superlinear `L : ℝⁿ → ℝ`, `H = L*`, and `K`-Lipschitz `g`, `(t, x) ↦ hopfLax L g x t`
is a viscosity subsolution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem hopfLax_isViscositySubsolution {n : ℕ} {K : ℝ≥0}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g) :
    IsViscositySubsolution (Set.Ioi (0 : ℝ))
      (fun _ _ D =>
        (AnalysisBase.Convex.conjugate (fun v => (L v : EReal))
          (innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))).toReal)
      (fun p => hopfLax L g p.2 p.1) := by
  intro φ hφ t₀ ht₀ x₀ hmax
  replace hmax := (isLocalMaxOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmax
  have ht₀_pos : 0 < t₀ := ht₀
  have hG : ∀ K' : ℝ, ∃ M, ∀ q, K' * ‖q‖ - M ≤ L q := Superlinear.exists_bound hL hs
  let D : E n →L[ℝ] ℝ :=
    (fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E n))
  let p : E n := (InnerProductSpace.toDual ℝ (E n)).symm D
  have hp_apply : ∀ v : E n, inner ℝ p v = fderiv ℝ φ (t₀, x₀) (0, v) := fun v => by
    have h : inner ℝ p v = D v := InnerProductSpace.toDual_symm_apply
    simpa [D] using h
  -- Prove fderiv φ (t₀, x₀) (1, 0) + ⟪p, v⟫ - L v ≤ 0 for every v : E n
  have hpoint : ∀ v : E n, fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v - L v ≤ 0 := by
    intro v
    have hcurve : HasDerivAt (fun h : ℝ => (t₀ - h, x₀ - h • v)) ((-1 : ℝ), -v) 0 := by
      have h1' : HasDerivAt (fun h : ℝ => t₀ - h) (0 - 1 : ℝ) 0 :=
        (hasDerivAt_const (0 : ℝ) t₀).sub (hasDerivAt_id (0 : ℝ))
      have h1 : HasDerivAt (fun h : ℝ => t₀ - h) (-1 : ℝ) 0 := by
        simpa only [zero_sub] using h1'
      have h2' : HasDerivAt (fun h : ℝ => x₀ - h • v) (0 - (1 : ℝ) • v) 0 :=
        (hasDerivAt_const (0 : ℝ) x₀).sub ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have h2 : HasDerivAt (fun h : ℝ => x₀ - h • v) (-v) 0 := by
        simpa only [one_smul, zero_sub] using h2'
      exact h1.prodMk h2
    have hφ_diff : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀, x₀) :=
      ((hφ.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have hcomp : HasDerivAt (fun h : ℝ => φ (t₀ - h, x₀ - h • v))
        (fderiv ℝ φ (t₀, x₀) (-1, -v)) 0 := by
      have hφ_diff' : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀ - (0 : ℝ), x₀ - (0 : ℝ) • v) := by
        simpa using hφ_diff
      exact hφ_diff'.comp_hasDerivAt 0 hcurve
    have hslope : Tendsto (fun h : ℝ => h⁻¹ * (φ (t₀, x₀) - φ (t₀ - h, x₀ - h • v)))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v)) := by
      have hneg : Tendsto (fun h : ℝ => -slope (fun s => φ (t₀ - s, x₀ - s • v)) 0 h)
          (𝓝[>] (0 : ℝ)) (𝓝 (-fderiv ℝ φ (t₀, x₀) (-1, -v))) :=
        ((hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
          (nhdsWithin_mono 0 (fun _ hh => ne_of_gt hh))).neg
      have hval : -fderiv ℝ φ (t₀, x₀) (-1, -v) = fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v := by
        rw [← map_neg]
        have hsplit : (-((-1 : ℝ), -v)) = ((1 : ℝ), (0 : E n)) + ((0 : ℝ), v) := by
          ext <;> simp
        rw [hsplit, map_add, hp_apply v]
      rw [hval] at hneg
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp [slope_def_field, div_eq_inv_mul]
      ring
    -- On small h > 0, compare with the straight path y = x₀ - h • v via hopfLaxInf_semigroup
    have hcont_curve : ContinuousAt (fun h : ℝ => (t₀ - h, x₀ - h • v)) 0 :=
      hcurve.continuousAt
    have hmax_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        hopfLax L g (x₀ - h • v) (t₀ - h) - φ (t₀ - h, x₀ - h • v) ≤
          hopfLax L g x₀ t₀ - φ (t₀, x₀) := by
      have hmax' : ∀ᶠ q in 𝓝 (t₀ - (0 : ℝ), x₀ - (0 : ℝ) • v),
          hopfLax L g q.2 q.1 - φ q ≤ hopfLax L g x₀ t₀ - φ (t₀, x₀) := by
        simp only [sub_zero, zero_smul]
        exact hmax
      exact (hcont_curve.eventually hmax').filter_mono nhdsWithin_le_nhds
    have hlt_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < t₀ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds ht₀_pos)
    have hle_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        h⁻¹ * (φ (t₀, x₀) - φ (t₀ - h, x₀ - h • v)) ≤ L v := by
      filter_upwards [self_mem_nhdsWithin, hmax_ev, hlt_ev] with h (hh : 0 < h) hmx hht
      have hs_pos : 0 < t₀ - h := by linarith
      have hst : t₀ - h < t₀ := by linarith
      have hsemi := hopfLaxInf_semigroup hL hG hg hs_pos hst x₀
      have hsub_t : t₀ - (t₀ - h) = h := by ring
      rw [hsub_t] at hsemi
      have hlip_s : LipschitzWith K (fun y => hopfLaxInf L g y (t₀ - h)) :=
        lipschitzWith_hopfLaxInf hG hg hs_pos
      have hstep := hopfLaxInf_le_term_of_superlinear hL hs hlip_s hh x₀ (x₀ - h • v)
      have hvel : h⁻¹ • (x₀ - (x₀ - h • v)) = v := by
        rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
      rw [hvel] at hstep
      have hu_t₀ : hopfLax L g x₀ t₀ = hopfLaxInf L g x₀ t₀ := hopfLax_of_pos ht₀_pos x₀
      have hu_s : hopfLax L g (x₀ - h • v) (t₀ - h) = hopfLaxInf L g (x₀ - h • v) (t₀ - h) :=
        hopfLax_of_pos hs_pos (x₀ - h • v)
      have hineq : φ (t₀, x₀) - φ (t₀ - h, x₀ - h • v) ≤ h * L v := by
        linarith [hmx, hsemi, hstep, hu_t₀, hu_s]
      have hmul := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hh.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at hmul
    have hlim_le : fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v ≤ L v :=
      le_of_tendsto hslope hle_ev
    linarith
  obtain ⟨_, v₀, hv₀⟩ := conjugate_toReal_eq_and_le hL hs p
  have hgoal := hpoint v₀
  change fderiv ℝ φ (t₀, x₀) (1, 0) +
      (conjugate (fun v => (L v : EReal)) (innerSL ℝ p)).toReal ≤ 0
  rw [hv₀]
  linarith

/-- **Supersolution half of Theorem 2.26** (`chapter2-HJ.tex`, lines 880–894):
For convex, superlinear `L : ℝⁿ → ℝ`, `H = L*`, and `K`-Lipschitz `g`, `(t, x) ↦ hopfLax L g x t`
is a viscosity supersolution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem hopfLax_isViscositySupersolution {n : ℕ} {K : ℝ≥0}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g) :
    IsViscositySupersolution (Set.Ioi (0 : ℝ))
      (fun _ _ D =>
        (AnalysisBase.Convex.conjugate (fun v => (L v : EReal))
          (innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))).toReal)
      (fun p => hopfLax L g p.2 p.1) := by
  intro φ hφ t₀ ht₀ x₀ hmin
  replace hmin := (isLocalMinOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmin
  have ht₀_pos : 0 < t₀ := ht₀
  have hG : ∀ K' : ℝ, ∃ M, ∀ q, K' * ‖q‖ - M ≤ L q := Superlinear.exists_bound hL hs
  let D : E n →L[ℝ] ℝ :=
    (fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E n))
  let p : E n := (InnerProductSpace.toDual ℝ (E n)).symm D
  have hp_apply : ∀ v : E n, inner ℝ p v = fderiv ℝ φ (t₀, x₀) (0, v) := fun v => by
    have h : inner ℝ p v = D v := InnerProductSpace.toDual_symm_apply
    simpa [D] using h
  -- Coercive velocity bound constant R₀ ≥ 1
  obtain ⟨M, hM⟩ := hG ((K : ℝ) + 1)
  let R₀ : ℝ := max 1 (L 0 + M)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Extract metric balls from IsLocalMin and HasFDerivAt
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hmin
  have hφ_diff : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀, x₀) :=
    ((hφ.differentiable one_ne_zero).differentiableAt).hasFDerivAt
  -- Show 0 ≤ ∂_t φ + H(p) + ε for every ε > 0
  have hge_eps : ∀ ε : ℝ, 0 < ε →
      0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
        (conjugate (fun v => (L v : EReal)) (innerSL ℝ p)).toReal + ε := by
    intro ε hε
    let c : ℝ := ε / R₀
    have hc_pos : 0 < c := div_pos hε hR₀_pos
    have hlo := (Asymptotics.isLittleO_iff.mp hφ_diff.isLittleO) hc_pos
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp hlo
    let h : ℝ := min (t₀ / 2) (min (r₁ / (2 * R₀)) (r₂ / (2 * R₀)))
    have hh_pos : 0 < h := by positivity
    have hh_lt_t₀ : h < t₀ := by
      have : h ≤ t₀ / 2 := min_le_left _ _
      linarith
    have hs_pos : 0 < t₀ - h := by linarith
    have hst : t₀ - h < t₀ := by linarith
    -- Attained minimizer z of hopfLaxInf L (u (t₀ - h, ·)) x₀ h
    have hlip_s : LipschitzWith K (fun y => hopfLaxInf L g y (t₀ - h)) :=
      lipschitzWith_hopfLaxInf hG hg hs_pos
    obtain ⟨z, hz_min⟩ := hopfLaxInf_attained hL hs hlip_s hh_pos x₀
    let v : E n := h⁻¹ • (x₀ - z)
    -- Uniform velocity bound ‖v‖ ≤ R₀
    have hv_bound : ‖v‖ ≤ R₀ := by
      have hle_x₀ := hopfLaxInf_le_term_of_superlinear hL hs hlip_s hh_pos x₀ x₀
      simp only [sub_self, smul_zero] at hle_x₀
      have hlip_z :
          hopfLaxInf L g x₀ (t₀ - h) - hopfLaxInf L g z (t₀ - h) ≤ (K : ℝ) * ‖x₀ - z‖ := by
        have hd := hlip_s.dist_le_mul x₀ z
        rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hd
        exact (le_abs_self _).trans hd
      have hstep : h * L v ≤ h * L 0 + (K : ℝ) * ‖x₀ - z‖ := by
        dsimp only [v]; linarith [hz_min, hle_x₀, hlip_z]
      have hnorm_v : ‖x₀ - z‖ = h * ‖v‖ := by
        simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
        rw [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
      rw [hnorm_v] at hstep
      have hdiv : L v ≤ L 0 + (K : ℝ) * ‖v‖ := by
        have := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hh_pos.le)
        have h1 : h⁻¹ * (h * L v) = L v := by field_simp [hh_pos.ne']
        have h2 : h⁻¹ * (h * L 0 + (K : ℝ) * (h * ‖v‖)) = L 0 + (K : ℝ) * ‖v‖ := by
          field_simp [hh_pos.ne']
        linarith
      have hcoerc := hM v
      have hR₀_ge : L 0 + M ≤ R₀ := le_max_right _ _
      linarith
    -- Distance from (t₀ - h, z) to (t₀, x₀) is at most h * R₀ < min r₁ r₂
    have hdist_le : dist (t₀ - h, z) (t₀, x₀) ≤ h * R₀ := by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · rw [Real.dist_eq]
        have h1 : |t₀ - h - t₀| = h := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh_pos]
        have h2 : (1 : ℝ) ≤ R₀ := le_max_left _ _
        nlinarith
      · rw [dist_eq_norm, norm_sub_rev]
        have hnorm_v : ‖x₀ - z‖ = h * ‖v‖ := by
          simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
          rw [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
        rw [hnorm_v]
        exact mul_le_mul_of_nonneg_left hv_bound hh_pos.le
    have hdist_r₁ : dist (t₀ - h, z) (t₀, x₀) < r₁ := by
      have h1 : h ≤ r₁ / (2 * R₀) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : h * R₀ ≤ r₁ / 2 := by
        have := mul_le_mul_of_nonneg_right h1 hR₀_pos.le
        have h3 : r₁ / (2 * R₀) * R₀ = r₁ / 2 := by field_simp [hR₀_pos.ne']
        linarith
      linarith
    have hdist_r₂ : dist (t₀ - h, z) (t₀, x₀) < r₂ := by
      have h1 : h ≤ r₂ / (2 * R₀) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : h * R₀ ≤ r₂ / 2 := by
        have := mul_le_mul_of_nonneg_right h1 hR₀_pos.le
        have h3 : r₂ / (2 * R₀) * R₀ = r₂ / 2 := by field_simp [hR₀_pos.ne']
        linarith
      linarith
    -- Local minimum of u - φ at (t₀, x₀)
    have hmin_z : hopfLax L g x₀ t₀ - φ (t₀, x₀) ≤ hopfLax L g z (t₀ - h) - φ (t₀ - h, z) :=
      hr₁ hdist_r₁
    have hsemi := hopfLaxInf_semigroup hL hG hg hs_pos hst x₀
    have hsub_t : t₀ - (t₀ - h) = h := by ring
    rw [hsub_t] at hsemi
    have hu_t₀ : hopfLax L g x₀ t₀ = hopfLaxInf L g x₀ t₀ := hopfLax_of_pos ht₀_pos x₀
    have hu_s : hopfLax L g z (t₀ - h) = hopfLaxInf L g z (t₀ - h) := hopfLax_of_pos hs_pos z
    have hφ_ge : h * L v ≤ φ (t₀, x₀) - φ (t₀ - h, z) := by
      dsimp only [v]; linarith [hmin_z, hsemi, hz_min, hu_t₀, hu_s]
    -- Fréchet Taylor upper bound on φ(t₀, x₀) - φ(t₀ - h, z)
    have hlo_z := hr₂ hdist_r₂
    rw [Real.norm_eq_abs] at hlo_z
    have hlo_low := (abs_le.mp hlo_z).1
    have hderiv_eval : fderiv ℝ φ (t₀, x₀) ((t₀ - h, z) - (t₀, x₀)) =
        -(h * fderiv ℝ φ (t₀, x₀) (1, 0) + h * inner ℝ p v) := by
      have hvec : (t₀ - h, z) - (t₀, x₀) = (-h) • ((1 : ℝ), (0 : E n)) + ((0 : ℝ), -(h • v)) := by
        ext
        · simp
        · simp [v, smul_smul, mul_inv_cancel₀ hh_pos.ne']
      rw [hvec, map_add, map_smul, smul_eq_mul, ← hp_apply (-(h • v)), inner_neg_right,
        inner_smul_right]
      ring
    rw [hderiv_eval] at hlo_low
    have hnorm_sub_le : ‖(t₀ - h, z) - (t₀, x₀)‖ ≤ h * R₀ := by
      rwa [← dist_eq_norm]
    have hφ_le : φ (t₀, x₀) - φ (t₀ - h, z) ≤
        h * fderiv ℝ φ (t₀, x₀) (1, 0) + h * inner ℝ p v + c * (h * R₀) := by
      have := mul_le_mul_of_nonneg_left hnorm_sub_le hc_pos.le
      linarith
    have hcR : c * (h * R₀) = h * ε := by
      dsimp only [c]
      field_simp [hR₀_pos.ne']
    rw [hcR] at hφ_le
    have hdiv : L v ≤ fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v + ε := by
      have hcomb : h * L v ≤ h * (fderiv ℝ φ (t₀, x₀) (1, 0) + inner ℝ p v + ε) := by linarith
      exact le_of_mul_le_mul_left hcomb hh_pos
    have hconj_le := (conjugate_toReal_eq_and_le hL hs p).1 v
    linarith
  by_contra hlt
  push Not at hlt
  set d := -(fderiv ℝ φ (t₀, x₀) (1, 0) +
    (conjugate (fun v => (L v : EReal)) (innerSL ℝ p)).toReal)
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hbad := hge_eps (d / 2) (half_pos hd_pos)
  dsimp only [d] at hbad
  linarith

/-- **Lagrangian-first form of Theorem 2.26** (`chapter2-HJ.tex`, lines 880–894):
For convex, superlinear `L : ℝⁿ → ℝ`, `H = L*`, and `K`-Lipschitz `g`, `(t, x) ↦ hopfLax L g x t`
is a viscosity solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem hopfLax_isViscositySolution_of_lagrangian {n : ℕ} {K : ℝ≥0}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g) :
    IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ _ D =>
        (AnalysisBase.Convex.conjugate (fun v => (L v : EReal))
          (innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))).toReal)
      (fun p => hopfLax L g p.2 p.1) :=
  ⟨hopfLax_isViscositySubsolution hL hs hg, hopfLax_isViscositySupersolution hL hs hg⟩

/-- **Theorem 2.26** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 880–894):
For a convex, superlinear Hamiltonian `H : ℝⁿ → ℝ` with Legendre transform `L = H*` and
`K`-Lipschitz initial datum `g : ℝⁿ → ℝ`, the Hopf–Lax function `(t, x) ↦ hopfLax L g x t` is a
viscosity solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ` with initial value
`hopfLax L g x 0 = g x`. -/
theorem hopfLax_isViscositySolution {n : ℕ} {K : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ConvexOn ℝ Set.univ H) (hs : Superlinear H) (hg : LipschitzWith K g) :
    let L : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun v => (AnalysisBase.Convex.conjugate (fun p => (H p : EReal)) (innerSL ℝ v)).toReal
    IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ _ D => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      (fun p => hopfLax L g p.2 p.1) ∧
    ∀ x, hopfLax L g x 0 = g x := by
  intro L
  have hL_conv : ConvexOn ℝ Set.univ L := convexOn_conjugate_of_superlinear hH hs
  have hL_sup : Superlinear L := superlinear_conjugate hH hs
  have hsol := hopfLax_isViscositySolution_of_lagrangian hL_conv hL_sup hg
  have hH_eq :
      (fun (_ : ℝ) (_ : E n) (D : E n →L[ℝ] ℝ) =>
        (AnalysisBase.Convex.conjugate (fun v => (L v : EReal))
          (innerSL ℝ ((InnerProductSpace.toDual ℝ (E n)).symm D))).toReal) =
      (fun _ _ D => H ((InnerProductSpace.toDual ℝ (E n)).symm D)) := by
    ext _ _ D
    rw [biconjugate_eq_of_superlinear hH hs, EReal.toReal_coe]
  rw [hH_eq] at hsol
  exact ⟨hsol, hopfLax_zero L g⟩

/-- **Theorem 2.26, in the book's direction, for Lipschitz data** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, label `thm: The Hopf--Lax formula`, `chapter2-HJ.tex`,
lines 880–925): for a convex, superlinear `H` with Legendre transform `L = H*` and a bounded,
`K`-Lipschitz initial datum `g`, every viscosity solution `u` of `∂_t u + H(D_x u) = 0` on
`(0, ∞) × ℝⁿ` with `u(0, ·) = g` that is Lipschitz in space and time on `[0, ∞) × ℝⁿ` is given by
the Hopf–Lax formula, and the infimum in it is a minimum: for `t > 0`,
`u(x, t) = min_y { t L((x - y)/t) + g(y) }`.

The book states this for `u₀ ∈ BUC(ℝⁿ)` and "the" viscosity solution, citing uniqueness. The
uniqueness the book proves for superlinear `H` is among Lipschitz solutions with data in
`BUC ∩ Lip` (Theorem 1.38 and the remark after it, `chapter1-HJ.tex`, lines 1911–1918,
`PDEBase.HamiltonJacobi.cauchy_unique_of_lipschitz`), which is the class used here. -/
theorem isViscositySolution_eq_hopfLax_of_lipschitz {n : ℕ} {K : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ConvexOn ℝ Set.univ H) (hs : Superlinear H) (hg : LipschitzWith K g)
    (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_lip : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n), |u (t, x) - u (s, y)| ≤ A * ‖x - y‖ + B * |t - s|)
    (hu_sol : IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ _ D => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D)) u)
    (hu_init : ∀ x, u (0, x) = g x) :
    let L : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun v => (AnalysisBase.Convex.conjugate (fun p => (H p : EReal)) (innerSL ℝ v)).toReal
    ∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      u (t, x) = hopfLax L g x t ∧
        IsLeast (Set.range fun y => t * L (t⁻¹ • (x - y)) + g y) (u (t, x)) := by
  intro L
  have hL_conv : ConvexOn ℝ Set.univ L := convexOn_conjugate_of_superlinear hH hs
  have hL_sup : Superlinear L := superlinear_conjugate hH hs
  have hv_sol := (hopfLax_isViscositySolution hH hs hg).1
  let H' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) → ℝ :=
    fun _ D => H ((InnerProductSpace.toDual ℝ (E n)).symm D)
  have hH_cont : Continuous H := continuousOn_univ.mp (hH.continuousOn isOpen_univ)
  have hnorm : ∀ D : E n →L[ℝ] ℝ, ‖(InnerProductSpace.toDual ℝ (E n)).symm D‖ = ‖D‖ :=
    fun D => LinearIsometryEquiv.norm_map _ D
  have hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : E n) (D : E n →L[ℝ] ℝ), ‖D‖ ≤ R → |H' x D| ≤ M := by
    intro R
    obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn
      hH_cont.continuousOn
    refine ⟨m, fun x D hD => ?_⟩
    have hmem : (InnerProductSpace.toDual ℝ (E n)).symm D ∈ closedBall (0 : E n) R := by
      rw [mem_closedBall_zero_iff, hnorm]; exact hD
    simpa [H', Real.norm_eq_abs] using hm _ hmem
  have hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H')
      (Set.univ ×ˢ Metric.ball (0 : E n →L[ℝ] ℝ) R) := by
    intro R _
    have hUC : UniformContinuousOn H (closedBall (0 : E n) R) :=
      (isCompact_closedBall (0 : E n) R).uniformContinuousOn_of_continuous hH_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hUC ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hUC ε hε
    refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
    have hmem : ∀ c : E n × (E n →L[ℝ] ℝ), c ∈ (Set.univ ×ˢ Metric.ball (0 : E n →L[ℝ] ℝ) R) →
        (InnerProductSpace.toDual ℝ (E n)).symm c.2 ∈ closedBall (0 : E n) R := by
      intro c hc
      rw [mem_closedBall_zero_iff, hnorm]
      exact (mem_ball_zero_iff.mp hc.2).le
    have hd : dist ((InnerProductSpace.toDual ℝ (E n)).symm a.2)
        ((InnerProductSpace.toDual ℝ (E n)).symm b.2) < δ := by
      rw [LinearIsometryEquiv.dist_map]
      exact lt_of_le_of_lt ((le_max_right _ _).trans (Prod.dist_eq (x := a) (y := b)).ge) hab
    exact hδ' _ (hmem a ha) _ (hmem b hb) hd
  -- The Hopf–Lax function is Lipschitz in space and time (Evans, §3.3.2, Lemma 2)
  have hG : ∀ K' : ℝ, ∃ M, ∀ q, K' * ‖q‖ - M ≤ L q := fun K' =>
    hL_sup.exists_bound hL_conv K'
  obtain ⟨M, hM⟩ := hG (K : ℝ)
  let C : ℝ := max M (L 0)
  have hC0 : L 0 ≤ C := le_max_right _ _
  have hC : ∀ z, (K : ℝ) * ‖z‖ - L z ≤ C := fun z => by
    have := hM z
    have : M ≤ C := le_max_left _ _
    linarith
  have hC_nonneg : 0 ≤ C := by
    have := hC 0
    simp only [norm_zero, mul_zero, zero_sub] at this
    linarith
  have hv_lip : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : E n, |hopfLax L g (t, x).2 (t, x).1 - hopfLax L g (s, y).2 (s, y).1| ≤
        A * ‖x - y‖ + B * |t - s| :=
    ⟨K, C, K.coe_nonneg, hC_nonneg, fun t ht s hs x y =>
      hopfLax_lipschitz hL_conv hG hg hC0 hC hs ht x y⟩
  have hu_sol' : ∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H' x p) u :=
    fun T _ => isViscositySolution_mono isOpen_Ioo (fun _ hr => hr.1) hu_sol
  have hv_sol' : ∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H' x p)
      (fun p => hopfLax L g p.2 p.1) :=
    fun T _ => isViscositySolution_mono isOpen_Ioo (fun _ hr => hr.1) hv_sol
  have heq := cauchy_unique_of_lipschitz (H := H') (g := g) (u := u)
    (v := fun p => hopfLax L g p.2 p.1) hH_bdd hH_buc hg_bdd hu_lip hv_lip hu_sol'
    hv_sol' hu_init (fun x => hopfLax_zero L g x)
  intro t ht x
  have hux : u (t, x) = hopfLax L g x t := heq t ht.le x
  refine ⟨hux, ?_⟩
  rw [hux]
  exact hopfLax_isLeast hL_conv hL_sup hg x ht

end PDEBase.HamiltonJacobi
