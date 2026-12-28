/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetTouching
import PDEBase.HamiltonJacobi.CellProblemExistence
import PDEBase.HamiltonJacobi.DoublingDerivatives
import PDEBase.HamiltonJacobi.ViscosityBasics

/-!
# The effective Hamiltonian as the large-time average of the Cauchy problem

This file formalizes Theorem 4.12 (`chapter-periodic.tex`, statement lines 804–819, first proof
lines 821–845) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*.

## Proof outline (the book's first proof)

1. If `v` is a periodic solution of the cell problem with constant `H̄(p)`, then
   `v(y) - H̄(p) t - ‖v‖∞` is a viscosity subsolution and `v(y) - H̄(p) t + ‖v‖∞` is a viscosity
   supersolution of `w_t + H(y, p + Dw) = 0`, with initial values below and above `w(0, ·) = 0`.
2. The comparison principle for the Cauchy problem gives
   `v(y) - H̄(p) t - ‖v‖∞ ≤ w(t, y) ≤ v(y) - H̄(p) t + ‖v‖∞`, hence
   `|w(t, y) + H̄(p) t| ≤ 2 ‖v‖∞`.
3. Dividing by `t` gives `w(t, y) / t → -H̄(p)` uniformly in `y`.

## The comparison principle used

The library's `viscosity_comparison` needs `H₀` Lipschitz in `p` and in `x`, which a coercive
Hamiltonian is not. Step 2 only compares an arbitrary bounded continuous subsolution (or
supersolution) with a function of the separated form `ψ(y) - c t` whose `ψ` is a bounded Lipschitz
static viscosity solution of `G(y, Dψ) = c`. For it, doubling the *space* variable alone suffices,
since the time derivative of the comparison function is the constant `-c`. This is proved in
`viscosity_comparison_of_static_lipschitz_supersolution`, by the method of
`staticViscosity_comparison_of_lipschitz_right`, for any `G` that is uniformly continuous on
`ℝⁿ × B(0, R)` for every `R`.

## Main declarations

* `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_supersolution`
* `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_subsolution`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le`
  (Theorem 4.12, the bound)
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian`
  (Theorem 4.12, the limit)
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Helper lemmas for Fréchet differentials and quadratic test functions -/

/-! ### Comparison with a separated Lipschitz supersolution -/

/-- **Comparison for the Cauchy problem with a separated Lipschitz supersolution** (the
comparison principle that the first proof of Tran's Theorem 4.12, `chapter-periodic.tex`,
lines 821–845, uses; modelled on `staticViscosity_comparison_of_lipschitz_right`, Remark 1.21,
item 3, `chapter1-HJ.tex`, lines 999–1017).

Let `G` be uniformly continuous on `ℝⁿ × B(0, R)` for every `R`, let `u` be a bounded viscosity
subsolution of `u_t + G(y, D_y u) = 0` on `(0, T) × ℝⁿ`, continuous on `[0, T] × ℝⁿ`, and let `ψ`
be a bounded Lipschitz static viscosity supersolution of `G(y, Dψ) = c`. If
`u(0, ·) ≤ ψ + C`, then `u(t, y) ≤ ψ(y) - c t + C` for `0 ≤ t < T`.

The gradient of a test function is a continuous linear functional, as in
`IsViscositySubsolution`, and is turned into a vector by the Riesz isomorphism
`InnerProductSpace.toDual`. The book compares two functions that are both time dependent; here
the second one is `ψ(y) - c t + C`, so only the space variable is doubled, and the time
derivative of the comparison function is the constant `-c`. -/
theorem viscosity_comparison_of_static_lipschitz_supersolution {n : ℕ} {L : ℝ≥0} {T c C : ℝ}
    (hT : 0 < T) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry G) (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_bdd : Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))
    (hψ_bdd : Bornology.IsBounded (range ψ)) (hψ_lip : LipschitzWith L ψ)
    (hu_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ y q => G y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hψ_sup : IsStaticViscositySupersolution univ (fun y _ q => G y q - c) ψ)
    (hinit : ∀ x, u (0, x) ≤ ψ x + C) :
    ∀ t ∈ Ico 0 T, ∀ x, u (t, x) ≤ ψ x - c * t + C := by
  intro t₁ ht₁ x₁
  by_contra hnot
  push Not at hnot
  set σ : ℝ := u (t₁, x₁) - (ψ x₁ - c * t₁ + C) with hσ_def
  have hσ_pos : 0 < σ := sub_pos.mpr hnot
  -- uniform bound for `u` and `ψ`
  obtain ⟨Mu, hMu⟩ := hu_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨Mv, hMv⟩ := hψ_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨M, hM_pos, hu_le_M, hψ_le_M⟩ :
      ∃ M : ℝ, 0 < M ∧ (∀ q ∈ Icc 0 T ×ˢ (univ : Set (Eu n)), |u q| ≤ M) ∧
        (∀ x, |ψ x| ≤ M) := by
    refine ⟨max (max Mu Mv) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun q hq => ?_,
      fun x => ?_⟩
    · have hx : u q ∈ closedBall (0 : ℝ) Mu := hMu ⟨q, hq, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      exact hx.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hx : ψ x ∈ closedBall (0 : ℝ) Mv := hMv ⟨x, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      exact hx.trans ((le_max_right _ _).trans (le_max_left _ _))
  set A : ℝ := 2 * M + |c| * T + |C| with hA_def
  have hA_pos : 0 < A := by
    have := abs_nonneg c; have := abs_nonneg C
    have : 0 ≤ |c| * T := by positivity
    linarith
  obtain ⟨s, hs_pos, hs_sq⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = A :=
    ⟨Real.sqrt A, Real.sqrt_pos.mpr hA_pos, Real.sq_sqrt hA_pos.le⟩
  -- the margin `η` and the uniform continuity modulus of `G` on the momentum ball
  set η : ℝ := σ / (8 * (T + 1)) with hη_def
  have hη_pos : 0 < η := by positivity
  have hηT : η * T ≤ σ / 8 := by
    have h : η * (T + 1) = σ / 8 := by rw [hη_def]; field_simp
    nlinarith
  let R_ball : ℝ := 2 * (L : ℝ) + 4
  have hR_ball_pos : 0 < R_ball := by dsimp [R_ball]; positivity
  obtain ⟨δ_H, hδ_H_pos, hδ_H⟩ :=
    Metric.uniformContinuousOn_iff.mp (hG_uc R_ball hR_ball_pos) (η / 2) (half_pos hη_pos)
  -- the penalization parameter `ε`
  obtain ⟨ε, hε_pos, hε_le_1, hε_le_2, hε_le_3, hε_le_4, hε_le_5, hε_le_6⟩ :
      ∃ ε : ℝ, 0 < ε ∧
        ε ≤ σ / (16 * (1 + ‖x₁‖ ^ 2)) ∧
        ε ≤ (1 / (2 * s + 1)) ^ 2 ∧
        ε ≤ δ_H / (s + 1) ∧
        ε ≤ (δ_H / (4 * s + 1)) ^ 2 ∧
        ε ≤ 1 ∧
        ε ≤ σ / ((L : ℝ) ^ 2 + 1) := by
    refine ⟨min (σ / (16 * (1 + ‖x₁‖ ^ 2)))
      (min ((1 / (2 * s + 1)) ^ 2)
        (min (δ_H / (s + 1)) (min ((δ_H / (4 * s + 1)) ^ 2)
          (min 1 (σ / ((L : ℝ) ^ 2 + 1)))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · positivity
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- the time penalization `κ exp (λ (t - T))`
  set κ : ℝ := A + 1 with hκ_def
  have hκ_pos : 0 < κ := by linarith
  have hd_pos : 0 < T - t₁ := sub_pos.mpr ht₁.2
  set lam : ℝ := 8 * κ / (σ * (T - t₁)) with hlam_def
  have hlam_pos : 0 < lam := by positivity
  have hκexp : κ * Real.exp (lam * (t₁ - T)) ≤ σ / 8 := by
    have h1 : lam * (T - t₁) < Real.exp (lam * (T - t₁)) := by
      have := Real.add_one_le_exp (lam * (T - t₁)); linarith
    have h2 : Real.exp (lam * (t₁ - T)) = (Real.exp (lam * (T - t₁)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have h3 : lam * (T - t₁) = 8 * κ / σ := by
      rw [hlam_def]; field_simp
    have h4 : 0 < Real.exp (lam * (T - t₁)) := Real.exp_pos _
    rw [h2, ← div_eq_mul_inv, div_le_iff₀ h4]
    have h1' : 8 * κ / σ < Real.exp (lam * (T - t₁)) := by rw [← h3]; exact h1
    have h5 : σ / 8 * (8 * κ / σ) = κ := by field_simp
    have h6 := mul_lt_mul_of_pos_left h1' (by positivity : 0 < σ / 8)
    linarith
  let g : ℝ → ℝ := fun t => (η - c) * t + κ * Real.exp (lam * (t - T))
  -- the doubled function
  let Φ : ℝ × Eu n × Eu n → ℝ := fun q =>
    u (q.1, q.2.1) - ψ q.2.2 - ‖q.2.1 - q.2.2‖ ^ 2 / ε ^ 2 - ε * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)
      - C - g q.1
  -- a bound valid on `[0, T]`
  have hΦ_le : ∀ q : ℝ × Eu n × Eu n, q.1 ∈ Icc 0 T →
      Φ q + ‖q.2.1 - q.2.2‖ ^ 2 / ε ^ 2 + ε * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)
        + η * q.1 + κ * Real.exp (lam * (q.1 - T)) ≤ A := by
    intro q hq
    have h1 := (abs_le.mp (hu_le_M (q.1, q.2.1) ⟨hq, trivial⟩)).2
    have h2 := (abs_le.mp (hψ_le_M q.2.2)).1
    have h4 : c * q.1 ≤ |c| * T := by
      calc c * q.1 ≤ |c| * q.1 := mul_le_mul_of_nonneg_right (le_abs_self c) hq.1
        _ ≤ |c| * T := mul_le_mul_of_nonneg_left hq.2 (abs_nonneg c)
    have h5 : -C ≤ |C| := neg_le_abs C
    dsimp only [Φ, g]
    rw [hA_def]
    linarith
  have hexp_pos : ∀ t, 0 < κ * Real.exp (lam * (t - T)) := fun t => by positivity
  -- the reference point
  have hP₁ : σ / 2 ≤ Φ (t₁, x₁, x₁) := by
    have h0 : ‖x₁ - x₁‖ ^ 2 / ε ^ 2 = 0 := by simp
    have h1 : ε * (16 * (1 + ‖x₁‖ ^ 2)) ≤ σ := by
      have h := mul_le_mul_of_nonneg_right hε_le_1 (by positivity : 0 ≤ 16 * (1 + ‖x₁‖ ^ 2))
      rwa [div_mul_cancel₀ _ (by positivity : (16 : ℝ) * (1 + ‖x₁‖ ^ 2) ≠ 0)] at h
    have h2 : η * t₁ ≤ η * T := mul_le_mul_of_nonneg_left ht₁.2.le hη_pos.le
    have h3 := hκexp
    dsimp only [Φ, g]
    simp only [h0]
    linarith only [hσ_def, h1, h2, h3, hηT, hε_pos, hσ_pos]
  -- the maximum of `Φ` on a compact set
  set R : ℝ := Real.sqrt (A / ε) + ‖x₁‖ + 1 with hR_def
  have hR_pos : 0 < R := by positivity
  let K : Set (ℝ × Eu n × Eu n) :=
    Icc 0 T ×ˢ (closedBall (0 : Eu n) R ×ˢ closedBall (0 : Eu n) R)
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R))
  have hx₁R : ‖x₁‖ ≤ R := by
    have := Real.sqrt_nonneg (A / ε); rw [hR_def]; linarith
  have hP₁K : (t₁, x₁, x₁) ∈ K :=
    ⟨⟨ht₁.1, ht₁.2.le⟩, mem_closedBall_zero_iff.mpr hx₁R, mem_closedBall_zero_iff.mpr hx₁R⟩
  have hΦ_cont : ContinuousOn Φ K := by
    have hu' : ContinuousOn (fun q : ℝ × Eu n × Eu n => u (q.1, q.2.1)) K :=
      hu_cont.comp (continuousOn_fst.prodMk (continuous_fst.comp continuous_snd).continuousOn)
        (fun q hq => ⟨hq.1, trivial⟩)
    have hψ' : Continuous (fun q : ℝ × Eu n × Eu n => ψ q.2.2) :=
      hψ_lip.continuous.comp (continuous_snd.comp continuous_snd)
    have hrest : Continuous (fun q : ℝ × Eu n × Eu n =>
        ‖q.2.1 - q.2.2‖ ^ 2 / ε ^ 2 + ε * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) + C + g q.1) := by
      simp only [g]
      fun_prop
    have hΦ_eq : Φ = fun q => u (q.1, q.2.1) - ψ q.2.2 -
        (‖q.2.1 - q.2.2‖ ^ 2 / ε ^ 2 + ε * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) + C + g q.1) := by
      funext q; simp only [Φ]; ring
    rw [hΦ_eq]
    exact (hu'.sub hψ'.continuousOn).sub hrest.continuousOn
  obtain ⟨⟨tb, xb, yb⟩, hqK, hmaxK⟩ := hK_comp.exists_isMaxOn ⟨_, hP₁K⟩ hΦ_cont
  have hmax : ∀ q : ℝ × Eu n × Eu n, q.1 ∈ Icc 0 T → Φ q ≤ Φ (tb, xb, yb) := by
    intro q hq
    by_cases hmem : q ∈ K
    · exact hmaxK hmem
    · have hbig : A < ε * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) := by
        have hnot_both : ¬ (‖q.2.1‖ ≤ R ∧ ‖q.2.2‖ ≤ R) := by
          intro hh
          exact hmem ⟨hq, mem_closedBall_zero_iff.mpr hh.1, mem_closedBall_zero_iff.mpr hh.2⟩
        have hRsq : A / ε ≤ R ^ 2 := by
          have h1 : Real.sqrt (A / ε) ≤ R := by rw [hR_def]; linarith [norm_nonneg x₁]
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rwa [Real.sq_sqrt (by positivity)] at this
        have hε_mul : A ≤ ε * R ^ 2 := by
          have := mul_le_mul_of_nonneg_left hRsq hε_pos.le
          rwa [mul_div_cancel₀ _ hε_pos.ne'] at this
        by_cases hxR : ‖q.2.1‖ ≤ R
        · have hyR : R < ‖q.2.2‖ := lt_of_not_ge fun hy => hnot_both ⟨hxR, hy⟩
          have h1 : R ^ 2 < ‖q.2.2‖ ^ 2 := pow_lt_pow_left₀ hyR hR_pos.le two_ne_zero
          have h2 := mul_lt_mul_of_pos_left h1 hε_pos
          have h3 := mul_nonneg hε_pos.le (sq_nonneg ‖q.2.1‖)
          linarith only [h2, h3, hε_mul]
        · have hxR' : R < ‖q.2.1‖ := lt_of_not_ge hxR
          have h1 : R ^ 2 < ‖q.2.1‖ ^ 2 := pow_lt_pow_left₀ hxR' hR_pos.le two_ne_zero
          have h2 := mul_lt_mul_of_pos_left h1 hε_pos
          have h3 := mul_nonneg hε_pos.le (sq_nonneg ‖q.2.2‖)
          linarith only [h2, h3, hε_mul]
      have h1 := hΦ_le q hq
      have h2 : 0 ≤ ‖q.2.1 - q.2.2‖ ^ 2 / ε ^ 2 := by positivity
      have h3 : 0 ≤ η * q.1 := mul_nonneg hη_pos.le hq.1
      have h4 := hexp_pos q.1
      have h5 : Φ q < 0 := by linarith only [h1, h2, h3, h4, hbig]
      have h6 : σ / 2 ≤ Φ (tb, xb, yb) := hP₁.trans (hmaxK hP₁K)
      linarith only [h5, h6, hσ_pos]
  have hΦb : σ / 2 ≤ Φ (tb, xb, yb) := hP₁.trans (hmax _ ⟨ht₁.1, ht₁.2.le⟩)
  have htb : tb ∈ Icc 0 T := hqK.1
  have hbound := hΦ_le (tb, xb, yb) htb
  have hquad_nn : 0 ≤ ‖xb - yb‖ ^ 2 / ε ^ 2 := by positivity
  have hpen_nn : 0 ≤ ε * (‖xb‖ ^ 2 + ‖yb‖ ^ 2) := by positivity
  have hηt_nn : 0 ≤ η * tb := mul_nonneg hη_pos.le htb.1
  have hexp_b := hexp_pos tb
  have htbT : tb ≠ T := by
    intro h
    subst h
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hbound
    have : 0 ≤ η * tb := hηt_nn
    linarith only [hbound, this, hquad_nn, hpen_nn, hΦb, hσ_pos, hκ_def]
  have htbT' : tb < T := lt_of_le_of_ne htb.2 htbT
  -- the quantitative bounds from the maximum
  have hstep1 : ‖xb - yb‖ ^ 2 / ε ^ 2 + ε * (‖xb‖ ^ 2 + ‖yb‖ ^ 2) ≤ A := by
    linarith only [hbound, hΦb, hσ_pos, hηt_nn, hexp_b]
  have hdiff_le : ‖xb - yb‖ ≤ s * ε := by
    have hsq : ‖xb - yb‖ ^ 2 ≤ (s * ε) ^ 2 := by
      have h1 : ‖xb - yb‖ ^ 2 / ε ^ 2 ≤ A := by linarith only [hstep1, hpen_nn]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hε_pos.ne')] at h2
      have h3 : (s * ε) ^ 2 = A * ε ^ 2 := by rw [mul_pow, hs_sq]
      linarith only [h2, h3]
    nlinarith only [hsq, norm_nonneg (xb - yb), mul_nonneg hs_pos.le hε_pos.le]
  have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsε_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hxb_le : ‖xb‖ ≤ s / Real.sqrt ε := by
    have hsq : ‖xb‖ ^ 2 ≤ (s / Real.sqrt ε) ^ 2 := by
      have h1 : ε * ‖xb‖ ^ 2 ≤ A := by
        have hnn2 : 0 ≤ ε * ‖yb‖ ^ 2 := by positivity
        linarith only [hstep1, hquad_nn, hnn2]
      have h2 : (s / Real.sqrt ε) ^ 2 = A / ε := by rw [div_pow, hsε_sq, hs_sq]
      rw [h2, le_div_iff₀ hε_pos]
      linarith only [h1]
    nlinarith only [hsq, norm_nonneg xb, div_nonneg hs_pos.le hsε_pos.le]
  have hyb_le : ‖yb‖ ≤ s / Real.sqrt ε := by
    have hsq : ‖yb‖ ^ 2 ≤ (s / Real.sqrt ε) ^ 2 := by
      have h1 : ε * ‖yb‖ ^ 2 ≤ A := by
        have hnn2 : 0 ≤ ε * ‖xb‖ ^ 2 := by positivity
        linarith only [hstep1, hquad_nn, hnn2]
      have h2 : (s / Real.sqrt ε) ^ 2 = A / ε := by rw [div_pow, hsε_sq, hs_sq]
      rw [h2, le_div_iff₀ hε_pos]
      linarith only [h1]
    nlinarith only [hsq, norm_nonneg yb, div_nonneg hs_pos.le hsε_pos.le]
  have hε_eq : ε * (s / Real.sqrt ε) = s * Real.sqrt ε := by
    calc ε * (s / Real.sqrt ε) = Real.sqrt ε ^ 2 * (s / Real.sqrt ε) := by rw [hsε_sq]
      _ = s * Real.sqrt ε := by field_simp
  have hεx_le : ε * ‖xb‖ ≤ s * Real.sqrt ε := by
    have := mul_le_mul_of_nonneg_left hxb_le hε_pos.le
    linarith only [this, hε_eq]
  have hεy_le : ε * ‖yb‖ ≤ s * Real.sqrt ε := by
    have := mul_le_mul_of_nonneg_left hyb_le hε_pos.le
    linarith only [this, hε_eq]
  have h2s_le : 2 * s * Real.sqrt ε ≤ 1 := by
    have hsε_le : Real.sqrt ε ≤ 1 / (2 * s + 1) := by
      have h := Real.sqrt_le_sqrt hε_le_2
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * s + 1))] at h
    have h1 : 2 * s * Real.sqrt ε ≤ 2 * s * (1 / (2 * s + 1)) :=
      mul_le_mul_of_nonneg_left hsε_le (by positivity)
    have h2 : 2 * s * (1 / (2 * s + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity : 0 < 2 * s + 1)]
      linarith only
    exact h1.trans h2
  -- the doubling inequality in `y`: `‖xb - yb‖ / ε² ≤ L + 1`
  have hratio_le : ‖xb - yb‖ / ε ^ 2 ≤ (L : ℝ) + 1 := by
    have h1 := hmax (tb, xb, xb) htb
    dsimp only [Φ] at h1
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at h1
    have hψ_diff : ψ xb - ψ yb ≤ (L : ℝ) * ‖xb - yb‖ := by
      have hlip := lipschitzWith_iff_dist_le_mul.mp hψ_lip xb yb
      rw [Real.dist_eq, dist_eq_norm] at hlip
      exact (abs_le.mp hlip).2
    have hquad : ε * (‖xb‖ ^ 2 - ‖yb‖ ^ 2) ≤ 2 * s * Real.sqrt ε * ‖xb - yb‖ := by
      have htri : ‖xb‖ - ‖yb‖ ≤ ‖xb - yb‖ := norm_sub_norm_le xb yb
      have hdiff_sq : ‖xb‖ ^ 2 - ‖yb‖ ^ 2 ≤ ‖xb - yb‖ * (‖xb‖ + ‖yb‖) := by
        have := mul_le_mul_of_nonneg_right htri (by positivity : 0 ≤ ‖xb‖ + ‖yb‖)
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left hdiff_sq hε_pos.le
      have hsum : ε * (‖xb‖ + ‖yb‖) ≤ 2 * s * Real.sqrt ε := by
        linarith only [hεx_le, hεy_le]
      have h2 := mul_le_mul_of_nonneg_left hsum (norm_nonneg (xb - yb))
      linarith only [hmul, h2]
    have hsq_le : ‖xb - yb‖ ^ 2 / ε ^ 2 ≤ ((L : ℝ) + 1) * ‖xb - yb‖ := by
      have h3 := mul_le_mul_of_nonneg_right h2s_le (norm_nonneg (xb - yb))
      linarith only [h1, hψ_diff, hquad, h3]
    by_cases hzero : ‖xb - yb‖ = 0
    · rw [hzero, zero_div]
      positivity
    · have hpos : 0 < ‖xb - yb‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hmul : (‖xb - yb‖ / ε ^ 2) * ‖xb - yb‖ ≤ ((L : ℝ) + 1) * ‖xb - yb‖ := by
        have heq : (‖xb - yb‖ / ε ^ 2) * ‖xb - yb‖ = ‖xb - yb‖ ^ 2 / ε ^ 2 := by ring
        linarith only [hsq_le, heq]
      exact le_of_mul_le_mul_right hmul hpos
  -- the case `tb = 0` is excluded by the initial condition
  rcases htb.1.eq_or_lt with htb0 | htb0
  · exfalso
    rw [← htb0] at hΦb
    have hr : ‖xb - yb‖ ^ 2 / ε ^ 2 = (‖xb - yb‖ / ε) ^ 2 := by rw [div_pow]
    have hψ_diff : ψ xb - ψ yb ≤ (L : ℝ) * ‖xb - yb‖ := by
      have hlip := lipschitzWith_iff_dist_le_mul.mp hψ_lip xb yb
      rw [Real.dist_eq, dist_eq_norm] at hlip
      exact (abs_le.mp hlip).2
    have hinit' := hinit xb
    have hg0 : 0 < κ * Real.exp (lam * (0 - T)) := hexp_pos 0
    dsimp only [Φ, g] at hΦb
    have hρ : ‖xb - yb‖ = (‖xb - yb‖ / ε) * ε := by field_simp
    have hsqρ := sq_nonneg (‖xb - yb‖ / ε - (L : ℝ) * ε / 2)
    have hLε : (L : ℝ) ^ 2 * ε ^ 2 ≤ σ := by
      have h1 : (L : ℝ) ^ 2 * ε ≤ σ := by
        have := mul_le_mul_of_nonneg_left hε_le_6 (sq_nonneg (L : ℝ))
        have h2 : (L : ℝ) ^ 2 * (σ / ((L : ℝ) ^ 2 + 1)) ≤ σ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith only [hσ_pos, sq_nonneg (L : ℝ)]
        linarith only [this, h2]
      have h3 : (L : ℝ) ^ 2 * ε ^ 2 ≤ (L : ℝ) ^ 2 * ε := by
        have : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_le_5]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
      linarith only [h1, h3]
    set ρ := ‖xb - yb‖ / ε with hρ_def
    have hL_term : (L : ℝ) * ‖xb - yb‖ = (L : ℝ) * ε * ρ := by rw [hρ]; ring
    nlinarith only [hΦb, hinit', hψ_diff, hr, hL_term, hsqρ, hLε, hσ_pos, hpen_nn, hg0]
  -- the interior case: test the sub- and supersolution inequalities
  set a : Eu n := (2 / ε ^ 2) • (xb - yb) + (2 * ε) • xb with ha_def
  set b : Eu n := (2 / ε ^ 2) • (xb - yb) - (2 * ε) • yb with hb_def
  have hb_mem : b ∈ AnalysisBase.Convex.frechetSubdiff ψ yb := by
    refine AnalysisBase.Convex.mem_frechetSubdiff_of_hasFDerivAt_isMin
      (hasFDerivAt_doubling_y ε xb yb) fun y => ?_
    have h := hmax (tb, xb, y) htb
    dsimp only [Φ] at h
    linarith only [h]
  have hsup : 0 ≤ G yb b - c := hψ_sup.nonneg trivial hb_mem
  let φ : ℝ × Eu n → ℝ := fun q => ‖q.2 - yb‖ ^ 2 / ε ^ 2 + ε * ‖q.2‖ ^ 2 + g q.1
  have hφ_smooth : ContDiff ℝ 1 φ := by
    have h1 : ContDiff ℝ 1 (fun q : ℝ × Eu n => ‖q.2 - yb‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)
    have h2 : ContDiff ℝ 1 (fun q : ℝ × Eu n => ‖q.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_snd
    have h3 : ContDiff ℝ 1 (fun q : ℝ × Eu n => g q.1) :=
      (contDiff_const.mul contDiff_fst).add (contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))))
    exact ((h1.div_const _).add (contDiff_const.mul h2)).add h3
  have hloc : IsLocalMax (fun q => u q - φ q) (tb, xb) := by
    have hmem : Ioo 0 T ×ˢ (univ : Set (Eu n)) ∈ 𝓝 (tb, xb) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨htb0, htbT'⟩, trivial⟩
    filter_upwards [hmem] with q hq
    have h := hmax (q.1, q.2, yb) ⟨hq.1.1.le, hq.1.2.le⟩
    dsimp only [Φ] at h
    simp only [Prod.mk.eta] at h
    show u q - φ q ≤ u (tb, xb) - φ (tb, xb)
    simp only [φ]
    linarith only [h]
  set g' : ℝ := (η - c) + κ * (Real.exp (lam * (tb - T)) * lam) with hg'_def
  have hg_deriv : HasDerivAt g g' tb := by
    have h1 := ((hasDerivAt_id tb).const_mul (η - c))
    have h2 := ((((hasDerivAt_id tb).sub_const T).const_mul lam).exp).const_mul κ
    refine HasDerivAt.congr_deriv (h1.add h2) ?_
    simp only [id, mul_one, hg'_def]
  have hφ_fderiv : HasFDerivAt φ
      ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n)) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp
          (ContinuousLinearMap.fst ℝ ℝ (Eu n))) (tb, xb) := by
    have hx := (hasFDerivAt_doubling_x ε xb yb).comp (tb, xb)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Eu n) (p := (tb, xb)))
    have ht := hg_deriv.hasFDerivAt.comp (tb, xb)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Eu n) (p := (tb, xb)))
    exact hx.add ht
  have hsymm : (InnerProductSpace.toDual ℝ (Eu n)).symm (innerSL ℝ a) = a := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  have hsub : g' + G xb a ≤ 0 := by
    have h := hu_sub φ hφ_smooth tb ⟨htb0, htbT'⟩ xb (hloc.isLocalMaxOn _)
    rw [hφ_fderiv.fderiv] at h
    have e1 : ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n)) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp
          (ContinuousLinearMap.fst ℝ ℝ (Eu n))) (1, 0) = g' := by simp
    have e2 : ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n)) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp
          (ContinuousLinearMap.fst ℝ ℝ (Eu n))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Eu n)) = innerSL ℝ a := by
      ext w; simp
    beta_reduce at h
    rw [e1, e2, hsymm] at h
    exact h
  have hg'_ge : η - c ≤ g' := by
    have : 0 < κ * (Real.exp (lam * (tb - T)) * lam) := by positivity
    rw [hg'_def]; linarith only [this]
  -- the momenta lie in the ball and are close
  have hp₀_norm : ‖(2 / ε ^ 2) • (xb - yb)‖ ≤ 2 * (L : ℝ) + 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 / ε ^ 2)]
    have heq : 2 / ε ^ 2 * ‖xb - yb‖ = 2 * (‖xb - yb‖ / ε ^ 2) := by ring
    linarith only [hratio_le, heq]
  have hx_s : ‖(2 * ε) • xb‖ = 2 * ε * ‖xb‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hy_s : ‖(2 * ε) • yb‖ = 2 * ε * ‖yb‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have ha_ball : a ∈ ball (0 : Eu n) R_ball := by
    rw [mem_ball_zero_iff]
    have htri : ‖a‖ ≤ ‖(2 / ε ^ 2) • (xb - yb)‖ + ‖(2 * ε) • xb‖ := norm_add_le _ _
    dsimp only [R_ball]
    linarith only [htri, hx_s, hp₀_norm, hεx_le, h2s_le]
  have hb_ball : b ∈ ball (0 : Eu n) R_ball := by
    rw [mem_ball_zero_iff]
    have htri : ‖b‖ ≤ ‖(2 / ε ^ 2) • (xb - yb)‖ + ‖(2 * ε) • yb‖ := norm_sub_le _ _
    dsimp only [R_ball]
    linarith only [htri, hy_s, hp₀_norm, hεy_le, h2s_le]
  have hdist_xy : dist yb xb < δ_H := by
    rw [dist_comm, dist_eq_norm]
    have h1 : s * ε ≤ s * (δ_H / (s + 1)) := mul_le_mul_of_nonneg_left hε_le_3 hs_pos.le
    have h2 : s * (δ_H / (s + 1)) < δ_H := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < s + 1)]
      nlinarith only [hs_pos, hδ_H_pos]
    linarith only [hdiff_le, h1, h2]
  have hdist_ba : dist b a < δ_H := by
    rw [dist_eq_norm]
    have hba_eq : b - a = -((2 * ε) • xb + (2 * ε) • yb) := by
      rw [ha_def, hb_def]; abel
    have hba_norm : ‖b - a‖ ≤ 4 * s * Real.sqrt ε := by
      rw [hba_eq, norm_neg]
      have htri := norm_add_le ((2 * ε) • xb) ((2 * ε) • yb)
      linarith only [htri, hx_s, hy_s, hεx_le, hεy_le]
    have hsε_le : Real.sqrt ε ≤ δ_H / (4 * s + 1) := by
      have h := Real.sqrt_le_sqrt hε_le_4
      rwa [Real.sqrt_sq (by positivity : 0 ≤ δ_H / (4 * s + 1))] at h
    have h1 : 4 * s * Real.sqrt ε ≤ 4 * s * (δ_H / (4 * s + 1)) :=
      mul_le_mul_of_nonneg_left hsε_le (by positivity)
    have h2 : 4 * s * (δ_H / (4 * s + 1)) < δ_H := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 4 * s + 1)]
      nlinarith only [hs_pos, hδ_H_pos]
    linarith only [hba_norm, h1, h2]
  have hclose : |G yb b - G xb a| < η / 2 := by
    have hdist_prod : dist (yb, b) (xb, a) < δ_H := by
      rw [Prod.dist_eq]
      exact max_lt hdist_xy hdist_ba
    have h := hδ_H (yb, b) ⟨trivial, hb_ball⟩ (xb, a) ⟨trivial, ha_ball⟩ hdist_prod
    simpa [Real.dist_eq] using h
  have := (abs_lt.mp hclose).2
  linarith only [hsub, hg'_ge, hsup, this, hη_pos]

/-! ### Comparison with a separated Lipschitz subsolution, by negation -/

/-- **Comparison for the Cauchy problem with a separated Lipschitz subsolution** (the mirror
image of `viscosity_comparison_of_static_lipschitz_supersolution`, for the lower bound in the
first proof of Tran's Theorem 4.12, `chapter-periodic.tex`, lines 821–845).

If `u` is a bounded viscosity supersolution of `u_t + G(y, D_y u) = 0` on `(0, T) × ℝⁿ`,
continuous on `[0, T] × ℝⁿ`, `ψ` is a bounded Lipschitz static viscosity subsolution of
`G(y, Dψ) = c`, and `ψ - C ≤ u(0, ·)`, then `ψ(y) - c t - C ≤ u(t, y)` for `0 ≤ t < T`. It is
the previous theorem applied to `-u`, `-ψ` and `G̃(y, q) = -G(y, -q)`. -/
theorem viscosity_comparison_of_static_lipschitz_subsolution {n : ℕ} {L : ℝ≥0} {T c C : ℝ}
    (hT : 0 < T) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry G) (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_bdd : Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))
    (hψ_bdd : Bornology.IsBounded (range ψ)) (hψ_lip : LipschitzWith L ψ)
    (hu_sup : IsViscositySupersolution (Ioo 0 T)
      (fun _ y q => G y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hψ_sub : IsStaticViscositySubsolution univ (fun y _ q => G y q - c) ψ)
    (hinit : ∀ x, ψ x - C ≤ u (0, x)) :
    ∀ t ∈ Ico 0 T, ∀ x, ψ x - c * t - C ≤ u (t, x) := by
  let G' : Eu n → Eu n → ℝ := fun y q => -G y (-q)
  have hG'_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry G') (univ ×ˢ ball (0 : Eu n) R) := by
    intro R hR
    have hneg : UniformContinuous (fun q : Eu n × Eu n => (q.1, -q.2)) :=
      uniformContinuous_fst.prodMk uniformContinuous_snd.neg
    have hcomp : UniformContinuousOn (fun q : Eu n × Eu n => G q.1 (-q.2))
        (univ ×ˢ ball (0 : Eu n) R) := by
      refine (hG_uc R hR).comp hneg.uniformContinuousOn fun q hq => ?_
      refine ⟨trivial, ?_⟩
      simpa [mem_ball_zero_iff] using hq.2
    exact uniformContinuous_neg.comp_uniformContinuousOn hcomp
  have hneg_bdd : ∀ {α : Type} (f : α → ℝ) (S : Set α),
      Bornology.IsBounded (f '' S) → Bornology.IsBounded ((fun a => -f a) '' S) := by
    intro α f S hS
    obtain ⟨M, hM⟩ := hS.subset_closedBall (0 : ℝ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := hM ⟨x, hx, rfl⟩
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using h
  have hψ'_bdd : Bornology.IsBounded (range fun x => -ψ x) := by
    have := hneg_bdd ψ univ (by simpa using hψ_bdd)
    simpa using this
  have hψ'_lip : LipschitzWith L (fun x => -ψ x) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simpa [Real.dist_eq, abs_sub_comm] using lipschitzWith_iff_dist_le_mul.mp hψ_lip a b
  have hu'_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ y q => G' y ((InnerProductSpace.toDual ℝ (Eu n)).symm q)) (fun q => -u q) := by
    intro φ hφ t₀ ht x₀ hmax
    have hmin : IsLocalMinOn (fun p => u p - (fun p => -φ p) p) (Ioo 0 T ×ˢ univ) (t₀, x₀) := by
      filter_upwards [hmax] with p hp
      linarith only [hp]
    have h := hu_sup (fun p => -φ p) hφ.neg t₀ ht x₀ hmin
    beta_reduce at h
    rw [fderiv_fun_neg] at h
    simp only [neg_apply, ContinuousLinearMap.neg_comp, map_neg] at h
    simp only [G']
    linarith only [h]
  have hψ'_sup : IsStaticViscositySupersolution univ (fun y _ q => G' y q - (-c))
      (fun x => -ψ x) := by
    rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro y _ q hq
    have hsup' : -q ∈ AnalysisBase.Convex.frechetSuperdiff ψ y := by
      rw [AnalysisBase.Convex.mem_frechetSuperdiff]
      rw [AnalysisBase.Convex.mem_frechetSubdiff] at hq
      have hp' : AnalysisBase.Convex.IsSubgradient (fun y => -ψ y) y (- -q) := by
        simpa [Pi.neg_def] using hq
      exact (AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg ψ y (-q)).mpr hp'
    have h := hψ_sub.le_zero trivial hsup'
    simp only [G'] at h ⊢
    linarith only [h]
  intro t ht x
  have h := viscosity_comparison_of_static_lipschitz_supersolution (C := C) hT hG'_uc
    (u := fun q => -u q) (ψ := fun x => -ψ x) hu_cont.neg
    (by simpa using hneg_bdd u _ hu_bdd) hψ'_bdd hψ'_lip hu'_sub hψ'_sup
    (fun x => by have := hinit x; linarith only [this]) t ht x
  linarith only [h]

/-! ### Theorem 4.12 -/

private lemma uniformContinuousOn_shift {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) :
    ∀ R > 0, UniformContinuousOn (Function.uncurry fun y q => H y (p + q))
      (univ ×ˢ ball (0 : Eu n) R) := by
  intro R hR
  have hshift : UniformContinuous (fun z : Eu n × Eu n => (z.1, p + z.2)) :=
    uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
  refine (hH.uniformContinuousOn_ball (R + ‖p‖)).comp hshift.uniformContinuousOn ?_
  rintro ⟨y, q⟩ ⟨-, hq⟩
  refine ⟨trivial, ?_⟩
  rw [mem_ball_zero_iff] at hq ⊢
  have := norm_add_le p q
  simp only at hq ⊢
  linarith

/-- **Theorem 4.12, the bound** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-periodic.tex`, statement lines 804–819, first proof lines 821–845).

Let `H` be continuous, periodic and coercive, `p ∈ ℝⁿ`, and let `w` be a viscosity solution of
`w_t + H(y, p + Dw) = 0` on `(0, ∞) × ℝⁿ` with `w(0, ·) = 0`, bounded and continuous on
`[0, T] × ℝⁿ` for every `T`. Then `|w(t, y) + H̄(p) t| ≤ 2 ‖v‖∞` for every `t ≥ 0`, `y`, and every
periodic solution `v` of the cell problem at `p`, where `M` bounds `|v|`.

The book also asks `w` to be uniformly continuous on `[0, T] × ℝⁿ`; the comparison proved here
does not use it, so the statement is stronger. The spatial gradient of a test function is a
continuous linear functional, as in `IsViscositySolution`, and `H` is applied to the
corresponding vector, through `InnerProductSpace.toDual`. -/
theorem IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
    (hw_cont : ∀ T, ContinuousOn w (Icc 0 T ×ˢ univ))
    (hw_bdd : ∀ T, Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))
    (hw0 : ∀ y, w (0, y) = 0)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : Continuous v) (hv_per : IsPeriodic v)
    (hv : IsCellSolution H p (effectiveHamiltonian hH p) v) {M : ℝ} (hM : ∀ y, |v y| ≤ M) :
    ∀ t, 0 ≤ t → ∀ y, |w (t, y) + effectiveHamiltonian hH p * t| ≤ 2 * M := by
  intro t ht y
  obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution p _ hv_cont hv.1
  have hbdd := isBounded_range_of_periodic hv_cont hv_per
  have hT : 0 < t + 1 := by linarith
  have htT : t ∈ Ico 0 (t + 1) := ⟨ht, by linarith⟩
  have hsub : IsViscositySubsolution (Ioo 0 (t + 1))
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q)) w :=
    isViscositySubsolution_mono isOpen_Ioo Ioo_subset_Ioi_self hw.1
  have hsup : IsViscositySupersolution (Ioo 0 (t + 1))
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q)) w :=
    isViscositySupersolution_mono isOpen_Ioo Ioo_subset_Ioi_self hw.2
  have hM' : ∀ x, -M ≤ v x ∧ v x ≤ M := fun x => abs_le.mp (hM x)
  have hup := viscosity_comparison_of_static_lipschitz_supersolution (C := M) hT
    (uniformContinuousOn_shift hH p) (hw_cont (t + 1)) (hw_bdd (t + 1)) hbdd hL hsub hv.2
    (fun x => by rw [hw0 x]; linarith only [(hM' x).1]) t htT y
  have hlow := viscosity_comparison_of_static_lipschitz_subsolution (C := M) hT
    (uniformContinuousOn_shift hH p) (hw_cont (t + 1)) (hw_bdd (t + 1)) hbdd hL hsup hv.1
    (fun x => by rw [hw0 x]; linarith only [(hM' x).2]) t htT y
  rw [abs_le]
  constructor <;> linarith only [hup, hlow, hM' y]

/-- **Theorem 4.12, the limit** (Tran, `chapter-periodic.tex`, statement lines 804–819):
under the hypotheses of `abs_add_effectiveHamiltonian_mul_le`, `w(t, y) / t → -H̄(p)` as
`t → ∞`, uniformly in `y`. -/
theorem IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
    (hw_cont : ∀ T, ContinuousOn w (Icc 0 T ×ˢ univ))
    (hw_bdd : ∀ T, Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))
    (hw0 : ∀ y, w (0, y) = 0) :
    TendstoUniformly (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) => w (t, y) / t)
      (fun _ => -effectiveHamiltonian hH p) atTop := by
  obtain ⟨v, hv_cont, hv_per, hv⟩ := isCellConstant_effectiveHamiltonian hH p
  obtain ⟨M, hM⟩ := (isBounded_range_of_periodic hv_cont hv_per).subset_closedBall (0 : ℝ)
  have hM' : ∀ y, |v y| ≤ M := fun y => by
    have := hM ⟨y, rfl⟩
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using this
  have hbound :=
    hH.abs_add_effectiveHamiltonian_mul_le p hw hw_cont hw_bdd hw0 hv_cont hv_per hv hM'
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 1 (2 * M / ε))] with t ht y
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have ht2 : 2 * M / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
  have h := hbound t ht0.le y
  have h2 : 2 * M < ε * t := by
    rw [div_lt_iff₀ hε] at ht2
    linarith only [ht2]
  rw [Real.dist_eq]
  have : -effectiveHamiltonian hH p - w (t, y) / t =
      -(w (t, y) + effectiveHamiltonian hH p * t) / t := by
    field_simp
    ring
  rw [this, abs_div, abs_neg, abs_of_pos ht0, div_lt_iff₀ ht0]
  linarith only [h, h2]

end PDEBase.HamiltonJacobi

end
