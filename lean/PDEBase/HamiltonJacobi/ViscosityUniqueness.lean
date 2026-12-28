/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.ViscosityTerminal

/-!
# Uniqueness of viscosity solutions of Hamilton–Jacobi equations

Following L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 10.2, Theorem 1
("Uniqueness of viscosity solution", printed pp. 587–590), we prove the comparison principle and
uniqueness of bounded, uniformly continuous viscosity solutions of the initial-value problem
`∂_t u + H₀(D_x u, x) = 0` on `(0, T] × ℝ^d`, `u(0, x) = g(x)`, under the two Lipschitz
conditions of Evans §10.2 (3) (printed p. 587), using the Crandall–Lions doubling-of-variables
method.

## Main declarations

* `PDEBase.HamiltonJacobi.viscosity_comparison`: comparison principle for bounded, uniformly
  continuous viscosity subsolutions and supersolutions on `[0, T] × ℝ^d` (Evans §10.2, Theorem 1,
  printed pp. 587–590).
* `PDEBase.HamiltonJacobi.viscositySolution_unique`: uniqueness of bounded, uniformly continuous
  viscosity solutions of the initial-value problem (Evans §10.2, Theorem 1, printed p. 587).
-/

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private theorem continuous_uncurry_of_lipschitz
    {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖)) :
    Continuous (Function.uncurry H₀) := by
  rw [Metric.continuous_iff]
  intro ⟨p₀, x₀⟩ ε hε
  let L : ℝ := C * (2 + ‖p₀‖) + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun ⟨p, x⟩ hdist => ?_⟩
  rw [Real.dist_eq]
  have hp_lt : ‖p - p₀‖ < ε / L := by
    have h1 : dist p p₀ ≤ dist (p, x) (p₀, x₀) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    rw [dist_eq_norm] at h1
    exact lt_of_le_of_lt h1 hdist
  have hx_lt : ‖x - x₀‖ < ε / L := by
    have h1 : dist x x₀ ≤ dist (p, x) (p₀, x₀) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    rw [dist_eq_norm] at h1
    exact lt_of_le_of_lt h1 hdist
  have htri : |H₀ p x - H₀ p₀ x₀| ≤ |H₀ p x - H₀ p₀ x| + |H₀ p₀ x - H₀ p₀ x₀| := by
    have heq : H₀ p x - H₀ p₀ x₀ = (H₀ p x - H₀ p₀ x) + (H₀ p₀ x - H₀ p₀ x₀) := by ring
    rw [heq]
    exact abs_add_le _ _
  have h1 : |H₀ p x - H₀ p₀ x| ≤ C * (ε / L) :=
    (hHp p p₀ x).trans (mul_le_mul_of_nonneg_left hp_lt.le hC)
  have h2 : |H₀ p₀ x - H₀ p₀ x₀| ≤ C * (ε / L) * (1 + ‖p₀‖) := by
    have hnn : 0 ≤ 1 + ‖p₀‖ := by positivity
    exact (hHx p₀ x x₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le hC) hnn)
  have hsum : C * (ε / L) + C * (ε / L) * (1 + ‖p₀‖) = C * (2 + ‖p₀‖) * (ε / L) := by ring
  have hlt : C * (2 + ‖p₀‖) * (ε / L) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hL_pos]
    dsimp [L]
    nlinarith
  exact lt_of_le_of_lt (htri.trans (by linarith)) hlt

private theorem contDiff_and_fderiv_doubling_test
    {d : ℕ} (a b c e s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p => a + b * p.1 + c * (‖p.2 - y₀‖ ^ 2 + (p.1 - s₀) ^ 2) + e * ‖p.2‖ ^ 2
    ContDiff ℝ 1 φ ∧
      fderiv ℝ φ (t₀, x₀) (1, 0) = b + 2 * c * (t₀ - s₀) ∧
      (fderiv ℝ φ (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        (2 * c) • innerSL ℝ (x₀ - y₀) + (2 * e) • innerSL ℝ x₀ := by
  intro φ
  have hφ_c1 : ContDiff ℝ 1 φ := by
    refine (((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
      (contDiff_const.mul
        ((((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_snd.sub contDiff_const)).add
          ((contDiff_fst.sub contDiff_const).pow 2)))).add
      (contDiff_const.mul (((contDiff_norm_sq ℝ).of_le le_top).comp contDiff_snd)))
  let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (t₀, x₀)
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let sndL := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hd_lin : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => a + b * p.1)
      (b • fstL) z₀ :=
    ((hasFDerivAt_const a z₀).add ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ)
      (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).const_mul b)).congr_fderiv (by simp [fstL])
  have hd_x : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖p.2 - y₀‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (x₀ - y₀)).comp sndL)) z₀ := by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.2 - y₀) sndL z₀ :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).sub
        (hasFDerivAt_const y₀ z₀) |>.congr_fderiv (by simp [sndL])
    exact hsub.norm_sq.congr_fderiv (by ext <;> simp [z₀, sndL, two_smul])
  have hd_t : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - s₀) ^ 2)
      ((2 * (t₀ - s₀)) • fstL) z₀ := by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.1 - s₀) fstL z₀ :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).sub
        (hasFDerivAt_const s₀ z₀) |>.congr_fderiv (by simp [fstL])
    have hpow := (hasDerivAt_pow 2 (t₀ - s₀)).comp_hasFDerivAt z₀ hsub
    exact hpow.congr_fderiv (by ext <;> simp [fstL])
  have hd_norm : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖p.2‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ x₀).comp sndL)) z₀ := by
    have hsq := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d))
      (p := z₀)).norm_sq
    exact hsq.congr_fderiv (by ext <;> simp [z₀, sndL, two_smul])
  have hd_all : HasFDerivAt φ
      (b • fstL + c • ((2 : ℝ) • ((innerSL ℝ (x₀ - y₀)).comp sndL) + (2 * (t₀ - s₀)) • fstL) +
        e • ((2 : ℝ) • ((innerSL ℝ x₀).comp sndL))) z₀ :=
    (hd_lin.add ((hd_x.add hd_t).const_mul c)).add (hd_norm.const_mul e)
  refine ⟨hφ_c1, ?_, ?_⟩
  · rw [hd_all.fderiv]
    simp [fstL, sndL]
    ring
  · rw [hd_all.fderiv]
    ext v
    simp [fstL, sndL]
    ring

private theorem exists_global_max_doubling
    {d : ℕ} {T M lam eps : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hlam : 0 < lam) (heps : 0 < eps)
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bdd : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, |u p| ≤ M)
    (hv_bdd : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, |v p| ≤ M) :
    let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Set.univ
    let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun pq => u pq.1 - v pq.2 - lam * (pq.1.1 + pq.2.1) -
        (1 / eps ^ 2) * (‖pq.1.2 - pq.2.2‖ ^ 2 + (pq.1.1 - pq.2.1) ^ 2) -
        eps * (‖pq.1.2‖ ^ 2 + ‖pq.2.2‖ ^ 2)
    ∃ p₀ ∈ S, ∃ q₀ ∈ S, ∀ p ∈ S, ∀ q ∈ S, Φ (p, q) ≤ Φ (p₀, q₀) := by
  intro S Φ
  let R : ℝ := Real.sqrt (4 * M / eps) + 1
  have hR_pos : 0 < R := by positivity
  let B : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ closedBall 0 R
  have hB_comp : IsCompact B := isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hK_comp : IsCompact (B ×ˢ B) := hB_comp.prod hB_comp
  have h0_mem_B : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ∈ B :=
    ⟨⟨le_rfl, hT.le⟩, mem_closedBall_self hR_pos.le⟩
  have h0_mem_S : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ∈ S :=
    ⟨⟨le_rfl, hT.le⟩, trivial⟩
  have hB_sub_S : B ⊆ S := Set.prod_mono Subset.rfl (subset_univ _)
  have hΦ_cont : ContinuousOn Φ (B ×ˢ B) := by
    have h1 : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => u pq.1) (B ×ˢ B) :=
      hu_cont.comp continuous_fst.continuousOn fun pq hpq => hB_sub_S hpq.1
    have h2 : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => v pq.2) (B ×ˢ B) :=
      hv_cont.comp continuous_snd.continuousOn fun pq hpq => hB_sub_S hpq.2
    have h3 : Continuous (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) =>
        lam * (pq.1.1 + pq.2.1) +
          (1 / eps ^ 2) * (‖pq.1.2 - pq.2.2‖ ^ 2 + (pq.1.1 - pq.2.1) ^ 2) +
          eps * (‖pq.1.2‖ ^ 2 + ‖pq.2.2‖ ^ 2)) := by
      fun_prop
    have heq : Φ = fun pq => (u pq.1 - v pq.2) -
        (lam * (pq.1.1 + pq.2.1) +
          (1 / eps ^ 2) * (‖pq.1.2 - pq.2.2‖ ^ 2 + (pq.1.1 - pq.2.1) ^ 2) +
          eps * (‖pq.1.2‖ ^ 2 + ‖pq.2.2‖ ^ 2)) := by
      ext pq; dsimp [Φ]; ring
    rw [heq]
    exact (h1.sub h2).sub h3.continuousOn
  obtain ⟨⟨p₀, q₀⟩, hpq₀_mem, hpq₀_max⟩ :=
    hK_comp.exists_isMaxOn ⟨((0, 0), (0, 0)), ⟨h0_mem_B, h0_mem_B⟩⟩ hΦ_cont
  refine ⟨p₀, hB_sub_S hpq₀_mem.1, q₀, hB_sub_S hpq₀_mem.2, fun p hp q hq => ?_⟩
  by_cases hmem : (p, q) ∈ B ×ˢ B
  · exact hpq₀_max hmem
  · have hΦ0_le : Φ ((0, 0), (0, 0)) ≤ Φ (p₀, q₀) := hpq₀_max ⟨h0_mem_B, h0_mem_B⟩
    have hΦ0_ge : -2 * M ≤ Φ ((0, 0), (0, 0)) := by
      have hu0 := (abs_le.mp (hu_bdd _ h0_mem_S)).1
      have hv0 := (abs_le.mp (hv_bdd _ h0_mem_S)).2
      simp only [Φ]
      simp only [add_zero, mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_self]
      linarith
    have hnorm_gt : R < ‖p.2‖ ∨ R < ‖q.2‖ := by
      by_contra hnot
      push Not at hnot
      apply hmem
      exact ⟨⟨hp.1, mem_closedBall_zero_iff.mpr hnot.1⟩,
        ⟨hq.1, mem_closedBall_zero_iff.mpr hnot.2⟩⟩
    have hRsq : 4 * M / eps < R ^ 2 := by
      have hsq_ge : Real.sqrt (4 * M / eps) ^ 2 = 4 * M / eps :=
        Real.sq_sqrt (by positivity)
      have hsr_nn : 0 ≤ Real.sqrt (4 * M / eps) := Real.sqrt_nonneg _
      dsimp [R]
      nlinarith
    have hsum_gt : 4 * M / eps < ‖p.2‖ ^ 2 + ‖q.2‖ ^ 2 := by
      rcases hnorm_gt with h | h
      · have : R ^ 2 < ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
        nlinarith [sq_nonneg ‖q.2‖]
      · have : R ^ 2 < ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
        nlinarith [sq_nonneg ‖p.2‖]
    have hpen_gt : 4 * M < eps * (‖p.2‖ ^ 2 + ‖q.2‖ ^ 2) := by
      rwa [div_lt_iff₀' heps] at hsum_gt
    have hu_le : u p ≤ M := (abs_le.mp (hu_bdd p hp)).2
    have hv_ge : -M ≤ v q := (abs_le.mp (hv_bdd q hq)).1
    have hlam_nn : 0 ≤ lam * (p.1 + q.1) :=
      mul_nonneg hlam.le (add_nonneg hp.1.1 hq.1.1)
    have hquad_nn : 0 ≤ (1 / eps ^ 2) * (‖p.2 - q.2‖ ^ 2 + (p.1 - q.1) ^ 2) := by positivity
    have hΦ_lt : Φ (p, q) < -2 * M := by
      dsimp only [Φ]
      linarith
    linarith

private theorem viscosity_comparison_contradiction
    {d : ℕ} {T C lam eps K₀ A η : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hlam_pos : 0 < lam) (heps_pos : 0 < eps)
    (heps_le_1 : eps ≤ 1) (hK₀_pos : 0 < K₀) (hA_pos : 0 < A) (hη_eq : η = lam / (4 * (2 * C + 1)))
    (heps_le_sq : eps ≤ (lam / (8 * (2 * C * A + 1))) ^ 2)
    (heps_le_l2 : eps ≤ lam / (8 * (C * K₀ + 1)))
    (heps_le_l4 : eps ≤ lam / (8 * (2 * C * K₀ * A + 1)))
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_cont : Continuous (Function.uncurry H₀))
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont_Ioc : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))
    (hv_cont_Ioc : ContinuousOn v (Set.Ioc 0 T ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hv_sup : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    {t₀ s₀ : ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin d)}
    (ht₀_mem : t₀ ∈ Set.Ioc 0 T) (hs₀_mem : s₀ ∈ Set.Ioc 0 T)
    (hmax : ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ q ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        u p - v q - lam * (p.1 + q.1) -
            (1 / eps ^ 2) * (‖p.2 - q.2‖ ^ 2 + (p.1 - q.1) ^ 2) -
            eps * (‖p.2‖ ^ 2 + ‖q.2‖ ^ 2) ≤
          u (t₀, x₀) - v (s₀, y₀) - lam * (t₀ + s₀) -
            (1 / eps ^ 2) * (‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2) -
            eps * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2))
    (hx_diff : ‖x₀ - y₀‖ ≤ K₀ * eps)
    (heps_xy : eps * (‖x₀‖ + ‖y₀‖) ≤ A * Real.sqrt eps)
    (hstep3 : (1 / eps ^ 2) * (‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2) ≤ η) :
    False := by
  let φ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => (v (s₀, y₀) + lam * s₀ + eps * ‖y₀‖ ^ 2) + lam * p.1 +
      (1 / eps ^ 2) * (‖p.2 - y₀‖ ^ 2 + (p.1 - s₀) ^ 2) + eps * ‖p.2‖ ^ 2
  obtain ⟨hφ₁_c1, hφ₁_t, hφ₁_x⟩ :=
    contDiff_and_fderiv_doubling_test (v (s₀, y₀) + lam * s₀ + eps * ‖y₀‖ ^ 2) lam (1 / eps ^ 2)
      eps s₀ y₀ t₀ x₀
  have hmax_u : IsLocalMaxOn (fun p => u p - φ₁ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀) := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun p hp => ?_
    have hpS : p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl hp
    have hqS : (s₀, y₀) ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨⟨hs₀_mem.1.le, hs₀_mem.2⟩, trivial⟩
    have hle := hmax p hpS (s₀, y₀) hqS
    dsimp only [φ₁]
    linarith only [hle]
  have hineq1 := viscositySubsolution_terminal_max hT hH₀_cont hu_cont_Ioc hu_sub hφ₁_c1
    ht₀_mem x₀ hmax_u
  rw [hφ₁_t, hφ₁_x] at hineq1
  let φ₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q => (u (t₀, x₀) - lam * t₀ - eps * ‖x₀‖ ^ 2) + (-lam) * q.1 +
      (-(1 / eps ^ 2)) * (‖q.2 - x₀‖ ^ 2 + (q.1 - t₀) ^ 2) + (-eps) * ‖q.2‖ ^ 2
  obtain ⟨hφ₂_c1, hφ₂_t, hφ₂_x⟩ :=
    contDiff_and_fderiv_doubling_test (u (t₀, x₀) - lam * t₀ - eps * ‖x₀‖ ^ 2) (-lam)
      (-(1 / eps ^ 2)) (-eps) t₀ x₀ s₀ y₀
  have hmin_v : IsLocalMinOn (fun q => v q - φ₂ q) (Set.Ioc 0 T ×ˢ Set.univ) (s₀, y₀) := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => ?_
    have hqS : q ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl hq
    have hpS : (t₀, x₀) ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨⟨ht₀_mem.1.le, ht₀_mem.2⟩, trivial⟩
    have hle := hmax (t₀, x₀) hpS q hqS
    dsimp only [φ₂]
    have hnorm_symm : ‖q.2 - x₀‖ ^ 2 = ‖x₀ - q.2‖ ^ 2 := by rw [norm_sub_rev]
    have hnorm_symm₀ : ‖y₀ - x₀‖ ^ 2 = ‖x₀ - y₀‖ ^ 2 := by rw [norm_sub_rev]
    have htsq : (q.1 - t₀) ^ 2 = (t₀ - q.1) ^ 2 := by ring
    have htsq₀ : (s₀ - t₀) ^ 2 = (t₀ - s₀) ^ 2 := by ring
    rw [hnorm_symm, hnorm_symm₀, htsq, htsq₀]
    linarith only [hle]
  have hineq2 := viscositySupersolution_terminal_min hT hH₀_cont hv_cont_Ioc hv_sup hφ₂_c1
    hs₀_mem y₀ hmin_v
  rw [hφ₂_t, hφ₂_x] at hineq2
  let p₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (2 * (1 / eps ^ 2)) • innerSL ℝ (x₀ - y₀) + (2 * eps) • innerSL ℝ x₀
  let p₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (2 * -(1 / eps ^ 2)) • innerSL ℝ (y₀ - x₀) + (2 * -eps) • innerSL ℝ y₀
  have h2lam : 2 * lam ≤ H₀ p₂ y₀ - H₀ p₁ x₀ := by
    have htime : -lam + 2 * -(1 / eps ^ 2) * (s₀ - t₀) = -lam + 2 * (1 / eps ^ 2) * (t₀ - s₀) := by
      ring
    dsimp only [p₁, p₂]
    linarith only [hineq1, hineq2, htime]
  have hp_diff : p₂ - p₁ = -(2 * eps) • innerSL ℝ (x₀ + y₀) := by
    ext w
    simp [p₁, p₂]
    ring
  have hnorm_pdiff : ‖p₂ - p₁‖ ≤ 2 * (eps * (‖x₀‖ + ‖y₀‖)) := by
    rw [hp_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2 * eps),
      innerSL_apply_norm]
    have htri : ‖x₀ + y₀‖ ≤ ‖x₀‖ + ‖y₀‖ := norm_add_le x₀ y₀
    nlinarith only [htri, heps_pos]
  have hnorm_p₁ : ‖p₁‖ ≤ (2 / eps ^ 2) * ‖x₀ - y₀‖ + 2 * (eps * (‖x₀‖ + ‖y₀‖)) := by
    have htri : ‖p₁‖ ≤ ‖(2 * (1 / eps ^ 2)) • innerSL ℝ (x₀ - y₀)‖ +
        ‖(2 * eps) • innerSL ℝ x₀‖ := norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), innerSL_apply_norm, innerSL_apply_norm] at htri
    have h1 : 2 * (1 / eps ^ 2) * ‖x₀ - y₀‖ = (2 / eps ^ 2) * ‖x₀ - y₀‖ := by ring
    nlinarith only [htri, h1, norm_nonneg y₀, heps_pos]
  have hH_bound : H₀ p₂ y₀ - H₀ p₁ x₀ ≤ C * ‖p₂ - p₁‖ + C * ‖x₀ - y₀‖ * (1 + ‖p₁‖) := by
    have h1 : H₀ p₂ y₀ - H₀ p₁ x₀ = (H₀ p₂ y₀ - H₀ p₁ y₀) + (H₀ p₁ y₀ - H₀ p₁ x₀) := by ring
    have h2 : H₀ p₂ y₀ - H₀ p₁ y₀ ≤ C * ‖p₂ - p₁‖ := (le_abs_self _).trans (hHp p₂ p₁ y₀)
    have h3 : H₀ p₁ y₀ - H₀ p₁ x₀ ≤ C * ‖x₀ - y₀‖ * (1 + ‖p₁‖) := by
      have h := (le_abs_self _).trans (hHx p₁ y₀ x₀)
      rwa [norm_sub_rev] at h
    linarith only [h1, h2, h3]
  have hterm1 : 2 * C * (eps * (‖x₀‖ + ‖y₀‖)) ≤ lam / 4 := by
    have hsqrt_le : Real.sqrt eps ≤ lam / (8 * (2 * C * A + 1)) := by
      have hpos : 0 ≤ lam / (8 * (2 * C * A + 1)) := by positivity
      exact Real.sqrt_le_iff.mpr ⟨hpos, heps_le_sq⟩
    have h1 : 2 * C * (eps * (‖x₀‖ + ‖y₀‖)) ≤ 2 * C * (A * Real.sqrt eps) :=
      mul_le_mul_of_nonneg_left heps_xy (by positivity)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (2 * C * A + 1))).mp hsqrt_le
    nlinarith only [h1, h2, Real.sqrt_nonneg eps, hlam_pos]
  have hterm2 : C * ‖x₀ - y₀‖ ≤ lam / 4 := by
    have h1 : C * ‖x₀ - y₀‖ ≤ C * K₀ * eps := by
      have := mul_le_mul_of_nonneg_left hx_diff hC
      linarith only [this]
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C * K₀ + 1))).mp heps_le_l2
    nlinarith only [h1, h2, heps_pos, hlam_pos]
  have hterm3 : 2 * C * ((1 / eps ^ 2) * ‖x₀ - y₀‖ ^ 2) ≤ lam / 4 := by
    have hsq_le : (1 / eps ^ 2) * ‖x₀ - y₀‖ ^ 2 ≤ η := by
      have hnn : 0 ≤ (1 / eps ^ 2) * (t₀ - s₀) ^ 2 := by positivity
      linarith only [hstep3, hnn]
    have h1 : 2 * C * ((1 / eps ^ 2) * ‖x₀ - y₀‖ ^ 2) ≤ 2 * C * η :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have h2 : 2 * C * η ≤ lam / 4 := by
      rw [hη_eq, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (2 * C + 1))]
      nlinarith only [hC, hlam_pos]
    linarith only [h1, h2]
  have hterm4 : 2 * C * ‖x₀ - y₀‖ * (eps * (‖x₀‖ + ‖y₀‖)) ≤ lam / 4 := by
    have hsqrt_le_1 : Real.sqrt eps ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt heps_le_1
    have h1 : ‖x₀ - y₀‖ * (eps * (‖x₀‖ + ‖y₀‖)) ≤ K₀ * A * eps := by
      have hprod : ‖x₀ - y₀‖ * (eps * (‖x₀‖ + ‖y₀‖)) ≤ (K₀ * eps) * (A * Real.sqrt eps) :=
        mul_le_mul hx_diff heps_xy
          (mul_nonneg heps_pos.le (add_nonneg (norm_nonneg x₀) (norm_nonneg y₀)))
          (mul_nonneg hK₀_pos.le heps_pos.le)
      have hnn : 0 ≤ K₀ * A * eps := by positivity
      nlinarith only [hprod, hsqrt_le_1, hnn]
    have h2 : 2 * C * ‖x₀ - y₀‖ * (eps * (‖x₀‖ + ‖y₀‖)) ≤ 2 * C * K₀ * A * eps := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * C)
      linarith only [this]
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (2 * C * K₀ * A + 1))).mp heps_le_l4
    nlinarith only [h2, h3, heps_pos, hlam_pos]
  have hcombine : C * ‖p₂ - p₁‖ + C * ‖x₀ - y₀‖ * (1 + ‖p₁‖) ≤
      2 * C * (eps * (‖x₀‖ + ‖y₀‖)) + C * ‖x₀ - y₀‖ +
        2 * C * ((1 / eps ^ 2) * ‖x₀ - y₀‖ ^ 2) +
        2 * C * ‖x₀ - y₀‖ * (eps * (‖x₀‖ + ‖y₀‖)) := by
    have hc1 : C * ‖p₂ - p₁‖ ≤ 2 * C * (eps * (‖x₀‖ + ‖y₀‖)) := by
      have := mul_le_mul_of_nonneg_left hnorm_pdiff hC
      linarith only [this]
    have hc2 : C * ‖x₀ - y₀‖ * (1 + ‖p₁‖) ≤
        C * ‖x₀ - y₀‖ * (1 + (2 / eps ^ 2) * ‖x₀ - y₀‖ + 2 * (eps * (‖x₀‖ + ‖y₀‖))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnorm_p₁]) (mul_nonneg hC (norm_nonneg _))
    have halg : C * ‖x₀ - y₀‖ * (1 + (2 / eps ^ 2) * ‖x₀ - y₀‖ + 2 * (eps * (‖x₀‖ + ‖y₀‖))) =
        C * ‖x₀ - y₀‖ + 2 * C * ((1 / eps ^ 2) * ‖x₀ - y₀‖ ^ 2) +
          2 * C * ‖x₀ - y₀‖ * (eps * (‖x₀‖ + ‖y₀‖)) := by ring
    linarith only [hc1, hc2, halg]
  linarith only [h2lam, hH_bound, hcombine, hterm1, hterm2, hterm3, hterm4, hlam_pos]

/-- **Comparison principle for viscosity solutions** (Evans, *Partial Differential Equations*,
2nd ed., §10.2, Theorem 1, printed pp. 587–590).

Let `u` be a viscosity subsolution and `v` be a viscosity supersolution of
`∂_t w + H₀(D_x w, x) = 0` on `(0, T) × ℝ^d`, both bounded and uniformly continuous on
`[0, T] × ℝ^d`. Assume `H₀` satisfies the two Lipschitz conditions of Evans §10.2 (3)
(printed p. 587):
`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`.
If `u(0, x) ≤ v(0, x)` for all `x ∈ ℝ^d`, then `u(t, x) ≤ v(t, x)` for all
`(t, x) ∈ [0, T] × ℝ^d`. -/
theorem viscosity_comparison
    {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hv_sup : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x)) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), u p ≤ v p := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Set.univ
  have hH₀_cont : Continuous (Function.uncurry H₀) :=
    continuous_uncurry_of_lipschitz hC hHp hHx
  have hu_cont : ContinuousOn u S := hu_uc.continuousOn
  have hv_cont : ContinuousOn v S := hv_uc.continuousOn
  have hu_cont_Ioc : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ) :=
    hu_cont.mono (Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl)
  have hv_cont_Ioc : ContinuousOn v (Set.Ioc 0 T ×ˢ Set.univ) :=
    hv_cont.mono (Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl)
  obtain ⟨Mu, hMu⟩ := hu_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨Mv, hMv⟩ := hv_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨M, hM_pos, hu_le_M, hv_le_M⟩ :
      ∃ M : ℝ, 0 < M ∧ (∀ p ∈ S, |u p| ≤ M) ∧ (∀ p ∈ S, |v p| ≤ M) := by
    refine ⟨max (max Mu Mv) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_, ?_⟩
    · intro p hp
      have hmem : u p ∈ closedBall (0 : ℝ) Mu := hMu ⟨p, hp, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      exact hmem.trans ((le_max_left Mu Mv).trans (le_max_left _ _))
    · intro p hp
      have hmem : v p ∈ closedBall (0 : ℝ) Mv := hMv ⟨p, hp, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      exact hmem.trans ((le_max_right Mu Mv).trans (le_max_left _ _))
  by_contra hnot
  push Not at hnot
  obtain ⟨p_star, hp_star_mem, hlt_star⟩ := hnot
  obtain ⟨σ, hσ_eq, hσ_pos⟩ : ∃ σ : ℝ, σ = u p_star - v p_star ∧ 0 < σ :=
    ⟨u p_star - v p_star, rfl, sub_pos.mpr hlt_star⟩
  obtain ⟨lam, hlam_pos, hlam_le⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ σ / (8 * T) :=
    ⟨min (1 / 2) (σ / (8 * T)), lt_min (by positivity) (by positivity), min_le_right _ _⟩
  obtain ⟨K₀, hK₀_pos, hK₀_sq⟩ : ∃ K₀ : ℝ, 0 < K₀ ∧ K₀ ^ 2 = 4 * M := by
    refine ⟨2 * Real.sqrt M, by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hM_pos.le]
    ring
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (σ / 8) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (σ / 8) (by positivity)
  obtain ⟨η, hη_eq, hη_pos⟩ : ∃ η : ℝ, η = lam / (4 * (2 * C + 1)) ∧ 0 < η :=
    ⟨lam / (4 * (2 * C + 1)), rfl, by positivity⟩
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (η / 3) (by positivity)
  obtain ⟨A, hA_pos, hA_sq⟩ : ∃ A : ℝ, 0 < A ∧ A ^ 2 = 8 * M :=
    ⟨Real.sqrt (8 * M), by positivity, Real.sq_sqrt (by positivity)⟩
  -- Choose a single sufficiently small ε > 0 satisfying all thresholds
  obtain ⟨eps, heps_pos, heps_le_1, heps_le_σ, heps_le_δ₁, heps_le_δ₂, heps_le_δ₃,
      heps_le_η1, heps_le_η2, heps_le_sq, heps_le_l2, heps_le_l4⟩ :
      ∃ eps : ℝ, 0 < eps ∧
        eps ≤ 1 ∧
        eps ≤ σ / (8 * (‖p_star.2‖ ^ 2 + 1)) ∧
        eps ≤ δ₁ / (2 * K₀) ∧
        eps ≤ δ₂ / (2 * K₀) ∧
        eps ≤ δ₃ / (2 * K₀) ∧
        eps ≤ η / (6 * lam * K₀) ∧
        eps ≤ η / (6 * A * K₀) ∧
        eps ≤ (lam / (8 * (2 * C * A + 1))) ^ 2 ∧
        eps ≤ lam / (8 * (C * K₀ + 1)) ∧
        eps ≤ lam / (8 * (2 * C * K₀ * A + 1)) := by
    let e1 : ℝ := min 1 (σ / (8 * (‖p_star.2‖ ^ 2 + 1)))
    let e2 : ℝ := min (min (δ₁ / (2 * K₀)) (δ₂ / (2 * K₀))) (δ₃ / (2 * K₀))
    let e3 : ℝ := min (η / (6 * lam * K₀)) (η / (6 * A * K₀))
    let e4 : ℝ := min ((lam / (8 * (2 * C * A + 1))) ^ 2)
      (min (lam / (8 * (C * K₀ + 1))) (lam / (8 * (2 * C * K₀ * A + 1))))
    have he1 : 0 < e1 := lt_min one_pos (by positivity)
    have he2 : 0 < e2 := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have he3 : 0 < e3 := lt_min (by positivity) (by positivity)
    have he4 : 0 < e4 := lt_min (sq_pos_of_pos (by positivity))
      (lt_min (by positivity) (by positivity))
    refine ⟨min (min e1 e2) (min e3 e4), lt_min (lt_min he1 he2) (lt_min he3 he4), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    · exact (min_le_left _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Step 1: Obtain global maximizer ((t₀, x₀), (s₀, y₀)) of Φ on S × S
  obtain ⟨⟨t₀, x₀⟩, hp₀_mem, ⟨s₀, y₀⟩, hq₀_mem, hmax⟩ :=
    exists_global_max_doubling hT hM_pos.le hlam_pos heps_pos hu_cont hv_cont hu_le_M hv_le_M
  let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun pq => u pq.1 - v pq.2 - lam * (pq.1.1 + pq.2.1) -
      (1 / eps ^ 2) * (‖pq.1.2 - pq.2.2‖ ^ 2 + (pq.1.1 - pq.2.1) ^ 2) -
      eps * (‖pq.1.2‖ ^ 2 + ‖pq.2.2‖ ^ 2)
  -- Step 2: Lower bound Φ((t₀, x₀), (s₀, y₀)) ≥ σ / 2
  have hΦ_ge_σ2 : σ / 2 ≤ Φ ((t₀, x₀), (s₀, y₀)) := by
    have h1 := hmax p_star hp_star_mem p_star hp_star_mem
    have h2lam : 2 * lam * p_star.1 ≤ σ / 4 := by
      have hlamT : lam * T ≤ σ / 8 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * T)).mp hlam_le
        linarith only [this]
      have hpT : p_star.1 ≤ T := hp_star_mem.1.2
      nlinarith only [hlamT, hpT, hlam_pos]
    have h2eps : 2 * eps * ‖p_star.2‖ ^ 2 ≤ σ / 4 := by
      have h1' := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (‖p_star.2‖ ^ 2 + 1))).mp heps_le_σ
      nlinarith only [h1', heps_pos, sq_nonneg ‖p_star.2‖]
    have hΦ_star : Φ (p_star, p_star) = σ - 2 * lam * p_star.1 - 2 * eps * ‖p_star.2‖ ^ 2 := by
      dsimp only [Φ]
      rw [hσ_eq]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, mul_zero, sub_zero]
      ring
    linarith only [h1, h2lam, h2eps, hΦ_star]
  have huv_ge_σ2 : σ / 2 ≤ u (t₀, x₀) - v (s₀, y₀) := by
    have h1 : 0 ≤ lam * (t₀ + s₀) := mul_nonneg hlam_pos.le (add_nonneg hp₀_mem.1.1 hq₀_mem.1.1)
    have h2 : 0 ≤ (1 / eps ^ 2) * (‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2) := by positivity
    have h3 : 0 ≤ eps * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by positivity
    dsimp only [Φ] at hΦ_ge_σ2
    linarith only [hΦ_ge_σ2, h1, h2, h3]
  -- Step 2b: Bound (8), (9), (10) from Φ((t₀, x₀), (s₀, y₀)) ≥ Φ((0, 0), (0, 0))
  have h0_mem : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ∈ S := ⟨⟨le_rfl, hT.le⟩, trivial⟩
  have hΦ_ge_0 := hmax (0, 0) h0_mem (0, 0) h0_mem
  have hbound8 : lam * (t₀ + s₀) + (1 / eps ^ 2) * (‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2) +
      eps * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤ 4 * M := by
    have hu1 := (abs_le.mp (hu_le_M _ hp₀_mem)).2
    have hv1 := (abs_le.mp (hv_le_M _ hq₀_mem)).1
    have hu0 := (abs_le.mp (hu_le_M _ h0_mem)).1
    have hv0 := (abs_le.mp (hv_le_M _ h0_mem)).2
    dsimp only [Φ] at hΦ_ge_0
    simp only [add_zero, mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_self] at hΦ_ge_0
    linarith only [hΦ_ge_0, hu1, hv1, hu0, hv0]
  have hquad_le : (1 / eps ^ 2) * (‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2) ≤ 4 * M := by
    have h1 : 0 ≤ lam * (t₀ + s₀) := mul_nonneg hlam_pos.le (add_nonneg hp₀_mem.1.1 hq₀_mem.1.1)
    have h3 : 0 ≤ eps * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by positivity
    linarith only [hbound8, h1, h3]
  have hpen_le : eps * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤ 4 * M := by
    have h1 : 0 ≤ lam * (t₀ + s₀) := mul_nonneg hlam_pos.le (add_nonneg hp₀_mem.1.1 hq₀_mem.1.1)
    have h2 : 0 ≤ (1 / eps ^ 2) * (‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2) := by positivity
    linarith only [hbound8, h1, h2]
  have hdiff_sq : ‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2 ≤ (K₀ * eps) ^ 2 := by
    have h1 : ‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2 ≤ 4 * M * eps ^ 2 := by
      have hpos : 0 < eps ^ 2 := sq_pos_of_pos heps_pos
      rwa [one_div, inv_mul_le_iff₀ hpos, mul_comm] at hquad_le
    rw [mul_pow, hK₀_sq]
    exact h1
  have hx_diff : ‖x₀ - y₀‖ ≤ K₀ * eps := by
    have hsq : ‖x₀ - y₀‖ ^ 2 ≤ (K₀ * eps) ^ 2 :=
      le_trans (le_add_of_nonneg_right (sq_nonneg (t₀ - s₀))) hdiff_sq
    nlinarith only [hsq, norm_nonneg (x₀ - y₀), mul_nonneg hK₀_pos.le heps_pos.le]
  have ht_diff : |t₀ - s₀| ≤ K₀ * eps := by
    have hsq : |t₀ - s₀| ^ 2 ≤ (K₀ * eps) ^ 2 := by
      rw [sq_abs]
      exact le_trans (le_add_of_nonneg_left (sq_nonneg ‖x₀ - y₀‖)) hdiff_sq
    nlinarith only [hsq, abs_nonneg (t₀ - s₀), mul_nonneg hK₀_pos.le heps_pos.le]
  have hdist_pq : dist (t₀, x₀) (s₀, y₀) ≤ K₀ * eps := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact max_le ht_diff hx_diff
  have heps_xy : eps * (‖x₀‖ + ‖y₀‖) ≤ A * Real.sqrt eps := by
    have hsq : (eps * (‖x₀‖ + ‖y₀‖)) ^ 2 ≤ (A * Real.sqrt eps) ^ 2 := by
      have h2 : (‖x₀‖ + ‖y₀‖) ^ 2 ≤ 2 * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
        nlinarith only [sq_nonneg (‖x₀‖ - ‖y₀‖)]
      have hA2 : (A * Real.sqrt eps) ^ 2 = 8 * M * eps := by
        rw [mul_pow, hA_sq, Real.sq_sqrt heps_pos.le]
      rw [hA2, mul_pow]
      nlinarith only [h2, heps_pos, hpen_le]
    nlinarith only [hsq, mul_nonneg heps_pos.le (add_nonneg (norm_nonneg x₀) (norm_nonneg y₀)),
      mul_nonneg hA_pos.le (Real.sqrt_nonneg eps)]
  -- Step 3: Refined estimate (11): (1 / eps^2) * (‖x₀ - y₀‖^2 + (t₀ - s₀)^2) ≤ η
  have hstep3 : (1 / eps ^ 2) * (‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2) ≤ η := by
    have hdiag := hmax (t₀, x₀) hp₀_mem (t₀, x₀) hp₀_mem
    dsimp only [Φ] at hdiag
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero, sub_zero] at hdiag
    have hrearr : (1 / eps ^ 2) * (‖x₀ - y₀‖ ^ 2 + (t₀ - s₀) ^ 2) ≤
        (v (t₀, x₀) - v (s₀, y₀)) + lam * (t₀ - s₀) + eps * (‖x₀‖ ^ 2 - ‖y₀‖ ^ 2) := by
      linarith only [hdiag]
    have hv_lt : |v (t₀, x₀) - v (s₀, y₀)| < η / 3 := by
      have hlt : dist (t₀, x₀) (s₀, y₀) < δ₃ := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₀)).mp heps_le_δ₃
        linarith only [hdist_pq, h1, hδ₃_pos]
      simpa [Real.dist_eq] using hδ₃ (t₀, x₀) hp₀_mem (s₀, y₀) hq₀_mem hlt
    have hv_le : v (t₀, x₀) - v (s₀, y₀) ≤ η / 3 := (le_abs_self _).trans hv_lt.le
    have hlam_le_η : lam * (t₀ - s₀) ≤ η / 3 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * lam * K₀)).mp heps_le_η1
      have h2 : lam * (t₀ - s₀) ≤ lam * |t₀ - s₀| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le
      have h3 : lam * |t₀ - s₀| ≤ lam * (K₀ * eps) :=
        mul_le_mul_of_nonneg_left ht_diff hlam_pos.le
      have h4 : 6 * (lam * (K₀ * eps)) = eps * (6 * lam * K₀) := by ring
      linarith only [h1, h2, h3, h4, hη_pos]
    have hnorm_diff : eps * (‖x₀‖ ^ 2 - ‖y₀‖ ^ 2) ≤ η / 3 := by
      have hfac : ‖x₀‖ ^ 2 - ‖y₀‖ ^ 2 = (‖x₀‖ + ‖y₀‖) * (‖x₀‖ - ‖y₀‖) := by ring
      have hsub_le : ‖x₀‖ - ‖y₀‖ ≤ ‖x₀ - y₀‖ := norm_sub_norm_le x₀ y₀
      have h1 : eps * (‖x₀‖ ^ 2 - ‖y₀‖ ^ 2) ≤ (eps * (‖x₀‖ + ‖y₀‖)) * ‖x₀ - y₀‖ := by
        rw [hfac, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsub_le (add_nonneg (norm_nonneg x₀) (norm_nonneg y₀)))
          heps_pos.le
      have hsqrt_le_1 : Real.sqrt eps ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt heps_le_1
      have h2 : (eps * (‖x₀‖ + ‖y₀‖)) * ‖x₀ - y₀‖ ≤ A * K₀ * eps := by
        have h3 : (eps * (‖x₀‖ + ‖y₀‖)) * ‖x₀ - y₀‖ ≤ (A * Real.sqrt eps) * (K₀ * eps) :=
          mul_le_mul heps_xy hx_diff (norm_nonneg _)
            (mul_nonneg hA_pos.le (Real.sqrt_nonneg eps))
        have hnn : 0 ≤ A * K₀ * eps := by positivity
        nlinarith only [h3, hsqrt_le_1, hnn]
      have h4 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * A * K₀)).mp heps_le_η2
      have h5 : 6 * (A * K₀ * eps) = eps * (6 * A * K₀) := by ring
      linarith only [h1, h2, h4, h5, hη_pos]
    linarith only [hrearr, hv_le, hlam_le_η, hnorm_diff]
  -- Step 4: Both t₀ > 0 and s₀ > 0
  have ht₀_pos : 0 < t₀ := by
    by_contra hnot_pos
    have ht₀_zero : t₀ = 0 := le_antisymm (not_lt.mp hnot_pos) hp₀_mem.1.1
    have hdist_lt : dist (0, x₀) (s₀, y₀) < δ₂ := by
      rw [← ht₀_zero]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₀)).mp heps_le_δ₂
      linarith only [hdist_pq, h1, hδ₂_pos]
    have hv_diff : |v (0, x₀) - v (s₀, y₀)| < σ / 8 := by
      have h0x : ((0 : ℝ), x₀) ∈ S := ⟨⟨le_rfl, hT.le⟩, trivial⟩
      simpa [Real.dist_eq] using hδ₂ (0, x₀) h0x (s₀, y₀) hq₀_mem hdist_lt
    have hv_le' : v (0, x₀) - v (s₀, y₀) < σ / 8 := lt_of_le_of_lt (le_abs_self _) hv_diff
    have hinit_x₀ : u (0, x₀) ≤ v (0, x₀) := hinit x₀
    rw [ht₀_zero] at huv_ge_σ2
    linarith only [huv_ge_σ2, hv_le', hinit_x₀, hσ_pos]
  have hs₀_pos : 0 < s₀ := by
    by_contra hnot_pos
    have hs₀_zero : s₀ = 0 := le_antisymm (not_lt.mp hnot_pos) hq₀_mem.1.1
    have hdist_lt : dist (t₀, x₀) (0, y₀) < δ₁ := by
      rw [← hs₀_zero]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₀)).mp heps_le_δ₁
      linarith only [hdist_pq, h1, hδ₁_pos]
    have hu_diff : |u (t₀, x₀) - u (0, y₀)| < σ / 8 := by
      have h0y : ((0 : ℝ), y₀) ∈ S := ⟨⟨le_rfl, hT.le⟩, trivial⟩
      simpa [Real.dist_eq] using hδ₁ (t₀, x₀) hp₀_mem (0, y₀) h0y hdist_lt
    have hu_le' : u (t₀, x₀) - u (0, y₀) < σ / 8 := lt_of_le_of_lt (le_abs_self _) hu_diff
    have hinit_y₀ : u (0, y₀) ≤ v (0, y₀) := hinit y₀
    rw [hs₀_zero] at huv_ge_σ2
    linarith only [huv_ge_σ2, hu_le', hinit_y₀, hσ_pos]
  -- Steps 5 & 6: Apply terminal-time viscosity inequalities and derive contradiction
  exact viscosity_comparison_contradiction hT hC hlam_pos heps_pos heps_le_1 hK₀_pos hA_pos
    hη_eq heps_le_sq heps_le_l2 heps_le_l4 hH₀_cont hHp hHx hu_cont_Ioc hv_cont_Ioc hu_sub hv_sup
    ⟨ht₀_pos, hp₀_mem.1.2⟩ ⟨hs₀_pos, hq₀_mem.1.2⟩ hmax hx_diff heps_xy hstep3

/-- **Uniqueness of viscosity solutions** (Evans, *Partial Differential Equations*, 2nd ed.,
§10.2, Theorem 1, printed p. 587).

Under the two Lipschitz conditions of Evans §10.2 (3) (printed p. 587),
`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`,
there exists at most one bounded, uniformly continuous viscosity solution on `[0, T] × ℝ^d`
of the initial-value problem `∂_t u + H₀(D_x u, x) = 0` on `(0, T] × ℝ^d`, `u(0, x) = g(x)`. -/
theorem viscositySolution_unique
    {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hv_sol : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = g x)
    (hv_init : ∀ x : EuclideanSpace ℝ (Fin d), v (0, x) = g x) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), u p = v p := fun p hp =>
  le_antisymm
    (viscosity_comparison hT hC hHp hHx hu_bdd hu_uc hv_bdd hv_uc hu_sol.1 hv_sol.2
      (fun x => by rw [hu_init x, hv_init x]) p hp)
    (viscosity_comparison hT hC hHp hHx hv_bdd hv_uc hu_bdd hu_uc hv_sol.1 hu_sol.2
      (fun x => by rw [hv_init x, hu_init x]) p hp)

end PDEBase.HamiltonJacobi
