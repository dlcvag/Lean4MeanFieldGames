/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.ViscosityUniqueness

/-!
# Finite Speed of Propagation: Preparatory Lemmas

This file formalizes the two preparatory lemmas for finite speed of propagation in Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:

* Lemma 1.40 (`lem: finite speed 1`, `chapter1-HJ.tex`, lines 1963–1971; proof lines 1973–2002):
  if `u` is a viscosity subsolution and `v` is a viscosity supersolution of
  `∂_t u + H₀(D_x u, x) = 0` on `I × ℝ^d`, where `H₀` satisfies the two Lipschitz structure
  conditions with constant `C ≥ 0`, then `w = u - v` is a viscosity subsolution of
  `∂_t w - C ‖D_x w‖ = 0` on `I × ℝ^d`.
* Lemma 1.41 (`lem: finite speed 2`, `chapter1-HJ.tex`, lines 2006–2013; proof lines 2018–2055):
  if `w` is a bounded, uniformly continuous viscosity subsolution of `∂_t w - C ‖D_x w‖ = 0` on
  `(0, R / C) × ℝ^d` (`C > 0`, `R > 0`) with `w(0, x) ≤ 0` on `B(0, R)`, then `w(t, x) ≤ 0` for
  all `t ∈ [0, R / C]` and all `x ∈ B(0, R - C t)`.

## Main declarations

* `PDEBase.HamiltonJacobi.viscositySubsolution_sub_of_sub_sup`: Tran Lemma 1.40.
* `PDEBase.HamiltonJacobi.viscositySubsolution_nonpos_in_cone`: Tran Lemma 1.41.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Helper for quadratic doubling test functions -/

private theorem contDiff_and_fderiv_quad_shift {d : ℕ}
    (c s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    let q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => c * (‖z.2 - y₀‖ ^ 2 + (z.1 - s₀) ^ 2)
    ContDiff ℝ 1 q ∧
      fderiv ℝ q z₀ (1, 0) = 2 * c * (z₀.1 - s₀) ∧
      (fderiv ℝ q z₀).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        (2 * c) • innerSL ℝ (z₀.2 - y₀) := by
  intro q
  have hq_cd : ContDiff ℝ 1 q :=
    contDiff_const.mul
      ((((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_snd.sub contDiff_const)).add
        ((contDiff_fst.sub contDiff_const).pow 2))
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let sndL := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hd_x : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2 - y₀‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (z₀.2 - y₀)).comp sndL)) z₀ := by
    have hsub : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 - y₀) sndL z₀ :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).sub_const y₀
    exact hsub.norm_sq.congr_fderiv (by ext <;> simp [sndL, two_smul])
  have hd_t : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 - s₀) ^ 2)
      ((2 * (z₀.1 - s₀)) • fstL) z₀ := by
    have hsub : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.1 - s₀) fstL z₀ :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).sub_const s₀
    have hpow := (hasDerivAt_pow 2 (z₀.1 - s₀)).comp_hasFDerivAt z₀ hsub
    exact hpow.congr_fderiv (by ext <;> simp [fstL])
  have hd_q : HasFDerivAt q
      (c • ((2 : ℝ) • ((innerSL ℝ (z₀.2 - y₀)).comp sndL) + (2 * (z₀.1 - s₀)) • fstL)) z₀ :=
    (hd_x.fun_add hd_t).const_mul c
  refine ⟨hq_cd, ?_, ?_⟩
  · rw [hd_q.fderiv]
    simp [fstL, sndL]
    ring
  · rw [hd_q.fderiv]
    ext v
    simp [fstL, sndL]
    ring

/-! ### Lemma 1.40: Difference of a subsolution and a supersolution -/

/-- **Difference of a viscosity subsolution and a supersolution** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Lemma 1.40, label `lem: finite speed 1`,
`chapter1-HJ.tex`, lines 1963–1971; proof lines 1973–2002):

Let `I ⊆ ℝ` be open and `C ≥ 0`. Assume `H₀` satisfies the two Lipschitz conditions
`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`.
If `u` and `v` are continuous on `I ×ˢ Set.univ`, `u` is a viscosity subsolution of
`∂_t u + H₀(D_x u, x) = 0`, and `v` is a viscosity supersolution of `∂_t v + H₀(D_x v, x) = 0`
on `I ×ˢ Set.univ`, then `w = u - v` is a viscosity subsolution of `∂_t w - C ‖D_x w‖ = 0` on
`I ×ˢ Set.univ`.

Following Tran's proof, we double the variables on a compact ball around the test point `(t₀, x₀)`
(so only continuity of `u` and `v` on `I ×ˢ Set.univ` is needed), pass to a convergent subsequence
of maximizers `(p_m, q_m) → ((t₀, x₀), (t₀, x₀))`, and apply the viscosity sub- and supersolution
tests together with the Lipschitz bounds on `H₀`. -/
theorem viscositySubsolution_sub_of_sub_sup {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I) {C : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hv_cont : ContinuousOn v (I ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution I (fun _ x p => H₀ p x) u)
    (hv_sup : IsViscositySupersolution I (fun _ x p => H₀ p x) v) :
    IsViscositySubsolution I (fun _ _ p => -C * ‖p‖) (fun z => u z - v z) := by
  intro φ hφ t₀ ht₀ x₀ hmax
  replace hmax := (isLocalMaxOn_prod_univ_iff hI ht₀ x₀).mp hmax
  let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (t₀, x₀)
  -- Choose r > 0 so K = closedBall z₀ r ⊆ I ×ˢ univ and hmax holds on K
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hmax
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Metric.closedBall z₀ r
  have hK_comp : IsCompact K := isCompact_closedBall z₀ r
  have hK_sub_I : K ⊆ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
    intro z hz
    refine ⟨hr₁_sub ?_, trivial⟩
    rw [Metric.mem_ball]
    have h1 : dist z.1 t₀ ≤ dist z z₀ := le_max_left _ _
    have h2 : r < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
    exact lt_of_le_of_lt (le_trans h1 (Metric.mem_closedBall.mp hz)) h2
  have hK_max : ∀ z ∈ K, u z - v z - φ z ≤ u z₀ - v z₀ - φ z₀ := by
    intro z hz
    have hlt : dist z z₀ < r₂ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos))
    exact hr₂ hlt
  -- Perturb φ to ψ so (u - v) - ψ has a strict maximum on K at z₀ with same derivative at z₀
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => φ z + (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (hφ.add ((contDiff_fst.sub contDiff_const).pow 2)).add
      (((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_snd.sub contDiff_const))
  have hfd_ψ : fderiv ℝ ψ z₀ = fderiv ℝ φ z₀ := by
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ z₀) z₀ :=
      (hφ.differentiable one_ne_zero z₀).hasFDerivAt
    have hd1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 - t₀) ^ 2)
        (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ := by
      have hsub1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.1 - t₀)
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) z₀ :=
        hasFDerivAt_fst.sub_const t₀
      simpa [z₀, sub_self] using hsub1.pow 2
    have hd2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2 - x₀‖ ^ 2)
        (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ := by
      have hsub2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 - x₀)
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) z₀ :=
        hasFDerivAt_snd.sub_const x₀
      simpa [z₀, sub_self] using hsub2.norm_sq
    simpa using ((hfd_φ.fun_add hd1).fun_add hd2).fderiv
  have hψ_strict : ∀ z ∈ K, z ≠ z₀ → u z - v z - ψ z < u z₀ - v z₀ - ψ z₀ := by
    intro z hz hne
    have hle := hK_max z hz
    have hq : 0 < (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2 := by
      by_cases h1 : z.1 = t₀
      · have h2 : z.2 ≠ x₀ := fun h2 => hne (Prod.ext h1 h2)
        have hpos : 0 < ‖z.2 - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h2))
        linarith [sq_nonneg (z.1 - t₀)]
      · have hpos : 0 < (z.1 - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        linarith [sq_nonneg ‖z.2 - x₀‖]
    have hψ₀ : ψ z₀ = φ z₀ := by simp [ψ, z₀]
    dsimp only [ψ] at *
    linarith
  -- Double variables on K ×ˢ K with ε_k = 1 / (k + 1)
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have heps_pos : ∀ k, 0 < eps k := fun k => by positivity
  let Φ : ℕ → (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun k pq => u pq.1 - v pq.2 -
      (1 / (eps k) ^ 2) * (‖pq.1.2 - pq.2.2‖ ^ 2 + (pq.1.1 - pq.2.1) ^ 2) - ψ pq.1
  have hu_K : ContinuousOn u K := hu_cont.mono hK_sub_I
  have hv_K : ContinuousOn v K := hv_cont.mono hK_sub_I
  have hΦ_cont : ∀ k, ContinuousOn (Φ k) (K ×ˢ K) := fun k => by
    have h1 : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => u pq.1) (K ×ˢ K) :=
      hu_K.comp continuous_fst.continuousOn fun _ hpq => hpq.1
    have h2 : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => v pq.2) (K ×ˢ K) :=
      hv_K.comp continuous_snd.continuousOn fun _ hpq => hpq.2
    have h3 : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) =>
        (1 / (eps k) ^ 2) * (‖pq.1.2 - pq.2.2‖ ^ 2 + (pq.1.1 - pq.2.1) ^ 2)) (K ×ˢ K) :=
      (continuous_const.mul
        ((((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm.pow
          2).add
          (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).pow
            2))).continuousOn
    have h4 : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => ψ pq.1) (K ×ˢ K) :=
      (hψ_cd.continuous.comp continuous_fst).continuousOn
    exact ((h1.sub h2).sub h3).sub h4
  have hz₀_K : z₀ ∈ K := Metric.mem_closedBall_self hr_pos.le
  have hex_max : ∀ k : ℕ, ∃ pq ∈ K ×ˢ K, ∀ pq' ∈ K ×ˢ K, Φ k pq' ≤ Φ k pq := fun k =>
    (hK_comp.prod hK_comp).exists_isMaxOn ⟨(z₀, z₀), hz₀_K, hz₀_K⟩ (hΦ_cont k)
  choose pq hpq_mem hpq_max using hex_max
  let p : ℕ → ℝ × EuclideanSpace ℝ (Fin d) := fun k => (pq k).1
  let q : ℕ → ℝ × EuclideanSpace ℝ (Fin d) := fun k => (pq k).2
  have hp_K : ∀ k, p k ∈ K := fun k => (hpq_mem k).1
  have hq_K : ∀ k, q k ∈ K := fun k => (hpq_mem k).2
  -- Uniform upper bound on u(p) - v(q) - ψ(p) on K ×ˢ K
  have hobj_cont : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) => u pq.1 - v pq.2 - ψ pq.1) (K ×ˢ K) := by
    have h1 : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => u pq.1) (K ×ˢ K) :=
      hu_K.comp continuous_fst.continuousOn fun _ hpq => hpq.1
    have h2 : ContinuousOn (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => v pq.2) (K ×ˢ K) :=
      hv_K.comp continuous_snd.continuousOn fun _ hpq => hpq.2
    exact (h1.sub h2).sub (hψ_cd.continuous.comp continuous_fst).continuousOn
  obtain ⟨B, hB⟩ := ((hK_comp.prod hK_comp).image_of_continuousOn hobj_cont).bddAbove
  have hpen_le : ∀ k,
      (1 / (eps k) ^ 2) * (‖(p k).2 - (q k).2‖ ^ 2 + ((p k).1 - (q k).1) ^ 2) ≤
        (u (p k) - v (q k) - ψ (p k)) - (u z₀ - v z₀ - ψ z₀) := fun k => by
    have hle := hpq_max k (z₀, z₀) ⟨hz₀_K, hz₀_K⟩
    simp only [Φ, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero, sub_zero] at hle
    linarith
  have hsq_le : ∀ k,
      ‖(p k).2 - (q k).2‖ ^ 2 + ((p k).1 - (q k).1) ^ 2 ≤
        (B - (u z₀ - v z₀ - ψ z₀)) * (eps k) ^ 2 := fun k => by
    have hB_k : u (p k) - v (q k) - ψ (p k) ≤ B := hB ⟨pq k, hpq_mem k, rfl⟩
    have h1 : (1 / (eps k) ^ 2) * (‖(p k).2 - (q k).2‖ ^ 2 + ((p k).1 - (q k).1) ^ 2) ≤
        B - (u z₀ - v z₀ - ψ z₀) := le_trans (hpen_le k) (by linarith)
    have hpos : 0 < (eps k) ^ 2 := sq_pos_of_pos (heps_pos k)
    rw [one_div, inv_mul_le_iff₀ hpos] at h1
    linarith
  -- Extract a convergent subsequence p (σ m) → p_star ∈ K
  obtain ⟨p_star, hp_star_K, σ, hσ_strict, hp_tend⟩ := hK_comp.tendsto_subseq hp_K
  -- Show dist (p k) (q k) → 0
  have heps_tend : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq_tend : Tendsto (fun k => ‖(p k).2 - (q k).2‖ ^ 2 + ((p k).1 - (q k).1) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (heps_tend.pow 2).const_mul (B - (u z₀ - v z₀ - ψ z₀)))
      (fun k => by positivity) hsq_le
  have hdist_tend : Tendsto (fun k => dist (p k) (q k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq_tend (δ ^ 2) hδ2
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Prod.dist_eq]
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have h1 : dist (p k).1 (q k).1 < δ := by
      rw [Real.dist_eq]
      have hsq : ((p k).1 - (q k).1) ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg ‖(p k).2 - (q k).2‖]
      nlinarith [abs_nonneg ((p k).1 - (q k).1), sq_abs ((p k).1 - (q k).1)]
    have h2 : dist (p k).2 (q k).2 < δ := by
      rw [dist_eq_norm]
      have hsq : ‖(p k).2 - (q k).2‖ ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg ((p k).1 - (q k).1)]
      nlinarith [norm_nonneg ((p k).2 - (q k).2)]
    exact max_lt h1 h2
  have hq_tend : Tendsto (fun m => q (σ m)) atTop (𝓝 p_star) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp_tend (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hdist_tend.comp hσ_strict.tendsto_atTop)
      (δ / 2) (half_pos hδ)
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have h1 := hN₁ m (le_of_max_le_left hm)
    dsimp only [Function.comp_apply] at h1
    have h2 := hN₂ m (le_of_max_le_right hm)
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
    have htri := dist_triangle (q (σ m)) (p (σ m)) p_star
    rw [dist_comm (q (σ m)) (p (σ m))] at htri
    linarith
  -- Identify p_star = z₀ using strict maximality of z₀ on K
  have hp_star_eq : p_star = z₀ := by
    by_contra hne
    have hlt := hψ_strict p_star hp_star_K hne
    have hu_t : Tendsto (fun m => u (p (σ m))) atTop (𝓝 (u p_star)) :=
      (hu_K p_star hp_star_K).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
          (Eventually.of_forall fun m => hp_K (σ m)))
    have hv_t : Tendsto (fun m => v (q (σ m))) atTop (𝓝 (v p_star)) :=
      (hv_K p_star hp_star_K).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
          (Eventually.of_forall fun m => hq_K (σ m)))
    have hψ_t : Tendsto (fun m => ψ (p (σ m))) atTop (𝓝 (ψ p_star)) :=
      (hψ_cd.continuous.continuousAt.tendsto).comp hp_tend
    have hge : u z₀ - v z₀ - ψ z₀ ≤ u p_star - v p_star - ψ p_star := by
      refine ge_of_tendsto ((hu_t.sub hv_t).sub hψ_t) (Eventually.of_forall fun m => ?_)
      have hpen_nn : 0 ≤ (1 / (eps (σ m)) ^ 2) *
          (‖(p (σ m)).2 - (q (σ m)).2‖ ^ 2 + ((p (σ m)).1 - (q (σ m)).1) ^ 2) := by positivity
      linarith [hpen_le (σ m)]
    linarith
  subst hp_star_eq
  -- Equation (1983): penalty term tends to 0 along σ
  have hu_t : Tendsto (fun m => u (p (σ m))) atTop (𝓝 (u z₀)) :=
    (hu_K z₀ hz₀_K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
        (Eventually.of_forall fun m => hp_K (σ m)))
  have hv_t : Tendsto (fun m => v (q (σ m))) atTop (𝓝 (v z₀)) :=
    (hv_K z₀ hz₀_K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
        (Eventually.of_forall fun m => hq_K (σ m)))
  have hψ_t : Tendsto (fun m => ψ (p (σ m))) atTop (𝓝 (ψ z₀)) :=
    (hψ_cd.continuous.continuousAt.tendsto).comp hp_tend
  have hpen_tend : Tendsto (fun m => (1 / (eps (σ m)) ^ 2) *
      (‖(p (σ m)).2 - (q (σ m)).2‖ ^ 2 + ((p (σ m)).1 - (q (σ m)).1) ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((hu_t.sub hv_t).sub hψ_t).sub_const (u z₀ - v z₀ - ψ z₀))
      (fun m => by positivity) (fun m => hpen_le (σ m))
  -- Eventually both p (σ m) and q (σ m) lie in the open ball Metric.ball z₀ r ⊆ K
  have hp_ball : ∀ᶠ m in atTop, p (σ m) ∈ Metric.ball z₀ r :=
    hp_tend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  have hq_ball : ∀ᶠ m in atTop, q (σ m) ∈ Metric.ball z₀ r :=
    hq_tend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  -- Derive the viscosity inequality along σ for large m
  let inrCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hineq_ev : ∀ᶠ m in atTop,
      fderiv ℝ ψ (p (σ m)) (1, 0) - C * ‖(fderiv ℝ ψ (p (σ m))).comp inrCLM‖ ≤
        C * ‖(p (σ m)).2 - (q (σ m)).2‖ +
          2 * C * ((1 / (eps (σ m)) ^ 2) *
            (‖(p (σ m)).2 - (q (σ m)).2‖ ^ 2 + ((p (σ m)).1 - (q (σ m)).1) ^ 2)) := by
    filter_upwards [hp_ball, hq_ball] with m hpm hqm
    let pm := p (σ m)
    let qm := q (σ m)
    let c := 1 / (eps (σ m)) ^ 2
    have hc_pos : 0 < c := by positivity
    -- Subsolution test at pm
    let qtest₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => c * (‖z.2 - qm.2‖ ^ 2 + (z.1 - qm.1) ^ 2)
    let φ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => ψ z + qtest₁ z
    obtain ⟨hq1_cd, hq1_t, hq1_x⟩ := contDiff_and_fderiv_quad_shift c qm.1 qm.2 pm
    have hφ1_cd : ContDiff ℝ 1 φ₁ := hψ_cd.add hq1_cd
    have hpm_max : IsLocalMax (fun z => u z - φ₁ z) pm := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hpm) fun z hz => ?_
      have hle := hpq_max (σ m) (z, qm) ⟨Metric.ball_subset_closedBall hz, hq_K (σ m)⟩
      dsimp only [Φ, φ₁, qtest₁, pm, qm, c] at hle ⊢
      linarith
    have hsub_m := hu_sub φ₁ hφ1_cd pm.1 (hK_sub_I (hp_K (σ m))).1 pm.2 (hpm_max.isLocalMaxOn _)
    have hfd_φ1 : fderiv ℝ φ₁ pm = fderiv ℝ ψ pm + fderiv ℝ qtest₁ pm :=
      ((hψ_cd.differentiable one_ne_zero pm).hasFDerivAt.fun_add
        (hq1_cd.differentiable one_ne_zero pm).hasFDerivAt).fderiv
    have hsub_t : fderiv ℝ φ₁ pm (1, 0) =
        fderiv ℝ ψ pm (1, 0) + 2 * c * (pm.1 - qm.1) := by
      rw [hfd_φ1, add_apply, hq1_t]
    have hsub_x : (fderiv ℝ φ₁ pm).comp inrCLM =
        (fderiv ℝ ψ pm).comp inrCLM + (2 * c) • innerSL ℝ (pm.2 - qm.2) := by
      rw [hfd_φ1, ContinuousLinearMap.add_comp, hq1_x]
    -- Supersolution test at qm
    let φ₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => (-c) * (‖z.2 - pm.2‖ ^ 2 + (z.1 - pm.1) ^ 2)
    obtain ⟨hφ2_cd, hφ2_t, hφ2_x⟩ := contDiff_and_fderiv_quad_shift (-c) pm.1 pm.2 qm
    have hqm_min : IsLocalMin (fun z => v z - φ₂ z) qm := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hqm) fun z hz => ?_
      have hle := hpq_max (σ m) (pm, z) ⟨hp_K (σ m), Metric.ball_subset_closedBall hz⟩
      have hnsym₁ : ‖z.2 - pm.2‖ = ‖pm.2 - z.2‖ := norm_sub_rev z.2 pm.2
      have hnsym₂ : ‖qm.2 - pm.2‖ = ‖pm.2 - qm.2‖ := norm_sub_rev qm.2 pm.2
      have htsym₁ : (z.1 - pm.1) ^ 2 = (pm.1 - z.1) ^ 2 := by ring
      have htsym₂ : (qm.1 - pm.1) ^ 2 = (pm.1 - qm.1) ^ 2 := by ring
      dsimp only [Φ, φ₂, pm, qm, c] at hle ⊢
      rw [hnsym₁, hnsym₂, htsym₁, htsym₂]
      linarith
    have hsup_m := hv_sup φ₂ hφ2_cd qm.1 (hK_sub_I (hq_K (σ m))).1 qm.2 (hqm_min.isLocalMinOn _)
    have hsup_t : fderiv ℝ φ₂ qm (1, 0) = 2 * c * (pm.1 - qm.1) := by
      rw [hφ2_t]; ring
    have hsup_x : (fderiv ℝ φ₂ qm).comp inrCLM = (2 * c) • innerSL ℝ (pm.2 - qm.2) := by
      rw [hφ2_x]
      ext w
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [show qm.2 - pm.2 = -(pm.2 - qm.2) by abel, inner_neg_left]
      ring
    -- Combine subsolution and supersolution inequalities
    let ξ := (2 * c) • innerSL ℝ (pm.2 - qm.2)
    let η := (fderiv ℝ ψ pm).comp inrCLM
    rw [hsub_t, hsub_x] at hsub_m
    rw [hsup_t, hsup_x] at hsup_m
    have hcomb : fderiv ℝ ψ pm (1, 0) + H₀ (η + ξ) pm.2 - H₀ ξ qm.2 ≤ 0 := by linarith
    have hlip1 : |H₀ (η + ξ) pm.2 - H₀ ξ pm.2| ≤ C * ‖η‖ := by
      simpa [add_sub_cancel_right] using hHp (η + ξ) ξ pm.2
    have hlip2 : |H₀ ξ pm.2 - H₀ ξ qm.2| ≤ C * ‖pm.2 - qm.2‖ * (1 + ‖ξ‖) :=
      hHx ξ pm.2 qm.2
    have hnorm_ξ : ‖ξ‖ = 2 * c * ‖pm.2 - qm.2‖ := by
      simp only [ξ, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c), innerSL_apply_norm]
    have h1 : -(C * ‖η‖) ≤ H₀ (η + ξ) pm.2 - H₀ ξ pm.2 := (abs_le.mp hlip1).1
    have h2 : -(C * ‖pm.2 - qm.2‖ * (1 + ‖ξ‖)) ≤ H₀ ξ pm.2 - H₀ ξ qm.2 := (abs_le.mp hlip2).1
    have hsq_nonneg : 0 ≤ (pm.1 - qm.1) ^ 2 := sq_nonneg _
    have halg : C * ‖pm.2 - qm.2‖ * (1 + 2 * c * ‖pm.2 - qm.2‖) =
        C * ‖pm.2 - qm.2‖ + 2 * C * (c * ‖pm.2 - qm.2‖ ^ 2) := by ring
    have hmono : c * ‖pm.2 - qm.2‖ ^ 2 ≤ c * (‖pm.2 - qm.2‖ ^ 2 + (pm.1 - qm.1) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsq_nonneg) hc_pos.le
    rw [hnorm_ξ, halg] at h2
    have h2' : -(C * ‖pm.2 - qm.2‖ +
        2 * C * (c * (‖pm.2 - qm.2‖ ^ 2 + (pm.1 - qm.1) ^ 2))) ≤ H₀ ξ pm.2 - H₀ ξ qm.2 := by
      nlinarith
    linarith
  -- Pass to the limit m → ∞
  have hfd_tend : Tendsto (fun m => fderiv ℝ ψ (p (σ m))) atTop (𝓝 (fderiv ℝ ψ z₀)) :=
    (hψ_cd.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hp_tend
  have htime_tend : Tendsto (fun m => fderiv ℝ ψ (p (σ m)) (1, 0)) atTop
      (𝓝 (fderiv ℝ ψ z₀ (1, 0))) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.tendsto _
      |>.comp hfd_tend
  have hspace_tend : Tendsto (fun m => (fderiv ℝ ψ (p (σ m))).comp inrCLM) atTop
      (𝓝 ((fderiv ℝ ψ z₀).comp inrCLM)) := by
    have hcomp_cont : Continuous (fun L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ =>
        L.comp inrCLM) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrCLM |>.continuous
    exact hcomp_cont.continuousAt.tendsto.comp hfd_tend
  have hlhs_tend : Tendsto
      (fun m => fderiv ℝ ψ (p (σ m)) (1, 0) - C * ‖(fderiv ℝ ψ (p (σ m))).comp inrCLM‖) atTop
      (𝓝 (fderiv ℝ ψ z₀ (1, 0) - C * ‖(fderiv ℝ ψ z₀).comp inrCLM‖)) :=
    htime_tend.sub (hspace_tend.norm.const_mul C)
  have hx_diff_tend : Tendsto (fun m => ‖(p (σ m)).2 - (q (σ m)).2‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hdist_tend.comp hσ_strict.tendsto_atTop) (fun _ => norm_nonneg _) fun m => ?_
    rw [Function.comp_apply, Prod.dist_eq, ← dist_eq_norm]
    exact le_max_right _ _
  have hrhs_tend : Tendsto
      (fun m => C * ‖(p (σ m)).2 - (q (σ m)).2‖ +
        2 * C * ((1 / (eps (σ m)) ^ 2) *
          (‖(p (σ m)).2 - (q (σ m)).2‖ ^ 2 + ((p (σ m)).1 - (q (σ m)).1) ^ 2)))
      atTop (𝓝 0) := by
    simpa using (hx_diff_tend.const_mul C).add (hpen_tend.const_mul (2 * C))
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hineq_ev
  rw [hfd_ψ] at hlim
  dsimp only [z₀, inrCLM] at hlim ⊢
  linarith

/-! ### C¹ nondecreasing Hermite cutoff for Lemma 1.41 -/

private def hermiteCutoff (a b M s : ℝ) : ℝ :=
  if s ≤ a then 0
  else if b ≤ s then M
  else M * (3 * ((s - a) / (b - a)) ^ 2 - 2 * ((s - a) / (b - a)) ^ 3)

private def hermiteDeriv (a b M s : ℝ) : ℝ :=
  if s ≤ a then 0
  else if b ≤ s then 0
  else (6 * M / (b - a)) * ((s - a) / (b - a)) * (1 - (s - a) / (b - a))

private theorem hermiteCutoff_of_le {a b M s : ℝ} (hs : s ≤ a) :
    hermiteCutoff a b M s = 0 := by
  simp [hermiteCutoff, hs]

private theorem hermiteCutoff_of_ge {a b M s : ℝ} (hab : a < b) (hs : b ≤ s) :
    hermiteCutoff a b M s = M := by
  have hna : ¬ s ≤ a := not_le.mpr (lt_of_lt_of_le hab hs)
  simp [hermiteCutoff, hna, hs]

private theorem hermiteCutoff_bounds {a b M s : ℝ} (hab : a < b) (hM : 0 ≤ M) :
    0 ≤ hermiteCutoff a b M s ∧ hermiteCutoff a b M s ≤ M := by
  unfold hermiteCutoff
  split_ifs with h1 h2
  · exact ⟨le_rfl, hM⟩
  · exact ⟨hM, le_rfl⟩
  · push Not at h1 h2
    have hL : 0 < b - a := sub_pos.mpr hab
    set u := (s - a) / (b - a)
    have hu0 : 0 < u := div_pos (sub_pos.mpr h1) hL
    have hu1 : u < 1 := (div_lt_one hL).mpr (sub_lt_sub_right h2 a)
    have hlo : 0 ≤ 3 * u ^ 2 - 2 * u ^ 3 := by nlinarith
    have hhi : 3 * u ^ 2 - 2 * u ^ 3 ≤ 1 := by
      have hfac : 1 - (3 * u ^ 2 - 2 * u ^ 3) = (1 - u) ^ 2 * (1 + 2 * u) := by ring
      have : 0 ≤ (1 - u) ^ 2 * (1 + 2 * u) := by positivity
      linarith
    exact ⟨mul_nonneg hM hlo, by nlinarith⟩

private theorem hermiteDeriv_bounds {a b M s : ℝ} (hab : a < b) (hM : 0 ≤ M) :
    0 ≤ hermiteDeriv a b M s ∧ hermiteDeriv a b M s ≤ 6 * M / (b - a) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  unfold hermiteDeriv
  split_ifs with h1 h2
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨le_rfl, by positivity⟩
  · push Not at h1 h2
    set u := (s - a) / (b - a)
    have hu0 : 0 < u := div_pos (sub_pos.mpr h1) hL
    have hu1 : u < 1 := (div_lt_one hL).mpr (sub_lt_sub_right h2 a)
    have hprod_nn : 0 ≤ u * (1 - u) := mul_nonneg hu0.le (by linarith)
    have hprod_le : u * (1 - u) ≤ 1 := by nlinarith
    have hc : 0 ≤ 6 * M / (b - a) := by positivity
    exact ⟨by nlinarith, by nlinarith⟩

private theorem hasDerivAt_hermiteCutoff {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M) (s : ℝ) :
    HasDerivAt (hermiteCutoff a b M) (hermiteDeriv a b M s) s := by
  have hL : 0 < b - a := sub_pos.mpr hab
  by_cases hlt_a : s < a
  · have hev : hermiteCutoff a b M =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt_a] with y hy
      exact hermiteCutoff_of_le (le_of_lt hy)
    have hd : hermiteDeriv a b M s = 0 := by simp [hermiteDeriv, le_of_lt hlt_a]
    rw [hd]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases heq_a : s = a
    · subst s
      have hd : hermiteDeriv a b M a = 0 := by simp [hermiteDeriv]
      rw [hd, hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let δ := min (b - a) (ε * (b - a) ^ 2 / (3 * (M + 1)))
      have hδ : 0 < δ := lt_min hL (by positivity)
      refine ⟨δ, hδ, fun t ht_ne ht_lt => ?_⟩
      rw [Real.dist_eq, sub_zero] at ht_lt ⊢
      have ht_abs : |t| < δ := ht_lt
      have hfa : hermiteCutoff a b M a = 0 := hermiteCutoff_of_le le_rfl
      simp only [smul_eq_mul, hfa, sub_zero]
      by_cases ht_pos : t ≤ 0
      · have hle : a + t ≤ a := by linarith
        rw [hermiteCutoff_of_le hle, mul_zero, abs_zero]
        exact hε
      · push Not at ht_pos
        have hlt_b : a + t < b := by
          have h1 : t < b - a :=
            lt_of_le_of_lt (le_abs_self t) (lt_of_lt_of_le ht_abs (min_le_left _ _))
          linarith
        have hna : ¬ a + t ≤ a := by linarith
        have hnb : ¬ b ≤ a + t := not_le.mpr hlt_b
        simp only [hermiteCutoff, hna, hnb, ↓reduceIte, add_sub_cancel_left]
        set u := t / (b - a)
        have hu0 : 0 < u := div_pos ht_pos hL
        have hu1 : u < 1 := (div_lt_one hL).mpr (by linarith)
        have hval : t⁻¹ * (M * (3 * u ^ 2 - 2 * u ^ 3)) =
            (M / (b - a)) * u * (3 - 2 * u) := by
          dsimp only [u]; field_simp [ht_pos.ne', hL.ne']
        have hmu_nn : 0 ≤ (M / (b - a)) * u := mul_nonneg (div_nonneg hM hL.le) hu0.le
        rw [hval, abs_of_nonneg (by nlinarith)]
        have hstep : (M / (b - a)) * u * (3 - 2 * u) ≤ (3 * (M + 1) / (b - a) ^ 2) * t := by
          have : (M / (b - a)) * u * (3 - 2 * u) ≤ (M / (b - a)) * u * 3 := by nlinarith
          have hrewrite : (M / (b - a)) * u * 3 = (3 * M / (b - a) ^ 2) * t := by
            dsimp only [u]; field_simp [hL.ne']
          have hleM : 3 * M / (b - a) ^ 2 ≤ 3 * (M + 1) / (b - a) ^ 2 := by
            gcongr; linarith
          nlinarith
        have ht_bd : t < ε * (b - a) ^ 2 / (3 * (M + 1)) :=
          lt_of_le_of_lt (le_abs_self t) (lt_of_lt_of_le ht_abs (min_le_right _ _))
        have hmul : (3 * (M + 1) / (b - a) ^ 2) * t < ε := by
          have hpos : (0 : ℝ) < 3 * (M + 1) / (b - a) ^ 2 := by positivity
          have := mul_lt_mul_of_pos_left ht_bd hpos
          have hsimp : 3 * (M + 1) / (b - a) ^ 2 * (ε * (b - a) ^ 2 / (3 * (M + 1))) = ε := by
            field_simp [hL.ne', (by positivity : (0 : ℝ) < M + 1).ne']
          linarith
        exact lt_of_le_of_lt hstep hmul
    · have ha_lt : a < s := lt_of_le_of_ne (not_lt.mp hlt_a) (Ne.symm heq_a)
      by_cases hlt_b : s < b
      · have hev : hermiteCutoff a b M =ᶠ[𝓝 s]
            fun y => M * (3 * ((y - a) / (b - a)) ^ 2 - 2 * ((y - a) / (b - a)) ^ 3) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ha_lt, hlt_b⟩] with y hy
          have h1 : ¬ y ≤ a := not_le.mpr hy.1
          have h2 : ¬ b ≤ y := not_le.mpr hy.2
          simp [hermiteCutoff, h1, h2]
        have hu : HasDerivAt (fun y => (y - a) / (b - a)) (1 / (b - a)) s := by
          simpa using ((hasDerivAt_id s).sub_const a).div_const (b - a)
        have hpoly : HasDerivAt
            (fun y => M * (3 * ((y - a) / (b - a)) ^ 2 - 2 * ((y - a) / (b - a)) ^ 3))
            (M * (3 * (2 * ((s - a) / (b - a)) ^ (2 - 1) * (1 / (b - a))) -
              2 * (3 * ((s - a) / (b - a)) ^ (3 - 1) * (1 / (b - a))))) s :=
          (((hu.pow 2).const_mul 3).sub ((hu.pow 3).const_mul 2)).const_mul M
        have hder_eq : M * (3 * (2 * ((s - a) / (b - a)) ^ (2 - 1) * (1 / (b - a))) -
              2 * (3 * ((s - a) / (b - a)) ^ (3 - 1) * (1 / (b - a)))) =
            hermiteDeriv a b M s := by
          have h1 : ¬ s ≤ a := not_le.mpr ha_lt
          have h2 : ¬ b ≤ s := not_le.mpr hlt_b
          simp only [hermiteDeriv, h1, h2, ↓reduceIte]
          ring
        rw [← hder_eq]
        exact hpoly.congr_of_eventuallyEq hev
      · by_cases heq_b : s = b
        · subst s
          have hd : hermiteDeriv a b M b = 0 := by
            simp [hermiteDeriv]
          rw [hd, hasDerivAt_iff_tendsto_slope_zero]
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          let δ := min (b - a) (ε * (b - a) ^ 2 / (3 * (M + 1)))
          have hδ : 0 < δ := lt_min hL (by positivity)
          refine ⟨δ, hδ, fun t ht_ne ht_lt => ?_⟩
          rw [Real.dist_eq, sub_zero] at ht_lt ⊢
          have ht_abs : |t| < δ := ht_lt
          have hfb : hermiteCutoff a b M b = M := hermiteCutoff_of_ge hab le_rfl
          simp only [smul_eq_mul, hfb]
          by_cases ht_nn : 0 ≤ t
          · have hge : b ≤ b + t := by linarith
            rw [hermiteCutoff_of_ge hab hge, sub_self, mul_zero, abs_zero]
            exact hε
          · push Not at ht_nn
            have ha_lt_bt : a < b + t := by
              have h1 : -t < b - a :=
                lt_of_le_of_lt (neg_le_abs t) (lt_of_lt_of_le ht_abs (min_le_left _ _))
              linarith
            have hna : ¬ b + t ≤ a := not_le.mpr ha_lt_bt
            have hnb : ¬ b ≤ b + t := by linarith
            simp only [hermiteCutoff, hna, hnb, ↓reduceIte]
            set v := (-t) / (b - a)
            have hv0 : 0 < v := div_pos (neg_pos.mpr ht_nn) hL
            have hv1 : v < 1 := (div_lt_one hL).mpr (by linarith)
            have hu_eq : (b + t - a) / (b - a) = 1 - v := by
              dsimp [v]; field_simp [hL.ne']; ring
            rw [hu_eq]
            have hval : t⁻¹ * (M * (3 * (1 - v) ^ 2 - 2 * (1 - v) ^ 3) - M) =
                (M / (b - a)) * v * (3 - 2 * v) := by
              dsimp only [v]; field_simp [ht_nn.ne, hL.ne']; ring
            have hmv_nn : 0 ≤ (M / (b - a)) * v := mul_nonneg (div_nonneg hM hL.le) hv0.le
            rw [hval, abs_of_nonneg (by nlinarith)]
            have hstep : (M / (b - a)) * v * (3 - 2 * v) ≤
                (3 * (M + 1) / (b - a) ^ 2) * (-t) := by
              have : (M / (b - a)) * v * (3 - 2 * v) ≤ (M / (b - a)) * v * 3 := by nlinarith
              have hrewrite : (M / (b - a)) * v * 3 = (3 * M / (b - a) ^ 2) * (-t) := by
                dsimp only [v]; field_simp [hL.ne']
              have hleM : 3 * M / (b - a) ^ 2 ≤ 3 * (M + 1) / (b - a) ^ 2 := by
                gcongr; linarith
              nlinarith
            have ht_bd : -t < ε * (b - a) ^ 2 / (3 * (M + 1)) :=
              lt_of_le_of_lt (neg_le_abs t) (lt_of_lt_of_le ht_abs (min_le_right _ _))
            have hmul : (3 * (M + 1) / (b - a) ^ 2) * (-t) < ε := by
              have hpos : (0 : ℝ) < 3 * (M + 1) / (b - a) ^ 2 := by positivity
              have := mul_lt_mul_of_pos_left ht_bd hpos
              have hsimp : 3 * (M + 1) / (b - a) ^ 2 * (ε * (b - a) ^ 2 / (3 * (M + 1))) = ε := by
                field_simp [hL.ne', (by positivity : (0 : ℝ) < M + 1).ne']
              linarith
            exact lt_of_le_of_lt hstep hmul
        · have hb_lt : b < s := lt_of_le_of_ne (not_lt.mp hlt_b) (Ne.symm heq_b)
          have hev : hermiteCutoff a b M =ᶠ[𝓝 s] fun _ => M := by
            filter_upwards [isOpen_Ioi.mem_nhds hb_lt] with y hy
            exact hermiteCutoff_of_ge hab (le_of_lt hy)
          have hd : hermiteDeriv a b M s = 0 := by
            simp [hermiteDeriv, not_le.mpr ha_lt, le_of_lt hb_lt]
          rw [hd]
          exact (hasDerivAt_const s M).congr_of_eventuallyEq hev

/-! ### Lemma 1.41: Nonpositivity in the backward cone -/

/-- **Cone bound for the front-propagation equation** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, Lemma 1.41, label `lem: finite speed 2`, `chapter1-HJ.tex`, lines 2006–2013;
proof lines 2018–2055):

Let `C > 0` and `R > 0`. Suppose `w` is bounded and uniformly continuous on `[0, R / C] × ℝ^d`,
is a viscosity subsolution of `∂_t w - C ‖D_x w‖ = 0` on `(0, R / C) × ℝ^d`, and satisfies
`w(0, x) ≤ 0` for all `x ∈ B(0, R)`. Then `w(t, x) ≤ 0` for all `t ∈ [0, R / C]` and all
`x ∈ B(0, R - C t)`.

Following Tran's proof, for each `(t, x)` with `0 < t` and `‖x‖ < R - C t`, we choose
`ε = (R - C t - ‖x‖) / 2 > 0` and construct the `C¹` nondecreasing cutoff barrier
`ψ^ε(s, y) = ξ_ε(‖y‖ + C s)` with `ξ_ε = 0` on `(-∞, R - ε]` and `ξ_ε = M` on `[R, ∞)`,
verify that `ψ^ε` is a classical (hence viscosity) supersolution on `(0, t) × ℝ^d`, and apply
`viscosity_comparison` on `[0, t] × ℝ^d`. -/
theorem viscositySubsolution_nonpos_in_cone {d : ℕ}
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_bdd : Bornology.IsBounded (w '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))
    (hw_uc : UniformContinuousOn w (Set.Icc 0 (R / C) ×ˢ Set.univ))
    (hw_sub : IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun _ _ p => -C * ‖p‖) w)
    (hinit : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, w (0, x) ≤ 0) :
    ∀ t ∈ Set.Icc 0 (R / C),
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - C * t), w (t, x) ≤ 0 := by
  intro t ht x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  -- Case t = 0: immediate from hinit
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [mul_zero, sub_zero] at hx
    exact hinit x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  -- Case 0 < t: obtain upper bound M ≥ 0 on [0, R / C] × ℝ^d
  obtain ⟨M₀, hM₀⟩ := hw_bdd.subset_closedBall 0
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hw_le_M : ∀ p ∈ Set.Icc 0 (R / C) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      w p ≤ M := fun p hp => by
    have hmem : w p ∈ Metric.closedBall (0 : ℝ) M₀ := hM₀ ⟨p, hp, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact le_trans (le_abs_self (w p)) (le_trans hmem (le_max_right _ _))
  -- Choose ε = (R - C * t - ‖x‖) / 2 > 0
  let ε : ℝ := (R - C * t - ‖x‖) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt_R : ε < R := by
    have : 0 ≤ C * t := mul_nonneg hC.le ht_pos.le
    have : 0 ≤ ‖x‖ := norm_nonneg x
    dsimp only [ε]; linarith
  have hlt_b : R - ε < R := by linarith
  have hCt_lt : C * t < R - ε := by
    have : 0 ≤ ‖x‖ := norm_nonneg x
    dsimp only [ε]; linarith
  -- Barrier ψ(s, y) = hermiteCutoff (R - ε) R M (‖y‖ + C * s)
  let ξ : ℝ → ℝ := hermiteCutoff (R - ε) R M
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => ξ (‖z.2‖ + C * z.1)
  -- ψ is bounded on [0, t] × ℝ^d
  have hψ_bdd : Bornology.IsBounded (ψ '' (Set.Icc 0 t ×ˢ Set.univ)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, fun _ ⟨z, _, hz⟩ => ?_⟩
    subst hz
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hb := hermiteCutoff_bounds hlt_b hM_nn (s := ‖z.2‖ + C * z.1)
    rw [abs_of_nonneg hb.1]
    exact hb.2
  -- ψ is globally Lipschitz, hence uniformly continuous on [0, t] × ℝ^d
  have hξ_lip : LipschitzWith ⟨6 * M / ε, by positivity⟩ ξ := by
    have hK : ∀ s, ‖deriv ξ s‖ ≤ 6 * M / ε := fun s => by
      have hd := hasDerivAt_hermiteCutoff hlt_b hM_nn s
      rw [hd.deriv]
      have hb := hermiteDeriv_bounds hlt_b hM_nn (s := s)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      have hsub : R - (R - ε) = ε := by ring
      simpa [hsub] using hb.2
    exact lipschitzWith_of_nnnorm_deriv_le
      (fun s => (hasDerivAt_hermiteCutoff hlt_b hM_nn s).differentiableAt)
      (fun s => by exact_mod_cast hK s)
  have harg_lip : LipschitzWith ⟨1 + C, by positivity⟩
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2‖ + C * z.1) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [Real.dist_eq]
    have h1 : |‖z₁.2‖ - ‖z₂.2‖| ≤ dist z₁ z₂ := by
      have := abs_norm_sub_norm_le z₁.2 z₂.2
      rw [← dist_eq_norm] at this
      exact le_trans this (le_max_right _ _)
    have h2 : |C * (z₁.1 - z₂.1)| ≤ C * dist z₁ z₂ := by
      rw [abs_mul, abs_of_pos hC]
      exact mul_le_mul_of_nonneg_left (le_max_left (dist z₁.1 z₂.1) (dist z₁.2 z₂.2)) hC.le
    have htri : |(‖z₁.2‖ + C * z₁.1) - (‖z₂.2‖ + C * z₂.1)| ≤
        |‖z₁.2‖ - ‖z₂.2‖| + |C * (z₁.1 - z₂.1)| := by
      rw [show (‖z₁.2‖ + C * z₁.1) - (‖z₂.2‖ + C * z₂.1) =
        (‖z₁.2‖ - ‖z₂.2‖) + C * (z₁.1 - z₂.1) by ring]
      exact abs_add_le _ _
    change |(‖z₁.2‖ + C * z₁.1) - (‖z₂.2‖ + C * z₂.1)| ≤ (1 + C) * dist z₁ z₂
    linarith
  have hψ_uc : UniformContinuousOn ψ (Set.Icc 0 t ×ˢ Set.univ) :=
    (hξ_lip.comp harg_lip).uniformContinuous.uniformContinuousOn
  -- ψ is a classical (hence viscosity) supersolution on (0, t) × ℝ^d
  have hψ_diff_pde : ∀ s ∈ Set.Ioo 0 t, ∀ y : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ ψ (s, y) ∧
        0 ≤ deriv (fun s' => ψ (s', y)) s + (-C * ‖fderiv ℝ (fun y' => ψ (s, y')) y‖) := by
    intro s hs y
    by_cases hy : y = 0
    · subst hy
      -- Near (s, 0), ‖y'‖ + C * s' < R - ε, so ψ = 0 identically
      have hs_lt : C * s < R - ε := lt_trans (mul_lt_mul_of_pos_left hs.2 hC) hCt_lt
      let δ := (R - ε - C * s) / (2 * (C + 1))
      have hδ_pos : 0 < δ := by positivity
      have hev : ψ =ᶠ[𝓝 (s, (0 : EuclideanSpace ℝ (Fin d)))] fun _ => 0 := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds (s, 0) hδ_pos) fun z hz => ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right] at hz
        have hz1 : z.1 - s < δ := lt_of_le_of_lt (le_abs_self _) hz.1
        have hz2 : ‖z.2‖ < δ := hz.2
        have harg_le : ‖z.2‖ + C * z.1 ≤ R - ε := by
          have : δ * (C + 1) = (R - ε - C * s) / 2 := by
            dsimp [δ]; field_simp [(by positivity : (0 : ℝ) < C + 1).ne']
          nlinarith
        exact hermiteCutoff_of_le harg_le
      have hdiff : DifferentiableAt ℝ ψ (s, 0) :=
        (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
      have hev_t : (fun s' => ψ (s', 0)) =ᶠ[𝓝 s] fun _ => 0 :=
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hev
      have hev_x : (fun y' => ψ (s, y')) =ᶠ[𝓝 0] fun _ => 0 :=
        ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hev
      have hdt : deriv (fun s' => ψ (s', 0)) s = 0 := by
        rw [hev_t.deriv_eq, deriv_const]
      have hdx : fderiv ℝ (fun y' => ψ (s, y')) 0 = 0 := by
        rw [hev_x.fderiv_eq, fderiv_const_apply]
      refine ⟨hdiff, ?_⟩
      rw [hdt, hdx, norm_zero, mul_zero, add_zero]
    · -- Away from y = 0, both ‖y‖ and ξ are differentiable
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hnorm_fd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) => ‖y'‖)
          ((‖y‖⁻¹) • innerSL ℝ y) y := by
        have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hy_pos).ne').comp_hasFDerivAt y
          (hasStrictFDerivAt_norm_sq y).hasFDerivAt
        have hsimp : ((fun x => Real.sqrt x) ∘ fun y' : EuclideanSpace ℝ (Fin d) => ‖y'‖ ^ 2) =
            fun y' => ‖y'‖ := by
          ext y'; exact Real.sqrt_sq (norm_nonneg y')
        rw [hsimp, Real.sqrt_sq hy_pos.le] at hsqrt
        refine hsqrt.congr_fderiv ?_
        ext v
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
          two_smul, add_apply]
        field_simp [hy_pos.ne']
        ring
      have harg_fd : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2‖ + C * z.1)
          (((‖y‖⁻¹) • innerSL ℝ y).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) +
            C • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) (s, y) :=
        (hnorm_fd.comp (s, y) hasFDerivAt_snd).fun_add (hasFDerivAt_fst.const_mul C)
      have hξ_d := hasDerivAt_hermiteCutoff hlt_b hM_nn (‖y‖ + C * s)
      have hψ_fd := hξ_d.comp_hasFDerivAt (s, y) harg_fd
      have hdt : deriv (fun s' => ψ (s', y)) s =
          hermiteDeriv (R - ε) R M (‖y‖ + C * s) * C := by
        have harg_t : HasDerivAt (fun s' : ℝ => ‖y‖ + C * s') C s := by
          simpa using (hasDerivAt_const s ‖y‖).fun_add ((hasDerivAt_id s).const_mul C)
        exact (hξ_d.comp s harg_t).deriv
      have hdx : fderiv ℝ (fun y' => ψ (s, y')) y =
          hermiteDeriv (R - ε) R M (‖y‖ + C * s) • ((‖y‖⁻¹) • innerSL ℝ y) := by
        have harg_x : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) => ‖y'‖ + C * s)
            ((‖y‖⁻¹) • innerSL ℝ y) y := by
          simpa using hnorm_fd.add_const (C * s)
        exact (hξ_d.comp_hasFDerivAt y harg_x).fderiv
      have hder_nn : 0 ≤ hermiteDeriv (R - ε) R M (‖y‖ + C * s) :=
        (hermiteDeriv_bounds hlt_b hM_nn).1
      have hnorm_dx : ‖fderiv ℝ (fun y' => ψ (s, y')) y‖ =
          hermiteDeriv (R - ε) R M (‖y‖ + C * s) := by
        rw [hdx, norm_smul, norm_smul, Real.norm_of_nonneg hder_nn,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), innerSL_apply_norm,
          inv_mul_cancel₀ hy_pos.ne', mul_one]
      refine ⟨hψ_fd.differentiableAt, ?_⟩
      rw [hdt, hnorm_dx]
      linarith
  have hψ_sup : IsViscositySupersolution (Set.Ioo 0 t) (fun _ _ p => -C * ‖p‖) ψ :=
    isViscositySupersolution_of_classical isOpen_Ioo
      (fun s hs y => (hψ_diff_pde s hs y).1)
      (fun s hs y => (hψ_diff_pde s hs y).2)
  -- Restrict w's hypotheses from [0, R / C] to [0, t]
  have hsub_Icc : Set.Icc 0 t ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Set.Icc 0 (R / C) ×ˢ Set.univ :=
    Set.prod_mono (Set.Icc_subset_Icc_right ht.2) Subset.rfl
  have hw_bdd_t : Bornology.IsBounded (w '' (Set.Icc 0 t ×ˢ Set.univ)) :=
    hw_bdd.subset (Set.image_mono hsub_Icc)
  have hw_uc_t : UniformContinuousOn w (Set.Icc 0 t ×ˢ Set.univ) := hw_uc.mono hsub_Icc
  have hw_sub_t : IsViscositySubsolution (Set.Ioo 0 t) (fun _ _ p => -C * ‖p‖) w :=
    isViscositySubsolution_mono isOpen_Ioo (Set.Ioo_subset_Ioo_right ht.2) hw_sub
  -- Initial condition w (0, y) ≤ ψ (0, y) for all y ∈ ℝ^d
  have hinit_ψ : ∀ y : EuclideanSpace ℝ (Fin d), w (0, y) ≤ ψ (0, y) := fun y => by
    by_cases hy : ‖y‖ < R
    · have h0 : w (0, y) ≤ 0 := hinit y (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      have hψ0 : 0 ≤ ψ (0, y) := (hermiteCutoff_bounds hlt_b hM_nn).1
      exact le_trans h0 hψ0
    · push Not at hy
      have hleM : w (0, y) ≤ M := hw_le_M (0, y) ⟨⟨le_rfl, (div_pos hR hC).le⟩, trivial⟩
      have hψM : ψ (0, y) = M := by
        dsimp [ψ, ξ]
        rw [mul_zero, add_zero]
        exact hermiteCutoff_of_ge hlt_b hy
      linarith
  -- Apply viscosity_comparison to H₀(p, _) = -C * ‖p‖ on [0, t] × ℝ^d
  have hHp_front : ∀ (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (_ : EuclideanSpace ℝ (Fin d)),
      |(-C * ‖p‖) - (-C * ‖q‖)| ≤ C * ‖p - q‖ := fun p q _ => by
    rw [show -C * ‖p‖ - -C * ‖q‖ = C * (‖q‖ - ‖p‖) by ring, abs_mul, abs_of_pos hC]
    have hrev : |‖q‖ - ‖p‖| ≤ ‖p - q‖ := by
      simpa [norm_sub_rev] using abs_norm_sub_norm_le q p
    exact mul_le_mul_of_nonneg_left hrev hC.le
  have hHx_front : ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)),
      |(-C * ‖p‖) - (-C * ‖p‖)| ≤ C * ‖x₁ - x₂‖ * (1 + ‖p‖) := fun p x₁ x₂ => by
    rw [sub_self, abs_zero]
    positivity
  have hcomp := viscosity_comparison ht_pos hC.le hHp_front hHx_front
    hw_bdd_t hw_uc_t hψ_bdd hψ_uc hw_sub_t hψ_sup hinit_ψ (t, x) ⟨⟨ht_pos.le, le_rfl⟩, trivial⟩
  have hψ_tx : ψ (t, x) = 0 := hermiteCutoff_of_le (by dsimp only [ε]; linarith)
  linarith

end PDEBase.HamiltonJacobi
