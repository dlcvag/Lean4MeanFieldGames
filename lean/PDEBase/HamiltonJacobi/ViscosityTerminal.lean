/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityBasics

/-!
# Viscosity solutions at a terminal time

Following L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 10.2, Lemma
("Extrema at a terminal time", printed pp. 586–587), we prove that the viscosity subsolution and
supersolution inequalities for `∂_t u + H₀(D_x u, x) = 0` on `(0, T) × ℝ^d` extend to local
extrema relative to `(0, T] × ℝ^d`, i.e. including the terminal time `t₀ = T`.

## Main declarations

* `PDEBase.HamiltonJacobi.viscositySubsolution_terminal_max`: terminal-time subsolution
  inequality (Evans §10.2, Lemma, printed pp. 586–587, maximum case).
* `PDEBase.HamiltonJacobi.viscositySupersolution_terminal_min`: terminal-time supersolution
  inequality (Evans §10.2, Lemma, printed pp. 586–587, minimum case).
* `PDEBase.HamiltonJacobi.viscositySolution_terminal_extrema`: combined terminal-time lemma for
  viscosity solutions (Evans §10.2, Lemma, printed pp. 586–587).
-/

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private theorem contDiff_barrier_cutoff
    {T a ε : ℝ} (ha : a < T) :
    let χ : ContDiffBump a := ⟨(T - a) / 4, (T - a) / 2, by linarith, by linarith⟩
    ContDiff ℝ 1 (fun t : ℝ => (χ t : ℝ) * (ε / (T - t))) ∧
      (fun t : ℝ => (χ t : ℝ) * (ε / (T - t))) =ᶠ[𝓝 a] (fun t : ℝ => ε / (T - t)) := by
  intro χ
  have htsupp : tsupport (χ : ℝ → ℝ) ⊆ Set.Iio T := by
    rw [χ.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have hle : t - a ≤ (T - a) / 2 := (abs_le.mp ht).2
    change t < T
    linarith
  have hdiv : ContDiffOn ℝ 1 (fun t : ℝ => ε / (T - t)) (Set.Iio T) := by
    refine contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) ?_
    intro t ht
    exact sub_ne_zero.mpr (ne_of_gt ht)
  refine ⟨contDiff_iff_contDiffAt.mpr fun t => ?_, ?_⟩
  · by_cases ht : t < T
    · exact ((χ.contDiff (n := 1)).contDiffAt).mul (hdiv.contDiffAt (isOpen_Iio.mem_nhds ht))
    · have ht_not : t ∉ tsupport (χ : ℝ → ℝ) := fun hmem => ht (htsupp hmem)
      have hev : (fun s : ℝ => (χ s : ℝ) * (ε / (T - s))) =ᶠ[𝓝 t] 0 := by
        filter_upwards [(isClosed_tsupport (χ : ℝ → ℝ)).isOpen_compl.mem_nhds ht_not] with s hs
        have hχ0 : (χ s : ℝ) = 0 := image_eq_zero_of_notMem_tsupport hs
        simp [hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [Metric.ball_mem_nhds a (by linarith : 0 < (T - a) / 4)] with t ht
    have h1 : (χ t : ℝ) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
    simp [h1]

private theorem hasFDerivAt_quad_penalty
    {d : ℕ} (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - z₀.1) ^ 2 + ‖p.2 - z₀.2‖ ^ 2) ∧
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - z₀.1) ^ 2 + ‖p.2 - z₀.2‖ ^ 2) z₀ =
        0 := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - z₀.1) ^ 2) :=
    (contDiff_fst.sub contDiff_const).pow 2
  have h2 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖p.2 - z₀.2‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_snd.sub contDiff_const)
  refine ⟨h1.add h2, ?_⟩
  have hd1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - z₀.1) ^ 2)
      (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ := by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.1 - z₀.1)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) z₀ :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).sub
        (hasFDerivAt_const z₀.1 z₀) |>.congr_fderiv (by simp)
    have hpow := (hasDerivAt_pow 2 (z₀.1 - z₀.1)).comp_hasFDerivAt z₀ hsub
    exact hpow.congr_fderiv (by simp [sub_self])
  have hd2 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖p.2 - z₀.2‖ ^ 2)
      (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ := by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.2 - z₀.2)
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) z₀ :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).sub
        (hasFDerivAt_const z₀.2 z₀) |>.congr_fderiv (by simp)
    exact hsub.norm_sq.congr_fderiv (by simp [sub_self])
  have hsum : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - z₀.1) ^ 2 + ‖p.2 - z₀.2‖ ^ 2)
      (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ :=
    (hd1.add hd2).congr_fderiv (by simp)
  exact hsum.fderiv

private theorem hasFDerivAt_barrier_snd
    {d : ℕ} {T ε : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z.1 < T) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ε / (T - p.1))
      ((ε / (T - z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) z := by
  have hne : T - z.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz)
  have hlin : HasDerivAt (fun t : ℝ => T - t) (-1) z.1 := by
    simpa using (hasDerivAt_id z.1).const_sub T
  have hinv : HasDerivAt (fun t : ℝ => ε / (T - t)) (ε / (T - z.1) ^ 2) z.1 := by
    have h := (hasDerivAt_const z.1 ε).div hlin hne
    convert h using 1
    ring
  have hcomp := hinv.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ)
    (F := EuclideanSpace ℝ (Fin d)) (p := z))
  exact hcomp

/-- **Extrema at a terminal time: subsolution case** (Evans, *Partial Differential Equations*,
2nd ed., §10.2, Lemma, printed pp. 586–587).

If `u` is continuous on `(0, T] × ℝ^d` and is a viscosity subsolution of
`∂_t u + H₀(D_x u, x) = 0` on `(0, T) × ℝ^d` with `H₀` continuous, then the subsolution
inequality holds at every point `(t₀, x₀) ∈ (0, T] × ℝ^d` (including `t₀ = T`) where `u - φ`
attains a local maximum relative to `(0, T] × ℝ^d` for `φ ∈ C^1(ℝ × ℝ^d)`. -/
theorem viscositySubsolution_terminal_max
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : Continuous (Function.uncurry H₀))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))
    (hsub : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) (x₀ : EuclideanSpace ℝ (Fin d))
    (hmax : IsLocalMaxOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀)) :
    fderiv ℝ φ (t₀, x₀) (1, 0) +
      H₀ ((fderiv ℝ φ (t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀ ≤ 0 := by
  by_cases hlt : t₀ < T
  · have hmem : Set.Ioc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 (t₀, x₀) :=
      Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨ht₀.1, hlt⟩, trivial⟩)
        (Set.prod_mono Set.Ioo_subset_Ioc_self Subset.rfl)
    exact hsub φ hφ t₀ ⟨ht₀.1, hlt⟩ x₀ ((hmax.isLocalMax hmem).isLocalMaxOn _)
  · have ht₀_eq : t₀ = T := le_antisymm ht₀.2 (not_lt.mp hlt)
    subst t₀
    let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (T, x₀)
    let q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => (p.1 - T) ^ 2 + ‖p.2 - x₀‖ ^ 2
    obtain ⟨hq_c1, hq_fd⟩ := hasFDerivAt_quad_penalty z₀
    have hq_zero : q z₀ = 0 := by simp [q, z₀]
    have hq_pos : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p ≠ z₀ → 0 < q p := by
      intro p hp
      dsimp only [q]
      by_cases h1 : p.1 = T
      · have h2 : p.2 ≠ x₀ := fun h2 => hp (Prod.ext h1 h2)
        have hpos : 0 < ‖p.2 - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h2))
        nlinarith
      · have hpos : 0 < (p.1 - T) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        have hnn : 0 ≤ ‖p.2 - x₀‖ ^ 2 := sq_nonneg _
        linarith
    let φ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => φ p + q p
    have hφ₁ : ContDiff ℝ 1 φ₁ := hφ.add hq_c1
    have hφ₁_fd : fderiv ℝ φ₁ z₀ = fderiv ℝ φ z₀ := by
      have hd1 : DifferentiableAt ℝ φ z₀ := hφ.differentiable one_ne_zero z₀
      have hd2 : DifferentiableAt ℝ q z₀ := hq_c1.differentiable one_ne_zero z₀
      have hsum : HasFDerivAt φ₁ (fderiv ℝ φ z₀ + fderiv ℝ q z₀) z₀ :=
        hd1.hasFDerivAt.add hd2.hasFDerivAt
      rw [hsum.fderiv, hq_fd, add_zero]
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
    obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmax
    let R : ℝ := min R₀ (T / 2)
    have hR_pos : 0 < R := lt_min hR₀_pos (half_pos hT)
    have hR_le_R₀ : R ≤ R₀ := min_le_left _ _
    have hR_lt_T : R < T := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hT)
    have hsub_dom : ∀ p ∈ closedBall z₀ R, p.1 ≤ T → p ∈ Set.Ioc 0 T ×ˢ Set.univ := by
      intro p hp hpT
      refine ⟨⟨?_, hpT⟩, trivial⟩
      have hdist : |p.1 - T| ≤ R := by
        have h1 : dist p.1 T ≤ dist p z₀ := by
          rw [Prod.dist_eq]
          exact le_max_left _ _
        rw [Real.dist_eq] at h1
        exact h1.trans (mem_closedBall.mp hp)
      linarith [(abs_le.mp hdist).1]
    have hstrict : ∀ p ∈ closedBall z₀ R, p.1 ≤ T → p ≠ z₀ → u p - φ₁ p < u z₀ - φ₁ z₀ := by
      intro p hp hpT hpne
      have hp_dom := hsub_dom p hp hpT
      have hle : u p - φ p ≤ u z₀ - φ z₀ :=
        hR₀_sub (closedBall_subset_closedBall hR_le_R₀ hp) hp_dom
      have hqp := hq_pos p hpne
      dsimp only [φ₁]
      linarith [hq_zero]
    have hle_R : ∀ p ∈ closedBall z₀ R, p.1 ≤ T → u p - φ₁ p ≤ u z₀ - φ₁ z₀ := by
      intro p hp hpT
      by_cases hpne : p = z₀
      · rw [hpne]
      · exact (hstrict p hp hpT hpne).le
    let rad : ℕ → ℝ := fun m => min R (1 / ((m : ℝ) + 1))
    have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m => lt_min hR_pos (by positivity)
    have hrad_le_R : ∀ m : ℕ, rad m ≤ R := fun m => min_le_left _ _
    have hrad_tendsto : Tendsto rad atTop (𝓝 0) :=
      squeeze_zero (fun m => (hrad_pos m).le) (fun m => min_le_right _ _)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hex_step : ∀ m : ℕ, ∃ zm ∈ ball z₀ (rad m / 2),
        fderiv ℝ φ₁ zm (1, 0) +
          H₀ ((fderiv ℝ φ₁ zm).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) zm.2 ≤ 0 := by
      intro m
      let r : ℝ := rad m
      have hr_pos : 0 < r := hrad_pos m
      have hr_le_R : r ≤ R := hrad_le_R m
      let S_r : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
        closedBall z₀ r ∩ {p | p.1 ≤ T}
      let A_r : Set (ℝ × EuclideanSpace ℝ (Fin d)) := S_r \ ball z₀ (r / 2)
      have hclosed_le : IsClosed {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ≤ T} :=
        isClosed_le continuous_fst continuous_const
      have hSr_comp : IsCompact S_r := (isCompact_closedBall z₀ r).inter_right hclosed_le
      have hAr_comp : IsCompact A_r := hSr_comp.diff isOpen_ball
      have hAr_ne : A_r.Nonempty := by
        refine ⟨(T - r, x₀), ⟨?_, ?_⟩, ?_⟩
        · rw [mem_closedBall, Prod.dist_eq]
          simp [z₀, abs_of_pos hr_pos, hr_pos.le]
        · change T - r ≤ T; linarith
        · rw [mem_ball, Prod.dist_eq, not_lt]
          simp [z₀, abs_of_pos hr_pos, hr_pos.le]
      have hSr_dom : S_r ⊆ Set.Ioc 0 T ×ˢ Set.univ := fun p hp =>
        hsub_dom p (closedBall_subset_closedBall hr_le_R hp.1) hp.2
      have hcont_Ar : ContinuousOn (fun p => u p - φ₁ p) A_r :=
        (hu.mono (sdiff_subset.trans hSr_dom)).sub hφ₁.continuous.continuousOn
      obtain ⟨w, hw_mem, hw_max⟩ := hAr_comp.exists_isMaxOn hAr_ne hcont_Ar
      have hw_ne : w ≠ z₀ := by
        intro heq
        apply hw_mem.2
        rw [heq]
        exact mem_ball_self (half_pos hr_pos)
      have hw_strict : u w - φ₁ w < u z₀ - φ₁ z₀ :=
        hstrict w (closedBall_subset_closedBall hr_le_R hw_mem.1.1) hw_mem.1.2 hw_ne
      let M_r : ℝ := u w - φ₁ w
      let δ : ℝ := (u z₀ - φ₁ z₀ - M_r) / 2
      have hδ_pos : 0 < δ := by dsimp [δ, M_r]; linarith
      have hcont_at : ContinuousWithinAt (fun p => u p - φ₁ p) (Set.Ioc 0 T ×ˢ Set.univ) z₀ :=
        (hu z₀ ⟨⟨hT, le_rfl⟩, trivial⟩).sub hφ₁.continuous.continuousWithinAt
      have hcont_ev := Metric.continuousWithinAt_iff.mp hcont_at (δ / 2) (half_pos hδ_pos)
      obtain ⟨η₀, hη₀_pos, hη₀⟩ := hcont_ev
      let η : ℝ := min (r / 4) (η₀ / 2)
      have hη_pos : 0 < η := lt_min (by positivity) (half_pos hη₀_pos)
      have hη_lt_r2 : η < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hη_lt_η₀ : η < η₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀_pos)
      let p_star : ℝ × EuclideanSpace ℝ (Fin d) := (T - η, x₀)
      have hp_star_dist : dist p_star z₀ = η := by
        simp [p_star, z₀, Prod.dist_eq, abs_of_pos hη_pos, hη_pos.le]
      have hp_star_dom : p_star ∈ Set.Ioc 0 T ×ˢ Set.univ :=
        hsub_dom p_star (mem_closedBall.mpr (by linarith [hp_star_dist, hr_le_R])) (by
          change T - η ≤ T; linarith)
      have hp_star_val : u z₀ - φ₁ z₀ - δ / 2 < u p_star - φ₁ p_star := by
        have h := hη₀ hp_star_dom (by rw [hp_star_dist]; exact hη_lt_η₀)
        rw [Real.dist_eq] at h
        linarith [(abs_lt.mp h).1]
      let ε : ℝ := δ * η / 4
      have hε_pos : 0 < ε := by positivity
      have hε_div_η : ε / η = δ / 4 := by
        dsimp [ε]
        field_simp [hη_pos.ne']
      let θ : ℝ := min (η / 2) (ε / (u z₀ - φ₁ z₀ - M_r + 1))
      have hθ_pos : 0 < θ := lt_min (half_pos hη_pos) (div_pos hε_pos (by dsimp [M_r]; linarith))
      have hθ_le_η2 : θ ≤ η / 2 := min_le_left _ _
      have hθ_le_div : θ ≤ ε / (u z₀ - φ₁ z₀ - M_r + 1) := min_le_right _ _
      let K_r : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
        closedBall z₀ r ∩ {p | p.1 ≤ T - θ}
      have hKr_comp : IsCompact K_r :=
        (isCompact_closedBall z₀ r).inter_right (isClosed_le continuous_fst continuous_const)
      have hp_star_Kr : p_star ∈ K_r := by
        refine ⟨mem_closedBall.mpr (by linarith [hp_star_dist]), ?_⟩
        change T - η ≤ T - θ
        linarith
      have hKr_sub_Sr : K_r ⊆ S_r := fun p hp => by
        have hp2 : p.1 ≤ T - θ := hp.2
        exact ⟨hp.1, by change p.1 ≤ T; linarith⟩
      let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => u p - φ₁ p - ε / (T - p.1)
      have hg_cont : ContinuousOn g K_r := by
        refine ((hu.mono (hKr_sub_Sr.trans hSr_dom)).sub hφ₁.continuous.continuousOn).sub ?_
        refine continuousOn_const.div (continuousOn_const.sub continuous_fst.continuousOn) ?_
        intro p hp
        have : p.1 ≤ T - θ := hp.2
        linarith
      obtain ⟨zm, hzm_Kr, hzm_max⟩ := hKr_comp.exists_isMaxOn ⟨p_star, hp_star_Kr⟩ hg_cont
      have hgp_star : M_r + δ / 2 < g p_star := by
        have hTsub : T - p_star.1 = η := by simp [p_star]
        dsimp only [g]
        rw [hTsub, hε_div_η]
        dsimp only [δ] at hp_star_val ⊢
        linarith
      have hgzm_gt : M_r + δ / 2 < g zm := lt_of_lt_of_le hgp_star (hzm_max hp_star_Kr)
      have hzm_ball : zm ∈ ball z₀ (r / 2) := by
        by_contra hnot
        have hzm_Ar : zm ∈ A_r := ⟨hKr_sub_Sr hzm_Kr, hnot⟩
        have hle_Mr : u zm - φ₁ zm ≤ M_r := hw_max hzm_Ar
        have hzm_le : zm.1 ≤ T - θ := hzm_Kr.2
        have hpos_bar : 0 < ε / (T - zm.1) := div_pos hε_pos (by linarith)
        dsimp only [g] at hgzm_gt
        linarith
      have hzm_lt_Tθ : zm.1 < T - θ := by
        by_contra hnot
        have hzm_le : zm.1 ≤ T - θ := hzm_Kr.2
        have hzm_eq : zm.1 = T - θ := le_antisymm hzm_le (not_lt.mp hnot)
        have hTsub : T - zm.1 = θ := by linarith
        have hbar_ge : u z₀ - φ₁ z₀ - M_r + 1 ≤ ε / (T - zm.1) := by
          rw [hTsub, le_div_iff₀ hθ_pos]
          have h1 := (le_div_iff₀ (by dsimp [M_r]; linarith : 0 < u z₀ - φ₁ z₀ - M_r + 1)).mp
            hθ_le_div
          linarith
        have hle_z₀ : u zm - φ₁ zm ≤ u z₀ - φ₁ z₀ :=
          hle_R zm (closedBall_subset_closedBall hr_le_R hzm_Kr.1) (by linarith)
        dsimp only [g] at hgzm_gt
        linarith
      have hzm_lt_T : zm.1 < T := by linarith
      have hzm_pos : 0 < zm.1 := (hSr_dom (hKr_sub_Sr hzm_Kr)).1.1
      have hzm_loc : IsLocalMax g zm := by
        have hopen : IsOpen (ball z₀ (r / 2) ∩ {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 < T - θ}) :=
          isOpen_ball.inter (isOpen_lt continuous_fst continuous_const)
        have hnhds : K_r ∈ 𝓝 zm :=
          Filter.mem_of_superset (hopen.mem_nhds ⟨hzm_ball, hzm_lt_Tθ⟩) fun p hp => by
            have hp2 : p.1 < T - θ := hp.2
            exact ⟨closedBall_subset_closedBall (half_le_self hr_pos.le)
              (ball_subset_closedBall hp.1), hp2.le⟩
        filter_upwards [hnhds] with p hp
        exact hzm_max hp
      obtain ⟨hcut_c1, hcut_ev⟩ := contDiff_barrier_cutoff (T := T) (a := zm.1) (ε := ε) hzm_lt_T
      let χ : ContDiffBump zm.1 :=
        ⟨(T - zm.1) / 4, (T - zm.1) / 2, by linarith, by linarith⟩
      let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
        fun p => φ₁ p + (χ p.1 : ℝ) * (ε / (T - p.1))
      have hψ_c1 : ContDiff ℝ 1 ψ := hφ₁.add (hcut_c1.comp contDiff_fst)
      have hψ_ev : ψ =ᶠ[𝓝 zm] (fun p => φ₁ p + ε / (T - p.1)) := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hcut_ev] with p hp
        simp only [ψ]
        rw [hp]
      have hψ_max : IsLocalMax (fun p => u p - ψ p) zm := by
        have hψ_at : ψ zm = φ₁ zm + ε / (T - zm.1) := hψ_ev.self_of_nhds
        filter_upwards [hzm_loc, hψ_ev] with p hp hp_eq
        dsimp only [g] at hp
        rw [hp_eq, hψ_at]
        linarith
      have hineq := hsub ψ hψ_c1 zm.1 ⟨hzm_pos, hzm_lt_T⟩ zm.2 (hψ_max.isLocalMaxOn _)
      have hfd_eq : fderiv ℝ ψ zm =
          fderiv ℝ φ₁ zm +
            (ε / (T - zm.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) := by
        have hhd := (hφ₁.differentiable one_ne_zero zm).hasFDerivAt.add
          (hasFDerivAt_barrier_snd (ε := ε) hzm_lt_T)
        exact hψ_ev.fderiv_eq.trans hhd.fderiv
      have hfd_time : fderiv ℝ ψ zm (1, 0) = fderiv ℝ φ₁ zm (1, 0) + ε / (T - zm.1) ^ 2 := by
        rw [hfd_eq]
        simp
      have hfd_space : (fderiv ℝ ψ zm).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
          (fderiv ℝ φ₁ zm).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
        rw [hfd_eq]
        ext v
        simp
      rw [hfd_time, hfd_space] at hineq
      have hbar_pos : 0 < ε / (T - zm.1) ^ 2 :=
        div_pos hε_pos (sq_pos_of_pos (sub_pos.mpr hzm_lt_T))
      exact ⟨zm, hzm_ball, by linarith⟩
    choose zm hzm_ball hzm_ineq using hex_step
    have hzm_tendsto : Tendsto zm atTop (𝓝 z₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => (mem_ball.mp (hzm_ball m)).le) ?_
      simpa using hrad_tendsto.div_const 2
    have hfd_cont : Continuous (fderiv ℝ φ₁) := (contDiff_one_iff_fderiv.mp hφ₁).2
    have hfd_tendsto : Tendsto (fun m => fderiv ℝ φ₁ (zm m)) atTop (𝓝 (fderiv ℝ φ₁ z₀)) :=
      (hfd_cont.tendsto z₀).comp hzm_tendsto
    have h_time : Tendsto (fun m => fderiv ℝ φ₁ (zm m) (1, 0)) atTop
        (𝓝 (fderiv ℝ φ₁ z₀ (1, 0))) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.tendsto _
        |>.comp hfd_tendsto
    let compInr : ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    have h_space : Tendsto (fun m => (fderiv ℝ φ₁ (zm m)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 ((fderiv ℝ φ₁ z₀).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) :=
      (compInr.continuous.tendsto _).comp hfd_tendsto
    have h_x : Tendsto (fun m => (zm m).2) atTop (𝓝 x₀) :=
      (continuous_snd.tendsto z₀).comp hzm_tendsto
    have h_H : Tendsto (fun m => H₀ ((fderiv ℝ φ₁ (zm m)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (zm m).2) atTop
        (𝓝 (H₀ ((fderiv ℝ φ₁ z₀).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀)) :=
      (hH₀.tendsto _).comp (h_space.prodMk_nhds h_x)
    have hlim := le_of_tendsto (h_time.add h_H) (Eventually.of_forall hzm_ineq)
    rwa [hφ₁_fd] at hlim

/-- **Extrema at a terminal time: supersolution case** (Evans, *Partial Differential Equations*,
2nd ed., §10.2, Lemma, printed pp. 586–587).

If `u` is continuous on `(0, T] × ℝ^d` and is a viscosity supersolution of
`∂_t u + H₀(D_x u, x) = 0` on `(0, T) × ℝ^d` with `H₀` continuous, then the supersolution
inequality holds at every point `(t₀, x₀) ∈ (0, T] × ℝ^d` (including `t₀ = T`) where `u - φ`
attains a local minimum relative to `(0, T] × ℝ^d` for `φ ∈ C^1(ℝ × ℝ^d)`. -/
theorem viscositySupersolution_terminal_min
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : Continuous (Function.uncurry H₀))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))
    (hsup : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) (x₀ : EuclideanSpace ℝ (Fin d))
    (hmin : IsLocalMinOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀)) :
    0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
      H₀ ((fderiv ℝ φ (t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀ := by
  let H₀_neg : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p x => -H₀ (-p) x
  have hH₀_neg : Continuous (Function.uncurry H₀_neg) :=
    (hH₀.comp (continuous_fst.neg.prodMk continuous_snd)).neg
  have hsub : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀_neg p x) (-u) := by
    intro ψ hψ t ht x hmax
    have hmin_ψ : IsLocalMinOn (fun p => u p - (-ψ) p) (Set.Ioo 0 T ×ˢ Set.univ) (t, x) := by
      filter_upwards [hmax] with p hp
      simp only [Pi.neg_apply, sub_neg_eq_add] at hp ⊢
      linarith
    have hineq := hsup (-ψ) hψ.neg t ht x hmin_ψ
    have hfd : fderiv ℝ (-ψ) (t, x) = -fderiv ℝ ψ (t, x) := fderiv_neg
    have hcomp :
        -(fderiv ℝ ψ (t, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
          (fderiv ℝ (-ψ) (t, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [hfd]
      rfl
    dsimp only [H₀_neg]
    rw [hcomp]
    have h1 : fderiv ℝ (-ψ) (t, x) (1, 0) = -fderiv ℝ ψ (t, x) (1, 0) := by
      rw [hfd, neg_apply]
    linarith
  have hmax_neg : IsLocalMaxOn (fun p => (-u) p - (-φ) p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀) := by
    filter_upwards [hmin] with p hp
    simp only [Pi.neg_apply] at hp ⊢
    linarith
  have hineq := viscositySubsolution_terminal_max hT hH₀_neg hu.neg hsub hφ.neg ht₀ x₀ hmax_neg
  have hfd : fderiv ℝ (fun x => -φ x) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) := fderiv_neg
  have hcomp :
      -(fderiv ℝ (fun x => -φ x) (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        (fderiv ℝ φ (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [hfd]
    ext v
    simp
  dsimp only [H₀_neg] at hineq
  rw [hcomp] at hineq
  have h1 : fderiv ℝ (fun x => -φ x) (t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
    rw [hfd, neg_apply]
  linarith

/-- **Extrema at a terminal time** (Evans, *Partial Differential Equations*, 2nd ed., §10.2, Lemma,
printed pp. 586–587).

If `u` is continuous on `(0, T] × ℝ^d` and is a viscosity solution of `∂_t u + H₀(D_x u, x) = 0`
on `(0, T) × ℝ^d` with `H₀` continuous, then both the viscosity subsolution inequality (at local
maxima relative to `(0, T] × ℝ^d`) and the viscosity supersolution inequality (at local minima
relative to `(0, T] × ℝ^d`) hold up to and including the terminal time `t₀ = T`. -/
theorem viscositySolution_terminal_extrema
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : Continuous (Function.uncurry H₀))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))
    (hsol : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u) :
    (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
      ∀ t₀ ∈ Set.Ioc 0 T, ∀ x₀ : EuclideanSpace ℝ (Fin d),
        IsLocalMaxOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀) →
          fderiv ℝ φ (t₀, x₀) (1, 0) +
            H₀ ((fderiv ℝ φ (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀ ≤ 0) ∧
    (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
      ∀ t₀ ∈ Set.Ioc 0 T, ∀ x₀ : EuclideanSpace ℝ (Fin d),
        IsLocalMinOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀) →
          0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
            H₀ ((fderiv ℝ φ (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀) :=
  ⟨fun _ hφ _ ht₀ x₀ hmax =>
      viscositySubsolution_terminal_max hT hH₀ hu hsol.1 hφ ht₀ x₀ hmax,
    fun _ hφ _ ht₀ x₀ hmin =>
      viscositySupersolution_terminal_min hT hH₀ hu hsol.2 hφ ht₀ x₀ hmin⟩

end PDEBase.HamiltonJacobi
