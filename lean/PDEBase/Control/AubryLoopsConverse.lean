/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLoopsLocal

/-!
# The projected Aubry set is contained in the set defined by loops

Helper file for `PDEBase.Control.AubryLagrangian`, for the second half of the proof of
Theorem 7.42 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`, lines 1855–1921).

If the loops at `y` of duration `> δ` have action at least `a > 0`, then `q = D_vL(y, 0)` satisfies
`H(y, q) < c` and `⟪q, x - y⟫ ≤ S(x, y)` for `x` near `y`: every action of a curve from `y + ℤⁿ`
to `x` is at least `⟪q, x - y⟫`, by a case analysis on its action and its duration.
Then `q` is in the Fréchet subdifferential of `S(·, y)` at `y`, and the supersolution test fails.

## Main declarations

* `PDEBase.Control.exists_subdiff_of_loops_lower_bound`
* `PDEBase.Control.projectedAubrySet_subset_projectedAubrySetByLoops` -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

lemma latticeVec_zero' : latticeVec (0 : Fin n → ℤ) = 0 := by
  ext i
  simp [latticeVec]

/-- `S(·, y)` is a periodic Lipschitz subsolution. -/
lemma metric_mem_periodicLipschitzSubsolutions (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) (y : Euc n) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => periodicMetricSubsolution (hamOfTonelli L) c x y) ∧
      (fun x => periodicMetricSubsolution (hamOfTonelli L) c x y) ∈
        periodicLipschitzSubsolutions (hamOfTonelli L) c := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨K, hK⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  have hlip := periodicMetricSubsolution_lipschitzWith hH hne hK y
  exact ⟨K, hlip, ⟨K, hlip⟩, periodicMetricSubsolution_isPeriodic c y,
    periodicMetricSubsolution_isStaticViscositySubsolution hH hne hK y⟩

/-- A strict inequality for the Hamiltonian at one point holds nearby. -/
lemma exists_ball_hamOfTonelli_lt (hL : IsPeriodicTonelli L θ) {y q : Euc n} {c : ℝ}
    (h : hamOfTonelli L y q < c) : ∃ δ1 > 0, ∀ z : Euc n, dist z y < δ1 → hamOfTonelli L z q <
        c := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hcont : Continuous fun z : Euc n => hamOfTonelli L z q :=
    Continuous.uncurry_right q hH.continuous
  have h2 : ∀ᶠ z in 𝓝 y, hamOfTonelli L z q < c :=
    hcont.continuousAt.eventually (Iio_mem_nhds h)
  obtain ⟨δ1, hδ1, h3⟩ := Metric.eventually_nhds_iff.1 h2
  exact ⟨δ1, hδ1, fun z hz => h3 hz⟩

/-- **The subgradient from the constant loop** (Tran, `chapter-weakkam.tex`, lines 1855–1921). -/
theorem exists_subdiff_of_loops_lower_bound (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) {y : Euc n}
    (hlow : ∀ r ∈ loopActionValues L c δ y, a ≤ r) :
    ∃ q : Euc n, hamOfTonelli L y q < c ∧
      ∀ᶠ x in 𝓝 y, inner ℝ q (x - y) ≤ periodicMetricSubsolution (hamOfTonelli L) c x y := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨K, hKlip, hu⟩ := metric_mem_periodicLipschitzSubsolutions hL hc y
  obtain ⟨u, hudef⟩ : ∃ u : Euc n → ℝ,
      u = fun x => periodicMetricSubsolution (hamOfTonelli L) c x y := ⟨_, rfl⟩
  rw [← hudef] at hKlip hu
  have hu0 : u y = 0 := by rw [hudef]; exact periodicMetricSubsolution_self hne y
  have hlt : hamOfTonelli L y (DvL L y 0) < c := by
    have := pos_of_loops_lower_bound hδ ha hlow
    rw [hamOfTonelli_DvL_zero hL]
    linarith
  obtain ⟨q, hqdef⟩ : ∃ q : Euc n, q = DvL L y 0 := ⟨_, rfl⟩
  rw [← hqdef] at hlt
  obtain ⟨δ1, hδ1, hδ1H⟩ := exists_ball_hamOfTonelli_lt hL hlt
  refine ⟨q, hlt, ?_⟩
  set ρ0 : ℝ := min (δ1 / 2) (1 / 4) with hρ0
  have hρ0pos : 0 < ρ0 := lt_min (by linarith) (by norm_num)
  have hρ0δ : ρ0 ≤ δ1 / 2 := min_le_left _ _
  have hρ04 : ρ0 ≤ 1 / 4 := min_le_right _ _
  obtain ⟨M, hM⟩ := exists_bound_L_ball hL 1
  obtain ⟨C, hC0, hC⟩ := exists_dist_le hL c hu hKlip
  set ε₀ : ℝ := ρ0 / 8 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hC1 : 0 < C + 1 := by linarith
  set σ : ℝ := ρ0 / (4 * (C + 1)) with hσ
  have hσpos : 0 < σ := by positivity
  have hCσ : C * σ ≤ ρ0 / 4 := by
    have hCC : C / (C + 1) ≤ 1 := by rw [div_le_one hC1]; linarith
    have hC1' : C + 1 ≠ 0 := hC1.ne'
    calc C * σ = ρ0 / 4 * (C / (C + 1)) := by rw [hσ]; field_simp
      _ ≤ ρ0 / 4 * 1 := mul_le_mul_of_nonneg_left hCC (by linarith)
      _ = ρ0 / 4 := mul_one _
  obtain ⟨a', ha', hlow'⟩ := exists_lower_bound_loops hL hδ ha hlow hσpos
  set τ0 : ℝ := min (min (ρ0 / 2) (ε₀ / (K + ‖q‖ + 1))) (a' / (|M + c| + ‖q‖ + 1)) with hτ0
  have hKq : 0 < (K : ℝ) + ‖q‖ + 1 := by positivity
  have hMq : 0 < |M + c| + ‖q‖ + 1 := by positivity
  have hτ0pos : 0 < τ0 :=
    lt_min (lt_min (by linarith) (div_pos hε₀pos hKq)) (div_pos ha' hMq)
  have hτ1 : τ0 ≤ ρ0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : (K + ‖q‖) * τ0 ≤ ε₀ := by
    have h1 : τ0 ≤ ε₀ / (K + ‖q‖ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hKq] at h1
    nlinarith [norm_nonneg q, NNReal.coe_nonneg K]
  have hτ3 : (|M + c| + ‖q‖) * τ0 ≤ a' := by
    have h1 : τ0 ≤ a' / (|M + c| + ‖q‖ + 1) := min_le_right _ _
    rw [le_div_iff₀ hMq] at h1
    nlinarith [norm_nonneg q, abs_nonneg (M + c)]
  have hlatsmall : ∀ {k : Fin n → ℤ}, ‖y + latticeVec k - y‖ < 1 → k = 0 := fun h => by
    refine eq_zero_of_norm_latticeVec_lt_one ?_
    simpa using h
  set ρ0 : ℝ := min (δ1 / 2) (1 / 4) with hρ0
  have hρ0pos : 0 < ρ0 := lt_min (by linarith) (by norm_num)
  have hρ0δ : ρ0 ≤ δ1 / 2 := min_le_left _ _
  have hρ04 : ρ0 ≤ 1 / 4 := min_le_right _ _
  obtain ⟨M, hM⟩ := exists_bound_L_ball hL 1
  obtain ⟨C, hC0, hC⟩ := exists_dist_le hL c hu hKlip
  set ε₀ : ℝ := ρ0 / 8 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hC1 : 0 < C + 1 := by linarith
  set σ : ℝ := ρ0 / (4 * (C + 1)) with hσ
  have hσpos : 0 < σ := by positivity
  have hCσ : C * σ ≤ ρ0 / 4 := by
    have hCC : C / (C + 1) ≤ 1 := by rw [div_le_one hC1]; linarith
    have hC1' : C + 1 ≠ 0 := hC1.ne'
    calc C * σ = ρ0 / 4 * (C / (C + 1)) := by rw [hσ]; field_simp
      _ ≤ ρ0 / 4 * 1 := mul_le_mul_of_nonneg_left hCC (by linarith)
      _ = ρ0 / 4 := mul_one _
  obtain ⟨a', ha', hlow'⟩ := exists_lower_bound_loops hL hδ ha hlow hσpos
  set τ0 : ℝ := min (min (ρ0 / 2) (ε₀ / (K + ‖q‖ + 1))) (a' / (|M + c| + ‖q‖ + 1)) with hτ0
  have hKq : 0 < (K : ℝ) + ‖q‖ + 1 := by positivity
  have hMq : 0 < |M + c| + ‖q‖ + 1 := by positivity
  have hτ0pos : 0 < τ0 :=
    lt_min (lt_min (by linarith) (div_pos hε₀pos hKq)) (div_pos ha' hMq)
  have hτ1 : τ0 ≤ ρ0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : (K + ‖q‖) * τ0 ≤ ε₀ := by
    have h1 : τ0 ≤ ε₀ / (K + ‖q‖ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hKq] at h1
    nlinarith [norm_nonneg q, NNReal.coe_nonneg K]
  have hτ3 : (|M + c| + ‖q‖) * τ0 ≤ a' := by
    have h1 : τ0 ≤ a' / (|M + c| + ‖q‖ + 1) := min_le_right _ _
    rw [le_div_iff₀ hMq] at h1
    nlinarith [norm_nonneg q, abs_nonneg (M + c)]
  have hlatsmall : ∀ {k : Fin n → ℤ}, ‖y + latticeVec k - y‖ < 1 → k = 0 := fun h => by
    refine eq_zero_of_norm_latticeVec_lt_one ?_
    simpa using h
  rw [Metric.eventually_nhds_iff]
  refine ⟨τ0, hτ0pos, fun x hx => ?_⟩
  have hxy : ‖x - y‖ < τ0 := by rwa [dist_eq_norm] at hx
  refine (isGLB_freeTimeAction_aux hL hc x y).2 (fun r hr => ?_)
  have hq1 : inner ℝ q (x - y) ≤ ‖q‖ * τ0 :=
    (real_inner_le_norm q (x - y)).trans (mul_le_mul_of_nonneg_left hxy.le (norm_nonneg q))
  obtain ⟨t, ω, k, hcur, hs, he, hact⟩ := exists_isActionCurve_of_mem hr
  have ht0 : 0 < t := hcur.lt
  by_cases hr1 : ε₀ ≤ r
  · have := mul_nonneg (NNReal.coe_nonneg K) hτ0pos.le
    linarith [hτ2]
  push_neg at hr1
  -- the excess of the curve
  have huk : u (y + latticeVec k) = 0 := by rw [hu.2.1 k y, hu0]
  have hux : -(K * τ0) ≤ u x := by
    have h1 := hKlip.dist_le_mul x y
    rw [Real.dist_eq, hu0, sub_zero] at h1
    have h2 := neg_abs_le (u x)
    have h3 : (K : ℝ) * dist x y ≤ K * τ0 :=
      mul_le_mul_of_nonneg_left (by rw [dist_eq_norm]; exact hxy.le) (NNReal.coe_nonneg K)
    linarith
  have hex : actionOf L c (path x t ω) ω 0 t - (u (path x t ω t) - u (path x t ω 0)) < 2 * ε₀ := by
    rw [hact, he, hs, huk]
    have : (K : ℝ) * τ0 ≤ ε₀ := by
      have := mul_nonneg (norm_nonneg q) hτ0pos.le
      linarith [hτ2]
    linarith
  by_cases htσ : t ≤ σ
  · -- the curve stays near its starting point
    have hnear : ∀ s ∈ Icc (0 : ℝ) t, ‖path x t ω s - path x t ω 0‖ ≤ ρ0 / 2 := by
      intro s hs'
      have h1 := hC hcur (le_refl 0) hs'.1 hs'.2
      have h2 : C * (s - 0) ≤ ρ0 / 4 :=
        (mul_le_mul_of_nonneg_left (by linarith [hs'.2]) hC0).trans hCσ
      have : 2 * ε₀ = ρ0 / 4 := by rw [hε₀]; ring
      linarith
    have hk0 : k = 0 := by
      apply hlatsmall
      have h1 := hnear t ⟨ht0.le, le_rfl⟩
      rw [he, hs] at h1
      have h2 : y + latticeVec k - y = (y + latticeVec k - x) + (x - y) := by abel
      rw [h2]
      have h3 : ‖y + latticeVec k - x‖ ≤ ρ0 / 2 := by rwa [norm_sub_rev] at h1
      calc ‖(y + latticeVec k - x) + (x - y)‖ ≤ ‖y + latticeVec k - x‖ + ‖x - y‖ :=
            norm_add_le _ _
        _ < 1 := by linarith
    subst hk0
    rw [latticeVec_zero', add_zero] at hs
    have hH' : ∀ s ∈ Icc (0 : ℝ) t, hamOfTonelli L (path x t ω s) q ≤ c := by
      intro s hs'
      refine (hδ1H (z := path x t ω s) ?_).le
      have h1 := hnear s hs'
      rw [hs] at h1
      rw [dist_eq_norm]
      linarith
    have := inner_le_actionOf hL q hcur hH'
    rw [he, hs, hact] at this
    exact this
  · push_neg at htσ
    obtain ⟨γ', ω', hcur', hs', he', hact'⟩ :=
      exists_loop_of_curve_add_segment (y := y) hL hcur hs he hτ0pos c
    have hmem := mem_loop_of_curve (c := c) (δ := σ) hcur' (by linarith) hs' he'
    have h1 := hlow' _ hmem
    have hsegle := actionOf_segment_le (c := c) hL hM x y hτ0pos
      (by rw [norm_sub_rev]; exact hxy.le) t
    rw [hact', hact] at h1
    have h2 : τ0 * (M + c) ≤ |M + c| * τ0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hτ0pos.le
    linarith [hτ3]

/-- **Theorem 7.42, the inclusion of the projected Aubry set** (Tran, `chapter-weakkam.tex`,
lines 1855–1921): a point of the projected Aubry set is a point at which the loops of duration
`> δ` have action with infimum `0`. -/
theorem projectedAubrySet_subset_projectedAubrySetByLoops (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {δ : ℝ} (hδ : 0 < δ) :
    projectedAubrySet (hamOfTonelli L) c ⊆ projectedAubrySetByLoops L c δ := by
  intro y hy
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  have hy' : IsCellSolution (hamOfTonelli L) 0 c
      (fun x => periodicMetricSubsolution (hamOfTonelli L) c x y) := hy
  have hyy : periodicMetricSubsolution (hamOfTonelli L) c y y = 0 :=
    periodicMetricSubsolution_self hne y
  show IsGLB (loopActionValues L c δ y) 0
  refine ⟨fun r hr => ?_, fun b hb => ?_⟩
  · obtain ⟨t, ht, ω, hadm, ⟨k, hk⟩, hrr⟩ := hr
    have hmem : r ∈ freeTimeActionValues L c y y :=
      ⟨t, hδ.trans ht, ω, hadm, ⟨k, hk⟩, hrr⟩
    have := (isGLB_freeTimeAction_aux hL hc y y).1 hmem
    rwa [hyy] at this
  · by_contra hb0
    push_neg at hb0
    obtain ⟨q, hq, hev⟩ := exists_subdiff_of_loops_lower_bound hL hc hδ hb0 (fun r hr => hb hr)
    have hsub : q ∈ frechetSubdiffWithin Set.univ
        (fun x => periodicMetricSubsolution (hamOfTonelli L) c x y) y := by
      intro ε hε
      rw [nhdsWithin_univ]
      filter_upwards [hev] with x hx
      have : 0 ≤ ε * ‖x - y‖ := mul_nonneg hε.le (norm_nonneg _)
      show periodicMetricSubsolution (hamOfTonelli L) c y y + inner ℝ q (x - y) - ε * ‖x - y‖ ≤ _
      rw [hyy]
      linarith
    have := hy'.2 y (mem_univ y) q hsub
    simp only [zero_add] at this
    linarith

end PDEBase.Control

end
