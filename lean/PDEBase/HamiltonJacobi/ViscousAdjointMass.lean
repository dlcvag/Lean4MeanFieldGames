/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusCellCalculus
import AnalysisBase.Domains.TorusModel
import PDEBase.Spec.HamiltonJacobi.ViscousAdjoint

/-!
# The mass of the backward adjoint kernel

Tran's Lemma 7.28 (`chapter-weakkam.tex`, lines 1350–1367): a backward adjoint kernel `σ` of
`eq:sig` has `∫ σ(x, t) dx = 1` for every `t ∈ (0, 1)`.

The proof tests the weak form with functions `φ(x, t) = χ(t)` of time alone, which turns it into
`ε ∫₀¹ χ' m dt = ε χ(1) - ε χ(0) m(0)` for the mass `m(t) = ∫ σ(x, t) dx`. The test `χ = 1` gives
`m(0) = 1`, and a cutoff `χ` that drops from `1` to `0` on a short interval `[t, t + δ]` gives
`m(t) = 1`, since `m` is continuous on `[0, 1)`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

/-- A smooth nonincreasing cutoff, equal to `1` up to `t` and to `0` from `t + δ` on. -/
theorem exists_cutoff {t δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧ (∀ s, s ≤ t → χ s = 1) ∧ (∀ s, t + δ ≤ s → χ s = 0) ∧
      (∀ s, deriv χ s ≤ 0) ∧ (∀ s, s < t ∨ t + δ < s → deriv χ s = 0) := by
  refine ⟨fun s => 1 - Real.smoothTransition ((s - t) / δ), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ))
  · intro s hs
    have : (s - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [Real.smoothTransition.zero_of_nonpos this]
  · intro s hs
    have : 1 ≤ (s - t) / δ := by rw [le_div_iff₀ hδ]; linarith
    simp [Real.smoothTransition.one_of_one_le this]
  · intro s
    have hd : HasDerivAt (fun s => 1 - Real.smoothTransition ((s - t) / δ))
        (-(deriv Real.smoothTransition ((s - t) / δ) * (1 / δ))) s := by
      have h1 : HasDerivAt (fun s : ℝ => (s - t) / δ) (1 / δ) s :=
        ((hasDerivAt_id s).sub_const t).div_const δ
      exact (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        _).hasDerivAt.comp s h1).const_sub 1
    rw [hd.deriv]
    have h2 : 0 ≤ deriv Real.smoothTransition ((s - t) / δ) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h3 : 0 ≤ 1 / δ := by positivity
    nlinarith [mul_nonneg h2 h3]
  · intro s hs
    have hd : HasDerivAt (fun s => 1 - Real.smoothTransition ((s - t) / δ))
        (-(deriv Real.smoothTransition ((s - t) / δ) * (1 / δ))) s := by
      have h1 : HasDerivAt (fun s : ℝ => (s - t) / δ) (1 / δ) s :=
        ((hasDerivAt_id s).sub_const t).div_const δ
      exact (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        _).hasDerivAt.comp s h1).const_sub 1
    rw [hd.deriv]
    have : deriv Real.smoothTransition ((s - t) / δ) = 0 := by
      rcases hs with hs | hs
      · have hlt : (s - t) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
        have : Real.smoothTransition =ᶠ[𝓝 ((s - t) / δ)] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hlt] with x hx
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
        rw [this.deriv_eq]; simp
      · have hgt : 1 < (s - t) / δ := by rw [lt_div_iff₀ hδ]; linarith
        have : Real.smoothTransition =ᶠ[𝓝 ((s - t) / δ)] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hgt] with x hx
          exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
        rw [this.deriv_eq]; simp
    simp [this]

/-- A function `m`, continuous on `[0, 1)`, with `m 0 = 1` and
`∫₀¹ χ' m = χ(1) - χ(0) m(0)` for every `C²` function `χ`, is `1` on `(0, 1)`. -/
theorem eq_one_of_weak_time_identity {m : ℝ → ℝ} (hm : ContinuousOn m (Ico 0 1))
    (h0 : m 0 = 1)
    (hK : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ →
      ∫ s in (0 : ℝ)..1, deriv χ s * m s = χ 1 - χ 0 * m 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : m t = 1 := by
  by_contra hne
  have ha : m t - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hcont : ContinuousAt m t := hm.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hpos : 0 < |m t - 1| / 2 := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.mp hcont _ hpos
  set δ := min (δ₁ / 2) ((1 - t) / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [ht.2])
  have hδ1 : δ < δ₁ := by have := min_le_left (δ₁ / 2) ((1 - t) / 2); linarith
  have hδ2 : t + δ < 1 := by
    have := min_le_right (δ₁ / 2) ((1 - t) / 2); linarith [ht.2]
  obtain ⟨χ, hχ, hχ1, hχ0, hχd, hχs⟩ := exists_cutoff (t := t) hδ
  -- the clamped mass is continuous on `ℝ`
  set mc : ℝ → ℝ := fun s => m (max 0 (min s (t + δ))) with hmc
  have hmc_cont : Continuous mc := by
    refine hm.comp_continuous (by fun_prop) fun s => ?_
    exact ⟨le_max_left _ _, max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) hδ2)⟩
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
  have hmc_eq : ∀ s ∈ uIcc (0 : ℝ) 1, deriv χ s * m s = deriv χ s * mc s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    by_cases h : t + δ < s
    · simp [hχs s (Or.inr h)]
    · push Not at h
      have : max 0 (min s (t + δ)) = s := by
        rw [min_eq_left h, max_eq_right hs.1]
      simp only [hmc, this]
  have hK' := hK χ hχ
  rw [intervalIntegral.integral_congr hmc_eq] at hK'
  have h1 : χ 1 = 0 := hχ0 1 (by linarith)
  have h0' : χ 0 = 1 := hχ1 0 ht.1.le
  rw [h1, h0', h0] at hK'
  have hint1 : ∫ s in (0 : ℝ)..1, deriv χ s = -1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun s _ => (hχ.differentiable (by norm_num) s))
      (hdχ.intervalIntegrable _ _), h1, h0']; norm_num
  have hI1 : IntervalIntegrable (deriv χ) volume 0 1 := hdχ.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun s => deriv χ s * mc s) volume 0 1 :=
    (hdχ.mul hmc_cont).intervalIntegrable _ _
  have hzero : ∫ s in (0 : ℝ)..1, deriv χ s * (mc s - 1) = 0 := by
    have : (fun s => deriv χ s * (mc s - 1)) = fun s => deriv χ s * mc s - deriv χ s := by
      funext s; ring
    rw [this, intervalIntegral.integral_sub hI2 hI1, hK', hint1]; norm_num
  -- the pointwise comparison
  have hmc_near : ∀ s ∈ Icc t (t + δ), |m s - m t| < |m t - 1| / 2 := by
    intro s hs
    have := hδ₁' (x := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    simpa [Real.dist_eq] using this
  rcases lt_or_gt_of_ne ha with hneg | hposa
  · -- `m t < 1`
    have habs : |m t - 1| = 1 - m t := by rw [abs_of_neg hneg]; ring
    have hle : ∀ s ∈ uIcc (0 : ℝ) 1, deriv χ s * (mc s - 1) ≥ deriv χ s * ((m t - 1) / 2) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      by_cases h : s ∈ Icc t (t + δ)
      · have hmcs : mc s = m s := by
          have : max 0 (min s (t + δ)) = s := by
            rw [min_eq_left h.2, max_eq_right (by linarith [ht.1, h.1])]
          simp only [hmc, this]
        have := hmc_near s h
        rw [habs, abs_lt] at this
        rw [hmcs]
        nlinarith [hχd s, this.2]
      · have : deriv χ s = 0 := by
          apply hχs
          by_contra hh
          push Not at hh
          exact h ⟨by linarith [hh.1], by linarith [hh.2]⟩
        simp [this]
    have hmono : ∫ s in (0 : ℝ)..1, deriv χ s * ((m t - 1) / 2) ≤
        ∫ s in (0 : ℝ)..1, deriv χ s * (mc s - 1) :=
      intervalIntegral.integral_mono_on zero_le_one
        (hI1.mul_const ((m t - 1) / 2))
        ((hdχ.mul (hmc_cont.sub continuous_const)).intervalIntegrable _ _)
        (fun s hs => hle s (by rwa [uIcc_of_le zero_le_one]))
    rw [intervalIntegral.integral_mul_const, hint1, hzero] at hmono
    linarith [habs, hneg]
  · have habs : |m t - 1| = m t - 1 := abs_of_pos hposa
    have hle : ∀ s ∈ uIcc (0 : ℝ) 1, deriv χ s * (mc s - 1) ≤ deriv χ s * ((m t - 1) / 2) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      by_cases h : s ∈ Icc t (t + δ)
      · have hmcs : mc s = m s := by
          have : max 0 (min s (t + δ)) = s := by
            rw [min_eq_left h.2, max_eq_right (by linarith [ht.1, h.1])]
          simp only [hmc, this]
        have := hmc_near s h
        rw [habs, abs_lt] at this
        rw [hmcs]
        nlinarith [hχd s, this.1]
      · have : deriv χ s = 0 := by
          apply hχs
          by_contra hh
          push Not at hh
          exact h ⟨by linarith [hh.1], by linarith [hh.2]⟩
        simp [this]
    have hmono : ∫ s in (0 : ℝ)..1, deriv χ s * (mc s - 1) ≤
        ∫ s in (0 : ℝ)..1, deriv χ s * ((m t - 1) / 2) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hdχ.mul (hmc_cont.sub continuous_const)).intervalIntegrable _ _)
        (hI1.mul_const ((m t - 1) / 2))
        (fun s hs => hle s (by rwa [uIcc_of_le zero_le_one]))
    rw [intervalIntegral.integral_mul_const, hint1, hzero] at hmono
    linarith [habs, hposa]

/-- The mass `t ↦ ∫ σ(x, t) dx` of a function continuous on `ℝⁿ × [0, T]` is continuous on
`[0, T]`. -/
theorem continuousOn_cell_integral_time {d : ℕ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (Set.univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun s => ∫ x in euclideanCell d, g (x, s)) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := ((AnalysisBase.Domains.CellCalculus.isCompact_closedCell d).prod
    isCompact_Icc).bddAbove_image (hg.norm.mono fun p hp => ⟨trivial, hp.2⟩)
  intro s₀ hs₀
  refine continuousWithinAt_of_dominated (bound := fun _ : EuclideanSpace ℝ (Fin d) => M)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
      (continuousOn_univ.mp (hg.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ => ⟨trivial, hs⟩)).aestronglyMeasurable)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by
      filter_upwards [ae_restrict_mem
        (AnalysisBase.Domains.CellCalculus.measurableSet_euclideanCell d)] with x hx
      exact hM ⟨(x, s), ⟨fun i => Ioc_subset_Icc_self (hx i), hs⟩, rfl⟩)
    (integrableOn_euclideanCell continuous_const) ?_
  filter_upwards with x
  exact (hg (x, s₀) ⟨trivial, hs₀⟩).comp
    (continuousWithinAt_const.prodMk continuousWithinAt_id) fun s hs => ⟨trivial, hs⟩

/-- **Lemma 7.28**, for any Hamiltonian and any `w`: a backward adjoint kernel has mass `1`
at every time `t ∈ (0, 1)`. -/
theorem integral_backwardAdjointKernel_eq_one_aux {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hσ : IsBackwardAdjointKernel H ε w x₀ σ) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∫ x in euclideanCell n, σ (x, t) = 1 := by
  obtain ⟨hcont, hper, hnn, hint, hweak⟩ := hσ
  set m : ℝ → ℝ := fun t => ∫ x in euclideanCell n, σ (x, t) with hm
  have hmcont : ContinuousOn m (Ico 0 1) := by
    intro s₀ hs₀
    have hT : s₀ < (s₀ + 1) / 2 := by linarith [hs₀.2]
    have hc := continuousOn_cell_integral_time (T := (s₀ + 1) / 2)
      (hcont.mono (prod_mono subset_rfl fun s hs => ⟨hs.1, by linarith [hs.2, hs₀.2]⟩))
    refine (hc s₀ ⟨hs₀.1, hT.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio ((s₀ + 1) / 2), isOpen_Iio, hT, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩
  have hK : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ →
      ∫ s in (0 : ℝ)..1, deriv χ s * m s = χ 1 - χ 0 * m 0 := by
    intro χ hχ
    have h := hweak (fun p => χ p.2) (hχ.comp contDiff_snd) (fun t => by
      intro k x; rfl)
    have hc : ∀ t, ∫ x in euclideanCell n, σ (x, t) * (ε * deriv χ t +
        inner ℝ (gradient (H x) (gradient (fun y : EuclideanSpace ℝ (Fin n) => w (y, t)) x))
          (gradient (fun y : EuclideanSpace ℝ (Fin n) => χ t) x) -
        ε ^ 4 * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => χ t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
        ε * deriv χ t * m t := by
      intro t
      have : ∀ x : EuclideanSpace ℝ (Fin n), σ (x, t) * (ε * deriv χ t +
        inner ℝ (gradient (H x) (gradient (fun y : EuclideanSpace ℝ (Fin n) => w (y, t)) x))
          (gradient (fun y : EuclideanSpace ℝ (Fin n) => χ t) x) -
        ε ^ 4 * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => χ t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
          σ (x, t) * (ε * deriv χ t) := by
        intro x
        have h1 : gradient (fun y : EuclideanSpace ℝ (Fin n) => χ t) x = 0 := by
          simp [gradient]
        simp [h1]
      simp_rw [this]
      rw [hm]; simp only
      rw [integral_mul_const]; ring
    have h2 : ∫ t in (0 : ℝ)..1, ε * deriv χ t * m t =
        ε * χ 1 - ε * ∫ x in euclideanCell n, σ (x, 0) * χ 0 := by
      refine Eq.trans (intervalIntegral.integral_congr fun t _ => (hc t).symm) ?_
      exact h
    have h3 : ∫ x in euclideanCell n, σ (x, 0) * χ 0 = χ 0 * m 0 := by
      rw [hm]; simp only; rw [integral_mul_const]; ring
    have h4 : ∫ t in (0 : ℝ)..1, ε * deriv χ t * m t = ε * ∫ t in (0 : ℝ)..1, deriv χ t * m t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [h3, h4] at h2
    have : ε * (∫ t in (0 : ℝ)..1, deriv χ t * m t) = ε * (χ 1 - χ 0 * m 0) := by
      rw [h2]; ring
    exact mul_left_cancel₀ hε.ne' this
  have h0 : m 0 = 1 := by
    have := hK (fun _ => 1) contDiff_const
    simp at this; linarith
  intro t ht
  exact eq_one_of_weak_time_identity hmcont h0 hK ht

end PDEBase.HamiltonJacobi

end
