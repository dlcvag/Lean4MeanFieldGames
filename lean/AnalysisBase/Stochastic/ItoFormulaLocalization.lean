/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaCalculus
import AnalysisBase.Stochastic.ItoFormulaRegularity
import AnalysisBase.Stochastic.ItoIntegralWContinuity

/-!
# Localization in `g` for the Itô formula

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.1.2. The Itô formula is first
proved for `g` of class `C²` on `[0, ∞) × ℝ` that vanishes for large `|x|`. This file extends it,
path by path, to every `g` of class `C²` on `[0, ∞) × ℝ`.

## Main results

* `AnalysisBase.Stochastic.exists_cutoff_contDiffOn`: `g' = χ g`, with `χ` a smooth bump equal to
  `1` on `[-m, m]` and to `0` for `|x| ≥ m + 1`, is `C²` on `[0, ∞) × ℝ`, vanishes for
  `|x| ≥ m + 1`, and agrees with `g`, `∂ₜg`, `∂ₓg` and `∂ₓₓg` where `|x| < m`.
* `AnalysisBase.Stochastic.ae_eq_ito_formula_of_forall_support`: if the formula holds for every
  `g` vanishing for large `|x|`, it holds for every `g`.

## Method

Let `g_m` be the cutoff of `g` at level `m + 1`. Along a continuous path, `|X_s| < m + 1` for all
`s ≤ t` once `m` is large, and then `g_m`, `∂ₜg_m`, `∂ₓg_m` and `∂ₓₓg_m` agree with those of `g`
at `(s, X_s)` for every `s ∈ [0, t]`. So `g_m(t, X_t)`, `g_m(0, X_0)` and the `ds`-integral of the
formula for `g_m` are eventually those for `g`, and `∫_0^t (∂ₓg_m - ∂ₓg)² v² ds` is eventually
`0`. By the continuity in probability of the integral on `W(0, t)`, the integrals
`∫_0^t ∂ₓg_m v dB` tend to `∫_0^t ∂ₓg v dB` in probability, hence almost surely along a
subsequence. Along it, the formula for `g_m` shows that they are eventually
`g(t, X_t) - g(0, X_0) - ∫_0^t (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²) ds`, which is therefore the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Cutting off a `C²` function in space**: for `m > 0` there is `g'`, `C²` on `[0, ∞) × ℝ`,
vanishing for `|x| ≥ m + 1`, which agrees with `g`, with its time derivative within `[0, ∞)`, and
with its first and second space derivatives where `|x| < m`. -/
theorem exists_cutoff_contDiffOn {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) {m : ℝ} (hm : 0 < m) :
    ∃ g' : ℝ → ℝ → ℝ, ContDiffOn ℝ 2 (Function.uncurry g') (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ s x, 0 ≤ s → m + 1 ≤ |x| → g' s x = 0) ∧
      ∀ s x, 0 ≤ s → |x| < m → g' s x = g s x ∧
        derivWithin (fun r ↦ g' r x) (Set.Ici 0) s =
          derivWithin (fun r ↦ g r x) (Set.Ici 0) s ∧
        deriv (g' s) x = deriv (g s) x ∧ deriv (deriv (g' s)) x = deriv (deriv (g s)) x := by
  let χ : ContDiffBump (0 : ℝ) := ⟨m, m + 1, hm, by linarith⟩
  have hχ1 : ∀ y : ℝ, |y| < m → χ y = 1 := fun y hy ↦
    χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy.le)
  refine ⟨fun s x ↦ χ x * g s x, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ χ p.2) := χ.contDiff.comp contDiff_snd
    exact h1.contDiffOn.mul hg
  · intro s x _ hx
    have : χ x = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
    simp [this]
  · -- near a point with `|y| < m`, the cutoff is `1`
    have hev : ∀ s y, |y| < m → (fun z ↦ χ z * g s z) =ᶠ[𝓝 y] g s := by
      intro s y hy
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with z hz
      simp [hχ1 z hz]
    intro s x _ hx
    refine ⟨by simp [hχ1 x hx], ?_, (hev s x hx).deriv_eq, ?_⟩
    · congr 1
      funext r
      simp [hχ1 x hx]
    · refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with z hz
      exact (hev s z hz).deriv_eq

/-- Almost every point for Lebesgue measure on `[a, b]` lies in `[a, b]`. -/
private lemma ae_mem_Icc_timeVolume (a b : ℝ≥0) : ∀ᵐ s ∂(timeVolume a b), s ∈ Set.Icc a b :=
  ae_restrict_mem measurableSet_Icc

/-- Along a continuous path `x`, `|x s| < m + 1` for all `s ≤ t` once `m` is large. -/
private lemma eventually_abs_lt_of_continuous {x : ℝ≥0 → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    ∀ᶠ m : ℕ in atTop, ∀ s : ℝ≥0, s ≤ t → |x s| < (m : ℝ) + 1 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hx.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop N] with m hm s hs
  have h1 := hC s ⟨zero_le, hs⟩
  rw [Real.norm_eq_abs] at h1
  have h2 : (N : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- **Localization in `g` for the Itô formula** (Øksendal, proof of Theorem 4.1.2): if the
formula holds for every `g` of class `C²` on `[0, ∞) × ℝ` that vanishes for large `|x|`, then it
holds for every `g` of class `C²` on `[0, ∞) × ℝ`. -/
theorem ae_eq_ito_formula_of_forall_support {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B X u v : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hX : IsItoProcess X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (h : ∀ g : ℝ → ℝ → ℝ, ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ) →
      ∀ R : ℝ, (∀ s x, 0 ≤ s → R ≤ |x| → g s x = 0) → ∀ t : ℝ≥0,
      (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
        ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s + deriv (g s) (X s ω) * u s ω +
          deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) +
        itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω) ω)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    (t : ℝ≥0) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s + deriv (g s) (X s ω) * u s ω +
        deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω) ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  choose gm hgm hgm0 hgmeq using fun m : ℕ ↦
    exists_cutoff_contDiffOn hg (m := (m : ℝ) + 1) (by positivity)
  -- the formula for each cutoff, for all `m` at once
  have hform : ∀ᵐ ω ∂P, ∀ m : ℕ, gm m t (X t ω) = gm m 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ gm m r (X s ω)) (Set.Ici 0) s +
        deriv (gm m s) (X s ω) * u s ω +
        deriv (deriv (gm m s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (gm m s) (X s ω) * v s ω) ω :=
    ae_all_iff.2 fun m ↦ h (gm m) (hgm m) _ (hgm0 m) t
  -- along a continuous path, the cutoffs eventually agree with `g` on `[0, t]`
  have hpath : ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ s : ℝ≥0, s ≤ t →
      gm m s (X s ω) = g s (X s ω) ∧
      derivWithin (fun r ↦ gm m r (X s ω)) (Set.Ici 0) s =
        derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s ∧
      deriv (gm m s) (X s ω) = deriv (g s) (X s ω) ∧
      deriv (deriv (gm m s)) (X s ω) = deriv (deriv (g s)) (X s ω) := by
    filter_upwards [hXc] with ω hω
    filter_upwards [eventually_abs_lt_of_continuous hω t] with m hm s hs
    exact hgmeq m s (X s ω) (NNReal.coe_nonneg s) (hm s hs)
  -- the `dB`-integrands are in `W(0, t)`
  have hFW : ∀ m : ℕ, (fun (s : ℝ≥0) ω ↦ deriv (gm m s) (X s ω) * v s ω) ∈
      itoClassW ℱ P 0 t :=
    fun m ↦ mul_mem_itoClassW_of_continuousOn hX hXm hXa hXc
      (G := fun s x ↦ deriv (gm m s) x) (continuousOn_partialSpace (hgm m)) t
  have hfW : (fun (s : ℝ≥0) ω ↦ deriv (g s) (X s ω) * v s ω) ∈
      itoClassW ℱ P 0 t :=
    mul_mem_itoClassW_of_continuousOn hX hXm hXa hXc
      (G := fun s x ↦ deriv (g s) x) (continuousOn_partialSpace hg) t
  -- the `dB`-integrals of the cutoffs converge in probability
  have hconv : TendstoInMeasure P
      (fun m ↦ itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (gm m s) (X s ω) * v s ω)) atTop
      (itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω)) := by
    refine tendstoInMeasure_itoIntegralW_of_tendsto hB zero_le hFW
      (fun ω ↦ hfW.1.of_uncurry_right.aemeasurable) ?_
    intro ε hε
    have hmeas : ∀ m : ℕ, MeasurableSet {ω | ENNReal.ofReal ε ≤ ∫⁻ s, ENNReal.ofReal
        ((deriv (gm m s) (X s ω) * v s ω - deriv (g s) (X s ω) * v s ω) ^ 2)
          ∂(timeVolume 0 t)} := by
      intro m
      refine measurableSet_le measurable_const ?_
      exact Measurable.lintegral_prod_left (f := fun (s : ℝ≥0) ω ↦ ENNReal.ofReal
        ((deriv (gm m s) (X s ω) * v s ω - deriv (g s) (X s ω) * v s ω) ^ 2))
        (ENNReal.measurable_ofReal.comp (((hFW m).1.sub hfW.1).pow_const 2))
    have h0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
      (L := atTop) (A := ∅) MeasurableSet.empty hmeas ?_
    · simpa using h0
    · filter_upwards [hpath] with ω hω
      filter_upwards [hω] with m hm
      simp only [Set.mem_empty_iff_false, iff_false, not_le]
      have hzero : ∫⁻ s, ENNReal.ofReal ((deriv (gm m s) (X s ω) * v s ω -
          deriv (g s) (X s ω) * v s ω) ^ 2) ∂(timeVolume 0 t) = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [ae_mem_Icc_timeVolume 0 t] with s hs
        rw [(hm s hs.2).2.2.1]
        simp
      rw [hzero]
      exact ENNReal.ofReal_pos.2 hε
  -- a subsequence converges almost surely; along it the cutoff formulas identify the limit
  obtain ⟨ns, hns, hae⟩ := hconv.exists_seq_tendsto_ae
  filter_upwards [hae, hform, hpath] with ω hωae hωform hωpath
  have hlim : Tendsto (fun i ↦ itoIntegralW B ℱ P 0 t
      (fun s ω ↦ deriv (gm (ns i) s) (X s ω) * v s ω) ω) atTop
      (𝓝 (g t (X t ω) - g 0 (X 0 ω) - ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        deriv (g s) (X s ω) * u s ω + deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2)
          ∂(timeVolume 0 t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hns.tendsto_atTop.eventually hωpath] with i hm
    have hint : ∫ s, (derivWithin (fun r ↦ gm (ns i) r (X s ω)) (Set.Ici 0) s +
        deriv (gm (ns i) s) (X s ω) * u s ω +
        deriv (deriv (gm (ns i) s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) =
        ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s + deriv (g s) (X s ω) * u s ω +
          deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Icc_timeVolume 0 t] with s hs
      obtain ⟨-, h2, h3, h4⟩ := hm s hs.2
      rw [h2, h3, h4]
    have hT := (hm t le_rfl).1
    have h0 := (hm 0 zero_le).1
    rw [NNReal.coe_zero] at h0
    have := hωform (ns i)
    rw [hint, hT, h0] at this
    linarith
  have := tendsto_nhds_unique hlim hωae
  linarith

end AnalysisBase.Stochastic
