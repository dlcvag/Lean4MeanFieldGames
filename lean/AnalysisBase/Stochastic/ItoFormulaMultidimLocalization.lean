/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoFormulaMultidimCalculus
import AnalysisBase.Stochastic.ItoFormulaMultidimRegularity
import AnalysisBase.Stochastic.ItoIntegralWContinuity
import AnalysisBase.Stochastic.ItoIntegralWLinear

/-!
# Localization in `g` for the general Itô formula

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.2.1. The general Itô formula is
first proved for `g` of class `C²` on `[0, ∞) × ℝⁿ` that vanishes for large `‖x‖`. This file
extends it, path by path, to every `g` of class `C²` on `[0, ∞) × ℝⁿ`. It is the `n`-dimensional
analogue of `AnalysisBase.Stochastic.ItoFormulaLocalization`, for the one-dimensional formula
(Theorem 4.1.2).

## Main results

* `AnalysisBase.Stochastic.exists_cutoff_contDiffOn_multidim`: `g' = χ g`, with `χ` a smooth bump
  equal to `1` on the closed ball of radius `r` and to `0` for `‖x‖ ≥ r + 1`, is `C²` on
  `[0, ∞) × ℝⁿ`, vanishes for `‖x‖ ≥ r + 1`, and agrees with `g`, `∂ₜg`, `∂ᵢg` and `∂ᵢⱼg` where
  `‖x‖ < r`.
* `AnalysisBase.Stochastic.ae_eq_ito_formula_multidim_of_forall_support`: if the general Itô
  formula holds for every `g` vanishing for large `‖x‖`, it holds for every `g`.

## Method

Let `g_k` be the cutoff of `g` at level `k + 1`. Along a continuous path, `‖X_s‖ < k + 1` for all
`s ≤ t` once `k` is large, by the compactness of `[0, t]`, and then `g_k`, `∂ₜg_k`, `∂ᵢg_k` and
`∂ᵢⱼg_k` agree with those of `g` at `(s, X_s)` for every `s ∈ [0, t]`. So `g_k(t, X_t)`,
`g_k(0, X_0)` and the `ds`-integral of the formula for `g_k` are eventually those for `g`, and, for
each `l`, `∫_0^t (∑ᵢ (∂ᵢg_k - ∂ᵢg) v_il)² ds` is eventually `0`. By the continuity in probability
of the integral on `W(0, t)` against the coordinate `B_l`, the integrals `∫_0^t ∑ᵢ ∂ᵢg_k v_il dB_l`
tend to `∫_0^t ∑ᵢ ∂ᵢg v_il dB_l` in probability, and so do their sums over `l`, hence almost surely
along a subsequence. Along it, the formula for `g_k` shows that these sums are eventually
`g(t, X_t) - g(0, X_0) - ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg u_i + ½ ∑ᵢ ∑ⱼ ∂ᵢⱼg ∑ₗ v_il v_jl) ds`, which is
therefore their limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Cutting off a `C²` function in space**, in `ℝⁿ`: for `r > 0` there is `g'`, `C²` on
`[0, ∞) × ℝⁿ`, vanishing for `‖x‖ ≥ r + 1`, which agrees with `g`, with its time derivative within
`[0, ∞)`, and with its first and second partial derivatives in space where `‖x‖ < r`. -/
theorem exists_cutoff_contDiffOn_multidim {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) {r : ℝ} (hr : 0 < r) :
    ∃ g' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry g') (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ s x, 0 ≤ s → r + 1 ≤ ‖x‖ → g' s x = 0) ∧
      ∀ s x, 0 ≤ s → ‖x‖ < r → g' s x = g s x ∧
        derivWithin (fun q ↦ g' q x) (Set.Ici 0) s =
          derivWithin (fun q ↦ g q x) (Set.Ici 0) s ∧
        (∀ i, fderiv ℝ (g' s) x (EuclideanSpace.single i 1) =
          fderiv ℝ (g s) x (EuclideanSpace.single i 1)) ∧
        ∀ i j, fderiv ℝ (fun z ↦ fderiv ℝ (g' s) z (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single j 1) =
          fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single j 1) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨r, r + 1, hr, by linarith⟩
  have hχ1 : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < r → χ y = 1 := fun y hy ↦
    χ.one_of_mem_closedBall (by simpa using hy.le)
  have hopen : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < r →
      {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < r} ∈ 𝓝 y := fun y hy ↦
    (isOpen_lt continuous_norm continuous_const).mem_nhds hy
  refine ⟨fun s x ↦ χ x * g s x, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ χ p.2) :=
      χ.contDiff.comp contDiff_snd
    exact h1.contDiffOn.mul hg
  · intro s x _ hx
    have : χ x = 0 := χ.zero_of_le_dist (by simpa using hx)
    simp [this]
  · -- near a point with `‖y‖ < r`, the cutoff is `1`
    have hev : ∀ s y, ‖y‖ < r → (fun z ↦ χ z * g s z) =ᶠ[𝓝 y] g s := by
      intro s y hy
      filter_upwards [hopen y hy] with z hz
      simp [hχ1 z hz]
    -- so the first partial derivatives agree near such a point
    have hev1 : ∀ s y i, ‖y‖ < r →
        (fun z ↦ fderiv ℝ (fun w ↦ χ w * g s w) z (EuclideanSpace.single i 1)) =ᶠ[𝓝 y]
          fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1) := by
      intro s y i hy
      filter_upwards [hopen y hy] with z hz
      rw [(hev s z hz).fderiv_eq]
    intro s x _ hx
    refine ⟨by simp [hχ1 x hx], ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · congr 1
      funext q
      simp [hχ1 x hx]
    · exact DFunLike.congr_fun (hev s x hx).fderiv_eq _
    · exact DFunLike.congr_fun (hev1 s x i hx).fderiv_eq _

/-- Along a continuous path `x` in a normed space, `‖x s‖ < k + 1` for all `s ≤ t` once `k` is
large. -/
private lemma eventually_norm_lt_add_one_of_continuous {E : Type*} [NormedAddCommGroup E]
    {x : ℝ≥0 → E} (hx : Continuous x) (t : ℝ≥0) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℝ≥0, s ≤ t → ‖x s‖ < (k : ℝ) + 1 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hx.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop N] with k hk s hs
  have h1 := hC s ⟨zero_le, hs⟩
  have h2 : (N : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- **Localization in `g` for the general Itô formula** (Øksendal, proof of Theorem 4.2.1): if
the formula holds for every `g` of class `C²` on `[0, ∞) × ℝⁿ` that vanishes for large `‖x‖`, then
it holds for every `g` of class `C²` on `[0, ∞) × ℝⁿ`. -/
theorem ae_eq_ito_formula_multidim_of_forall_support {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hX : IsItoProcessMultidim X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (h : ∀ g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ) →
      ∀ R : ℝ, (∀ s x, 0 ≤ s → R ≤ ‖x‖ → g s x = 0) → ∀ t : ℝ≥0,
      (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
        ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
          ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
          (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
              (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2)
            ∂(timeVolume 0 t) +
        ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
          (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω)
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) (t : ℝ≥0) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  choose gk hgk hgk0 hgkeq using fun k : ℕ ↦
    exists_cutoff_contDiffOn_multidim hg (r := (k : ℝ) + 1) (by positivity)
  have hIcc : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
  -- the formula for each cutoff, for all `k` at once
  have hform : ∀ᵐ ω ∂P, ∀ k : ℕ, gk k t (X t ω) = gk k 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ gk k r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (gk k s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (gk k s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2)
          ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (gk k s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω :=
    ae_all_iff.2 fun k ↦ h (gk k) (hgk k) _ (hgk0 k) t
  -- along a continuous path, the cutoffs eventually agree with `g` on `[0, t]`
  have hpath : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ s : ℝ≥0, s ≤ t →
      gk k s (X s ω) = g s (X s ω) ∧
      derivWithin (fun r ↦ gk k r (X s ω)) (Set.Ici 0) s =
        derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s ∧
      (∀ i, fderiv ℝ (gk k s) (X s ω) (EuclideanSpace.single i 1) =
        fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1)) ∧
      ∀ i j, fderiv ℝ (fun z ↦ fderiv ℝ (gk k s) z (EuclideanSpace.single i 1)) (X s ω)
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
          (EuclideanSpace.single j 1) := by
    filter_upwards [hXc] with ω hω
    filter_upwards [eventually_norm_lt_add_one_of_continuous hω t] with k hk s hs
    exact hgkeq k s (X s ω) (NNReal.coe_nonneg s) (hk s hs)
  -- the `dB_l`-integrands are in `W(0, t)`
  have hW : ∀ {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ},
      ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) → ∀ l, (fun (s : ℝ≥0) ω ↦
        ∑ i, fderiv ℝ (f s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ∈
        itoClassW ℱ P 0 t := fun {f} hf l ↦
    sum_mul_mem_itoClassW_multidim hXm hXa hXc
      (G := fun i s x ↦ fderiv ℝ (f s) x (EuclideanSpace.single i 1))
      (fun _ ↦ (continuousOn_fderiv_slice_multidim hf).clm_apply continuousOn_const)
      (fun i ↦ hX.mem_itoClassW i l t)
  -- the `dB_l`-integrals of the cutoffs converge in probability
  have hconv : ∀ l, TendstoInMeasure P (fun k ↦ itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
      (fun s ω ↦ ∑ i, fderiv ℝ (gk k s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω)) atTop
      (itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω)) := by
    intro l
    refine tendstoInMeasure_itoIntegralW_of_tendsto (hB.isFilteredPreBrownianReal_coord l)
      zero_le (fun k ↦ hW (hgk k) l) (fun ω ↦ (hW hg l).1.of_uncurry_right.aemeasurable) ?_
    intro ε hε
    have hmeas : ∀ k : ℕ, MeasurableSet {ω | ENNReal.ofReal ε ≤ ∫⁻ (s : ℝ≥0), ENNReal.ofReal
        ((∑ i, fderiv ℝ (gk k s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω -
          ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ^ 2)
          ∂(timeVolume 0 t)} := by
      intro k
      refine measurableSet_le measurable_const ?_
      exact Measurable.lintegral_prod_left (f := fun (s : ℝ≥0) ω ↦ ENNReal.ofReal
        ((∑ i, fderiv ℝ (gk k s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω -
          ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ^ 2))
        (ENNReal.measurable_ofReal.comp (((hW (hgk k) l).1.sub (hW hg l).1).pow_const 2))
    have h0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
      (L := atTop) (A := ∅) MeasurableSet.empty hmeas ?_
    · simpa using h0
    · filter_upwards [hpath] with ω hω
      filter_upwards [hω] with k hk
      simp only [Set.mem_empty_iff_false, iff_false, not_le]
      have hzero : ∫⁻ (s : ℝ≥0), ENNReal.ofReal
          ((∑ i, fderiv ℝ (gk k s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω -
            ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ^ 2)
            ∂(timeVolume 0 t) = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hIcc] with s hs
        simp [(hk s hs.2).2.2.1]
      rw [hzero]
      exact ENNReal.ofReal_pos.2 hε
  -- a subsequence converges almost surely; along it the cutoff formulas identify the limit
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_finset_sum Finset.univ fun l _ ↦ hconv l).exists_seq_tendsto_ae
  filter_upwards [hae, hform, hpath] with ω hωae hωform hωpath
  have hlim : Tendsto (fun a ↦ ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
      (fun s ω ↦ ∑ i, fderiv ℝ (gk (ns a) s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω)
        ω) atTop
      (𝓝 (g t (X t ω) - g 0 (X 0 ω) - ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2)
          ∂(timeVolume 0 t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hns.tendsto_atTop.eventually hωpath] with a hk
    have hint : ∫ s, (derivWithin (fun r ↦ gk (ns a) r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (gk (ns a) s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (gk (ns a) s) z (EuclideanSpace.single i 1))
            (X s ω) (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2)
          ∂(timeVolume 0 t) =
        ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
          ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
          (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
              (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2)
          ∂(timeVolume 0 t) := by
      refine integral_congr_ae ?_
      filter_upwards [hIcc] with s hs
      obtain ⟨-, h2, h3, h4⟩ := hk s hs.2
      simp only [h2, h3, h4]
    have hT := (hk t le_rfl).1
    have h0 := (hk 0 zero_le).1
    rw [NNReal.coe_zero] at h0
    have := hωform (ns a)
    rw [hint, hT, h0] at this
    linarith
  have := tendsto_nhds_unique hlim hωae
  linarith

end AnalysisBase.Stochastic
