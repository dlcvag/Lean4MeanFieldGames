/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Marcinkiewicz

/-!
# Diagonal Marcinkiewicz Interpolation with an `L^∞` Endpoint

This module proves the `(p₀, ∞)` endpoint case of the diagonal Marcinkiewicz interpolation
theorem: a subadditive operator of weak type `(p₀, p₀)` (`1 ≤ p₀ < ∞`) that is bounded on
`L^∞(μ)` is of strong type `(p, p)` for every `p₀ < p < ∞`, with the explicit constant
`2 * (p / (p - p₀))^(1/p) * A₀^(p₀/p) * A₁^((p - p₀)/p)`.

Ported and refactored from `LpSpaces/MarcinkiewiczMain.lean` (`marcinkiewicz_diagonal_finite_top`)
onto Mathlib's `MemLp`, `eLpNorm`, `lintegral_lintegral_swap`, `intervalIntegral.integral_rpow`,
and `AnalysisBase.Lp.lp_norm_distribution_function`.

## Main results

* `AnalysisBase.Lp.marcinkiewicz_interpolation_top`: diagonal Marcinkiewicz interpolation between
  weak type `(p₀, p₀)` and strong type `(∞, ∞)`.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace AnalysisBase.Lp

/-! ### Helper: `∫⁻ t in Ioo 0 c, ENNReal.ofReal (t ^ (α - 1)) = ENNReal.ofReal (c ^ α / α)` -/

private lemma lintegral_Ioo_rpow_sub_one {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (t ^ (α - 1)) =
      ENNReal.ofReal (c ^ α / α) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (α - 1)) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_Ioc : IntegrableOn (fun t : ℝ => t ^ (α - 1)) (Set.Ioc 0 c) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mp hint
  have hnonneg : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) c)), 0 ≤ t ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hIoo_eq_Ioc :
      ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (t ^ (α - 1)) =
        ∫⁻ t in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (t ^ (α - 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hIoo_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnonneg,
    ← intervalIntegral.integral_of_le hc, integral_rpow (Or.inl (by linarith))]
  have hsub : α - 1 + 1 = α := by ring
  rw [hsub, Real.zero_rpow hα.ne', sub_zero]

/-! ### Main theorem -/

/-- **Diagonal Marcinkiewicz interpolation with an `L^∞` endpoint**
(ported from `LpSpaces/MarcinkiewiczMain.lean`, `marcinkiewicz_diagonal_finite_top`).

Let `(α, μ)` be an `SFinite` measure space, let `β` be a normed additive commutative group, and
let `1 ≤ p₀ < p < ∞`, `0 ≤ A₀`, and `0 < A₁`. Suppose `T : (α → ℝ) → (α → β)` is subadditive in
norm on decompositions `f = fL + fH` with `fL ∈ L^∞(μ)` and `fH ∈ L^{p₀}(μ)`, has weak type
`(p₀, p₀)` with constant `A₀`, and is bounded on `L^∞(μ)` with constant `A₁`. Then for every
`f ∈ Lᵖ(μ)` with `T f` almost everywhere strongly measurable, `T f ∈ Lᵖ(μ)` and
`‖T f‖_{Lᵖ(μ)} ≤ C * ‖f‖_{Lᵖ(μ)}`, where the constant is
`C = (2^p * p * (A₀^{p₀} * A₁^{p - p₀} / (p - p₀)))^{1/p}`, equivalently
`2 * (p / (p - p₀))^{1/p} * A₀^{p₀/p} * A₁^{(p - p₀)/p}`. -/
theorem marcinkiewicz_interpolation_top {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] [NormedAddCommGroup β]
    {p₀ p : ℝ} (hp₀_one : 1 ≤ p₀) (hpp₀ : p₀ < p)
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 < A₁)
    {T : (α → ℝ) → (α → β)}
    (hT_sub : ∀ ⦃fL fH : α → ℝ⦄,
      MemLp fL ⊤ μ → MemLp fH (ENNReal.ofReal p₀) μ →
      ∀ᵐ x ∂μ, ‖T (fL + fH) x‖ ≤ ‖T fL x‖ + ‖T fH x‖)
    (hT₀ : ∀ ⦃g : α → ℝ⦄, MemLp g (ENNReal.ofReal p₀) μ →
      AEStronglyMeasurable (T g) μ ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖T g x‖ₑ} ^ (1 / p₀)) ≤
        ENNReal.ofReal A₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : α → ℝ⦄, MemLp g ⊤ μ →
      AEStronglyMeasurable (T g) μ ∧
      eLpNorm (T g) ⊤ μ ≤ ENNReal.ofReal A₁ * eLpNorm g ⊤ μ)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hTf_meas : AEStronglyMeasurable (T f) μ) :
    MemLp (T f) (ENNReal.ofReal p) μ ∧
      eLpNorm (T f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal
            (((2 : ℝ) ^ p * p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) ^ (1 / p)) *
          eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀ : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀_one
  have hp : 0 < p := lt_trans hp₀ hpp₀
  have hpp₀_pos : 0 < p - p₀ := sub_pos.mpr hpp₀
  have hp₀_ne_zero : (ENNReal.ofReal p₀ : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp₀
  have hp₀_ne_top : (ENNReal.ofReal p₀ : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_ne_zero : (ENNReal.ofReal p : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp
  have hp_ne_top : (ENNReal.ofReal p : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp₀_toReal : (ENNReal.ofReal p₀).toReal = p₀ := ENNReal.toReal_ofReal hp₀.le
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  -- Measurable representative `g` of `f` for Tonelli on `Ioi 0 × α`.
  let g : α → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  -- Step 1: Pointwise level-set bound for `t > 0` by splitting `f` at height `γ = t / (2 A₁)`.
  have hlevel : ∀ t : ℝ, 0 < t →
      μ {x | t < ‖T f x‖} ≤
        ENNReal.ofReal ((2 * A₀) ^ p₀ * t ^ (-p₀)) *
          ∫⁻ x, Set.indicator {x | t < 2 * A₁ * |g x|} (fun x => ‖g x‖ₑ ^ p₀) x ∂μ := by
    intro t ht
    let γ : ℝ := t / (2 * A₁)
    have hγ_pos : 0 < γ := by positivity
    let s : Set α := {x | |f x| ≤ γ}
    let sg : Set α := {x | |g x| ≤ γ}
    have hsg_meas : MeasurableSet sg :=
      measurableSet_le hg_meas.abs measurable_const
    have hs_ae : s =ᵐ[μ] sg := by
      filter_upwards [hfg] with x hx
      exact propext (by simp [s, sg, hx])
    let fL : α → ℝ := s.indicator f
    let fH : α → ℝ := sᶜ.indicator f
    have hsplit : fL + fH = f := by
      ext x
      simp only [Pi.add_apply, fL, fH]
      by_cases hx : x ∈ s
      · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
    have hfL_ae : fL =ᵐ[μ] sg.indicator g := by
      filter_upwards [hfg, hs_ae] with x hx hxs
      have hx_iff : x ∈ s ↔ x ∈ sg := eq_iff_iff.mp hxs
      by_cases h : x ∈ sg
      · simp [fL, Set.indicator_of_mem (hx_iff.mpr h), Set.indicator_of_mem h, hx]
      · simp [fL, Set.indicator_of_notMem (mt hx_iff.mp h), Set.indicator_of_notMem h]
    have hfH_ae : fH =ᵐ[μ] sgᶜ.indicator g := by
      filter_upwards [hfg, hs_ae] with x hx hxs
      have hx_iff : x ∈ s ↔ x ∈ sg := eq_iff_iff.mp hxs
      by_cases h : x ∈ sg
      · simp [fH, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hx_iff.mpr h)),
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]
      · simp [fH, Set.indicator_of_mem (Set.mem_compl (mt hx_iff.mp h)),
          Set.indicator_of_mem (Set.mem_compl h), hx]
    have hfL_meas : AEStronglyMeasurable fL μ :=
      (hg_meas.indicator hsg_meas).aestronglyMeasurable.congr hfL_ae.symm
    have hfH_meas : AEStronglyMeasurable fH μ :=
      (hg_meas.indicator hsg_meas.compl).aestronglyMeasurable.congr hfH_ae.symm
    -- `fL ∈ L^∞(μ)` with `eLpNorm fL ⊤ μ ≤ ENNReal.ofReal γ`.
    have hfL_norm : eLpNorm fL ⊤ μ ≤ ENNReal.ofReal γ := by
      rw [eLpNorm_exponent_top hfL_meas]
      refine essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : x ∈ s
      · simpa [fL, Set.indicator_of_mem hx, s] using hx
      · simp [fL, Set.indicator_of_notMem hx, hγ_pos.le]
    have hfL_mem : MemLp fL ⊤ μ :=
      lt_of_le_of_lt hfL_norm ENNReal.ofReal_lt_top
    -- `fH ∈ L^{p₀}(μ)` since `|fH x|^{p₀} ≤ γ^{p₀ - p} * |f x|^p`.
    have hfH_mem : MemLp fH (ENNReal.ofReal p₀) μ := by
      have hdom : ∀ x, ‖fH x‖ₑ ^ p₀ ≤ ENNReal.ofReal (γ ^ (p₀ - p)) * ‖f x‖ₑ ^ p := by
        intro x
        by_cases hx : x ∈ s
        · simp [fH, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
            ENNReal.zero_rpow_of_pos hp₀]
        · have hgt : γ < |f x| := lt_of_not_ge hx
          have hfx_pos : 0 < |f x| := lt_trans hγ_pos hgt
          have hreal : |f x| ^ p₀ ≤ γ ^ (p₀ - p) * |f x| ^ p := by
            have hpow : γ ^ (p - p₀) ≤ |f x| ^ (p - p₀) :=
              Real.rpow_le_rpow hγ_pos.le hgt.le hpp₀_pos.le
            have h1 : |f x| ^ p₀ * γ ^ (p - p₀) ≤ |f x| ^ p := by
              calc |f x| ^ p₀ * γ ^ (p - p₀)
                  ≤ |f x| ^ p₀ * |f x| ^ (p - p₀) :=
                    mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hfx_pos.le _)
                _ = |f x| ^ (p₀ + (p - p₀)) := (Real.rpow_add hfx_pos p₀ (p - p₀)).symm
                _ = |f x| ^ p := by ring_nf
            have hγ_pow_pos : 0 < γ ^ (p - p₀) := Real.rpow_pos_of_pos hγ_pos _
            have h2 : |f x| ^ p₀ ≤ |f x| ^ p / γ ^ (p - p₀) :=
              (le_div_iff₀ hγ_pow_pos).mpr h1
            have hneg : γ ^ (p₀ - p) = (γ ^ (p - p₀))⁻¹ := by
              rw [← Real.rpow_neg hγ_pos.le]; ring_nf
            rw [hneg, inv_mul_eq_div]
            exact h2
          simp only [fH, Set.indicator_of_mem (Set.mem_compl hx), Real.enorm_eq_ofReal_abs]
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ_pos.le _)]
          exact ENNReal.ofReal_le_ofReal hreal
      have hlt_f : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ∞ := by
        have hlt := hf.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hf.aestronglyMeasurable,
          hp_toReal] at hlt
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hlt
        exact lt_irrefl ∞ hlt
      have hlint_fH : ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ < ∞ := by
        calc ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ
            ≤ ∫⁻ x, ENNReal.ofReal (γ ^ (p₀ - p)) * ‖f x‖ₑ ^ p ∂μ := lintegral_mono hdom
          _ = ENNReal.ofReal (γ ^ (p₀ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt_f
      change eLpNorm fH (ENNReal.ofReal p₀) μ < ∞
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀_ne_zero hp₀_ne_top hfH_meas, hp₀_toReal]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_fH.ne
    -- Apply `hT₁` to `fL`: a.e. `‖T fL x‖ ≤ t / 2`.
    obtain ⟨hTfL_meas, hTfL_bd⟩ := hT₁ hfL_mem
    have hTfL_ess : eLpNormEssSup (T fL) μ ≤ ENNReal.ofReal (t / 2) := by
      calc eLpNormEssSup (T fL) μ
          = eLpNorm (T fL) ⊤ μ := (eLpNorm_exponent_top hTfL_meas).symm
        _ ≤ ENNReal.ofReal A₁ * eLpNorm fL ⊤ μ := hTfL_bd
        _ ≤ ENNReal.ofReal A₁ * ENNReal.ofReal γ := by gcongr
        _ = ENNReal.ofReal (A₁ * γ) := (ENNReal.ofReal_mul hA₁.le).symm
        _ = ENNReal.ofReal (t / 2) := by congr 1; dsimp only [γ]; field_simp [hA₁.ne']
    have hTfL_ae : ∀ᵐ x ∂μ, ‖T fL x‖ ≤ t / 2 := by
      filter_upwards [ae_le_essSup (f := fun x => ‖T fL x‖ₑ) (μ := μ)] with x hx
      have hle : ENNReal.ofReal ‖T fL x‖ ≤ ENNReal.ofReal (t / 2) := by
        simpa [ofReal_norm] using hx.trans hTfL_ess
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    -- Subadditivity gives `{x | t < ‖T f x‖} ⊆ᵐ {x | t / 2 < ‖T fH x‖}`.
    have hmeas_le : μ {x | t < ‖T f x‖} ≤ μ {x | ENNReal.ofReal (t / 2) < ‖T fH x‖ₑ} := by
      refine measure_mono_ae ?_
      filter_upwards [hT_sub hfL_mem hfH_mem, hTfL_ae] with x hsub hL hx
      rw [hsplit] at hsub
      have hx' : t < ‖T f x‖ := hx
      have hH : t / 2 < ‖T fH x‖ := by linarith
      change ENNReal.ofReal (t / 2) < ‖T fH x‖ₑ
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hH
    -- Apply weak type `(p₀, p₀)` to `fH` at level `t / 2`.
    obtain ⟨_, hTfH_bd⟩ := hT₀ hfH_mem
    have hweak :
        ENNReal.ofReal (t / 2) * μ {x | ENNReal.ofReal (t / 2) < ‖T fH x‖ₑ} ^ (1 / p₀) ≤
          ENNReal.ofReal A₀ * eLpNorm fH (ENNReal.ofReal p₀) μ :=
      (le_iSup (fun r : ℝ≥0∞ => r * μ {x | r < ‖T fH x‖ₑ} ^ (1 / p₀))
        (ENNReal.ofReal (t / 2))).trans hTfH_bd
    have hweak_pow := ENNReal.rpow_le_rpow hweak hp₀.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le,
      ENNReal.ofReal_rpow_of_nonneg hA₀ hp₀.le] at hweak_pow
    have heLp_fH : eLpNorm fH (ENNReal.ofReal p₀) μ ^ p₀ = ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀_ne_zero hp₀_ne_top hfH_meas,
        hp₀_toReal, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one]
    rw [heLp_fH] at hweak_pow
    have ht2_pow_pos : 0 < (t / 2) ^ p₀ := Real.rpow_pos_of_pos (by positivity) p₀
    have hdiv_le :
        μ {x | ENNReal.ofReal (t / 2) < ‖T fH x‖ₑ} ≤
          ENNReal.ofReal ((2 * A₀) ^ p₀ * t ^ (-p₀)) * ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ := by
      have hmul :
          ENNReal.ofReal (((t / 2) ^ p₀)⁻¹) *
            (ENNReal.ofReal ((t / 2) ^ p₀) * μ {x | ENNReal.ofReal (t / 2) < ‖T fH x‖ₑ}) ≤
          ENNReal.ofReal (((t / 2) ^ p₀)⁻¹) *
            (ENNReal.ofReal (A₀ ^ p₀) * ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ) := by gcongr
      have hcancel : ENNReal.ofReal (((t / 2) ^ p₀)⁻¹) * ENNReal.ofReal ((t / 2) ^ p₀) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht2_pow_pos.le),
          inv_mul_cancel₀ ht2_pow_pos.ne', ENNReal.ofReal_one]
      have hconst :
          ENNReal.ofReal (((t / 2) ^ p₀)⁻¹) * ENNReal.ofReal (A₀ ^ p₀) =
            ENNReal.ofReal ((2 * A₀) ^ p₀ * t ^ (-p₀)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht2_pow_pos.le)]
        congr 1
        rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2), inv_div,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hA₀, Real.rpow_neg ht.le]
        ring
      calc μ {x | ENNReal.ofReal (t / 2) < ‖T fH x‖ₑ}
          = (ENNReal.ofReal (((t / 2) ^ p₀)⁻¹) * ENNReal.ofReal ((t / 2) ^ p₀)) *
              μ {x | ENNReal.ofReal (t / 2) < ‖T fH x‖ₑ} := by rw [hcancel, one_mul]
        _ = ENNReal.ofReal (((t / 2) ^ p₀)⁻¹) *
              (ENNReal.ofReal ((t / 2) ^ p₀) * μ {x | ENNReal.ofReal (t / 2) < ‖T fH x‖ₑ}) := by
            ring
        _ ≤ ENNReal.ofReal (((t / 2) ^ p₀)⁻¹) *
              (ENNReal.ofReal (A₀ ^ p₀) * ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ) := hmul
        _ = (ENNReal.ofReal (((t / 2) ^ p₀)⁻¹) * ENNReal.ofReal (A₀ ^ p₀)) *
              ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ := by ring
        _ = ENNReal.ofReal ((2 * A₀) ^ p₀ * t ^ (-p₀)) * ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ := by rw [hconst]
    have hlint_eq :
        ∫⁻ x, ‖fH x‖ₑ ^ p₀ ∂μ =
          ∫⁻ x, Set.indicator {x | t < 2 * A₁ * |g x|} (fun x => ‖g x‖ₑ ^ p₀) x ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfH_ae] with x hx
      rw [hx]
      have hset_iff : x ∈ sgᶜ ↔ t < 2 * A₁ * |g x| := by
        simp only [sg, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, γ]
        exact div_lt_iff₀' (by positivity : 0 < 2 * A₁)
      by_cases h : x ∈ sgᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hset_iff.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hset_iff.mpr h),
          enorm_zero, ENNReal.zero_rpow_of_pos hp₀]
    exact hmeas_le.trans (hdiv_le.trans_eq (by rw [hlint_eq]))
  -- Step 2: Integrate over `t ∈ (0, ∞)` and apply Tonelli.
  have hF_meas : Measurable (fun q : ℝ × α =>
      Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
        (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) q) := by
    have hset : MeasurableSet {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|} :=
      measurableSet_lt measurable_fst (measurable_const.mul (hg_meas.abs.comp measurable_snd))
    have hval : Measurable (fun q : ℝ × α =>
        ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) :=
      ((measurable_fst.pow_const (p - p₀ - 1)).ennreal_ofReal).mul
        ((hg_meas.comp measurable_snd).enorm.pow_const p₀)
    exact hval.indicator hset
  have h_int_bound :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ENNReal.ofReal ((2 * A₀) ^ p₀) *
            ∫⁻ x, Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
              (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) (t, x) ∂μ := by
      intro t ht
      have ht_pos : 0 < t := ht
      have ht_comb :
          ENNReal.ofReal ((2 * A₀) ^ p₀ * t ^ (-p₀)) * ENNReal.ofReal (t ^ (p - 1)) =
            ENNReal.ofReal ((2 * A₀) ^ p₀) * ENNReal.ofReal (t ^ (p - p₀ - 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_assoc, ← Real.rpow_add ht_pos]
        congr 2; ring
      calc μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1))
          ≤ (ENNReal.ofReal ((2 * A₀) ^ p₀ * t ^ (-p₀)) *
              ∫⁻ x, Set.indicator {x | t < 2 * A₁ * |g x|} (fun x => ‖g x‖ₑ ^ p₀) x ∂μ) *
              ENNReal.ofReal (t ^ (p - 1)) := by gcongr; exact hlevel t ht_pos
        _ = (ENNReal.ofReal ((2 * A₀) ^ p₀ * t ^ (-p₀)) * ENNReal.ofReal (t ^ (p - 1))) *
              ∫⁻ x, Set.indicator {x | t < 2 * A₁ * |g x|} (fun x => ‖g x‖ₑ ^ p₀) x ∂μ := by ring
        _ = ENNReal.ofReal ((2 * A₀) ^ p₀) *
              (ENNReal.ofReal (t ^ (p - p₀ - 1)) *
                ∫⁻ x, Set.indicator {x | t < 2 * A₁ * |g x|} (fun x => ‖g x‖ₑ ^ p₀) x ∂μ) := by
            rw [ht_comb, mul_assoc]
        _ = ENNReal.ofReal ((2 * A₀) ^ p₀) *
              ∫⁻ x, ENNReal.ofReal (t ^ (p - p₀ - 1)) *
                Set.indicator {x | t < 2 * A₁ * |g x|} (fun x => ‖g x‖ₑ ^ p₀) x ∂μ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal ((2 * A₀) ^ p₀) *
              ∫⁻ x, Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
                (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) (t, x) ∂μ := by
            congr 1
            refine lintegral_congr fun x => ?_
            by_cases hx : t < 2 * A₁ * |g x|
            · have hx1 : x ∈ {x | t < 2 * A₁ * |g x|} := hx
              have hx2 : (t, x) ∈ {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|} := hx
              simp [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
            · have hx1 : x ∉ {x | t < 2 * A₁ * |g x|} := hx
              have hx2 : (t, x) ∉ {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|} := hx
              simp [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2]
    have htonelli :
        ∫⁻ t in Set.Ioi (0 : ℝ),
            (∫⁻ x, Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
              (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) (t, x) ∂μ) =
          ∫⁻ x,
            (∫⁻ t in Set.Ioi (0 : ℝ),
              Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
                (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) (t, x)) ∂μ :=
      lintegral_lintegral_swap hF_meas.aemeasurable
    have hinner : ∀ x : α,
        ∫⁻ t in Set.Ioi (0 : ℝ),
            Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
              (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) (t, x) =
          ENNReal.ofReal ((2 * A₁) ^ (p - p₀) / (p - p₀)) * ‖g x‖ₑ ^ p := by
      intro x
      have hset_int :
          ∫⁻ t in Set.Ioi (0 : ℝ),
              Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
                (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) (t, x) =
            (∫⁻ t in Set.Ioo (0 : ℝ) (2 * A₁ * |g x|), ENNReal.ofReal (t ^ (p - p₀ - 1))) *
              ‖g x‖ₑ ^ p₀ := by
        rw [← lintegral_mul_const' _ _ (ENNReal.rpow_lt_top_of_nonneg hp₀.le enorm_ne_top).ne]
        have hIoo : Set.Ioo (0 : ℝ) (2 * A₁ * |g x|) =
            Set.Iio (2 * A₁ * |g x|) ∩ Set.Ioi (0 : ℝ) := by
          ext t; simp [and_comm]
        rw [hIoo, ← Measure.restrict_restrict measurableSet_Iio,
          ← lintegral_indicator measurableSet_Iio]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        by_cases ht : t < 2 * A₁ * |g x|
        · have ht1 : (t, x) ∈ {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|} := ht
          have ht2 : t ∈ Set.Iio (2 * A₁ * |g x|) := ht
          simp [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2]
        · have ht1 : (t, x) ∉ {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|} := ht
          have ht2 : t ∉ Set.Iio (2 * A₁ * |g x|) := ht
          simp [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
      rw [hset_int, lintegral_Ioo_rpow_sub_one hpp₀_pos (by positivity)]
      have hpow_split :
          ENNReal.ofReal ((2 * A₁ * |g x|) ^ (p - p₀) / (p - p₀)) =
            ENNReal.ofReal ((2 * A₁) ^ (p - p₀) / (p - p₀)) * ‖g x‖ₑ ^ (p - p₀) := by
        rw [Real.mul_rpow (by positivity) (abs_nonneg _), mul_div_right_comm,
          ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpp₀_pos.le]
      rw [hpow_split, mul_assoc, ← ENNReal.rpow_add_of_nonneg (p - p₀) p₀ hpp₀_pos.le hp₀.le]
      congr 2; ring
    have hg_eq_f : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfg] with x hx
      rw [hx]
    have hconst_combine :
        ENNReal.ofReal ((2 * A₀) ^ p₀) * ENNReal.ofReal ((2 * A₁) ^ (p - p₀) / (p - p₀)) =
          ENNReal.ofReal ((2 : ℝ) ^ p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hA₀,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hA₁.le]
      have h2p : (2 : ℝ) ^ p₀ * (2 : ℝ) ^ (p - p₀) = (2 : ℝ) ^ p := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
      calc (2 : ℝ) ^ p₀ * A₀ ^ p₀ * ((2 : ℝ) ^ (p - p₀) * A₁ ^ (p - p₀) / (p - p₀))
          = ((2 : ℝ) ^ p₀ * (2 : ℝ) ^ (p - p₀)) * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀)) := by ring
        _ = (2 : ℝ) ^ p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀)) := by rw [h2p]
    calc ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((2 * A₀) ^ p₀) *
            ∫⁻ x, Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
              (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) (t, x) ∂μ :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
      _ = ENNReal.ofReal ((2 * A₀) ^ p₀) *
            ∫⁻ t in Set.Ioi (0 : ℝ),
              ∫⁻ x, Set.indicator {q : ℝ × α | q.1 < 2 * A₁ * |g q.2|}
                (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * ‖g q.2‖ₑ ^ p₀) (t, x) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((2 * A₀) ^ p₀) *
            ∫⁻ x, ENNReal.ofReal ((2 * A₁) ^ (p - p₀) / (p - p₀)) * ‖g x‖ₑ ^ p ∂μ := by
          rw [htonelli]; congr 1; exact lintegral_congr hinner
      _ = ENNReal.ofReal ((2 * A₀) ^ p₀) *
            (ENNReal.ofReal ((2 * A₁) ^ (p - p₀) / (p - p₀)) * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = (ENNReal.ofReal ((2 * A₀) ^ p₀) * ENNReal.ofReal ((2 * A₁) ^ (p - p₀) / (p - p₀))) *
            ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by rw [hg_eq_f, mul_assoc]
      _ = ENNReal.ofReal ((2 : ℝ) ^ p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) *
            ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by rw [hconst_combine]
  -- Step 3: Apply layer-cake identity on LHS and take `1 / p`-th powers.
  have hRHS_eq : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hf.aestronglyMeasurable,
      hp_toReal, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have hpow_le :
      eLpNorm (T f) (ENNReal.ofReal p) μ ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) *
          eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [lp_norm_distribution_function hp hTf_meas, ← hRHS_eq]
    have hconst :
        ENNReal.ofReal p * ENNReal.ofReal ((2 : ℝ) ^ p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) =
          ENNReal.ofReal ((2 : ℝ) ^ p * p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) := by
      rw [← ENNReal.ofReal_mul hp.le]
      congr 1; ring
    calc ENNReal.ofReal p *
            ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p *
            (ENNReal.ofReal ((2 : ℝ) ^ p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) *
              ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by gcongr
      _ = (ENNReal.ofReal p *
            ENNReal.ofReal ((2 : ℝ) ^ p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀)))) *
            ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ p * p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀))) *
            ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by rw [hconst]
  have hp_inv_nn : (0 : ℝ) ≤ 1 / p := by positivity
  have hC_nn : 0 ≤ (2 : ℝ) ^ p * p * (A₀ ^ p₀ * A₁ ^ (p - p₀) / (p - p₀)) := by positivity
  have h_raised := ENNReal.rpow_le_rpow hpow_le hp_inv_nn
  rw [← ENNReal.rpow_mul, mul_one_div, div_self hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp_inv_nn,
    ENNReal.ofReal_rpow_of_nonneg hC_nn hp_inv_nn,
    ← ENNReal.rpow_mul, mul_one_div, div_self hp.ne', ENNReal.rpow_one] at h_raised
  exact ⟨lt_of_le_of_lt h_raised
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), h_raised⟩

end AnalysisBase.Lp
