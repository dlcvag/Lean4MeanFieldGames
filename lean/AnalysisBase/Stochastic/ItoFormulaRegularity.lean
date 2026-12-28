/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcess
import AnalysisBase.Stochastic.ItoIsometry

/-!
# Regularity of `g(t, X_t)` for the Itô formula (Øksendal, Theorem 4.1.2)

Groundwork for Øksendal's Theorem 4.1.2: if `X` is an Itô process with continuous paths and
`G, G₀, G₁, G₂` are continuous on the closed half-plane `[0, ∞) × ℝ`, then the integrand and the
drift of the Itô formula for `g(t, X_t)` have the regularity that `IsItoProcess` asks for:
joint measurability, adaptedness, the integrability (4.1.4) of `(G v)²` and (4.1.5) of the drift.

## Main results

* `AnalysisBase.Stochastic.mul_mem_itoClassW_of_continuousOn`: `G(t, X_t) v ∈ W(0, T)`.
* `AnalysisBase.Stochastic.measurable_drift_comp`, `adapted_drift_comp`,
  `ae_lintegral_drift_comp_lt_top`: the regularity of the new drift.
* `AnalysisBase.Stochastic.isItoProcess_comp_of_ae_eq`: assembly into `IsItoProcess`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B X u v : ℝ≥0 → Ω → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {G G₀ G₁ G₂ : ℝ → ℝ → ℝ}

private lemma continuous_clamp
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ)) :
    Continuous fun p : ℝ × ℝ ↦ G (max p.1 0) p.2 :=
  hG.comp_continuous (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (max p.1 0, p.2))
    fun p ↦ ⟨Set.mem_Ici.2 (le_max_right _ _), Set.mem_univ _⟩

private lemma clamp_eq
    (t : ℝ≥0) (x : ℝ) : G (max (t : ℝ) 0) x = G t x := by
  rw [max_eq_left (NNReal.coe_nonneg t)]

/-- If `G` is continuous on the closed half-plane and `X` is jointly measurable, then
`(t, ω) ↦ G t (X t ω)` is jointly measurable. -/
theorem measurable_uncurry_comp_of_continuousOn
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ))
    (hXm : Measurable (Function.uncurry X)) :
    Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦ G t (X t ω)) := by
  have h : Measurable fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), X p.1 p.2) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk hXm
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ G (max (p.1 : ℝ) 0) (X p.1 p.2) :=
    (continuous_clamp hG).measurable.comp h
  have e : (fun p : ℝ≥0 × Ω ↦ G (max (p.1 : ℝ) 0) (X p.1 p.2)) =
      Function.uncurry fun (t : ℝ≥0) ω ↦ G t (X t ω) := funext fun p ↦ clamp_eq _ _
  rw [← e]
  exact hm

/-- If `G` is continuous on the closed half-plane and `X` is adapted, then so is
`t ↦ G t (X t)`. -/
theorem adapted_comp_of_continuousOn
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ))
    (hXa : Adapted ℱ X) : Adapted ℱ fun (t : ℝ≥0) ω ↦ G t (X t ω) := fun t ↦ by
  have hc : Continuous fun x : ℝ ↦ G t x := by
    have := (continuous_clamp hG).comp (Continuous.prodMk_right (t : ℝ))
    simpa [Function.comp_def, clamp_eq] using this
  exact hc.measurable.comp (hXa t)

/-- A path-wise bound: along a continuous path `x`, `G s (x s)` is bounded for `s ≤ T`. -/
private lemma exists_bound_comp
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ))
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, s ≤ T → |G s (x s)| ≤ C := by
  have hc : Continuous fun s : ℝ≥0 ↦ G s (x s) := by
    have := (continuous_clamp hG).comp (NNReal.continuous_coe.prodMk hx)
    simpa [Function.comp_def, clamp_eq] using this
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs ↦
    (hC s ⟨bot_le, hs⟩).trans (le_max_left _ _)⟩

/-- **`G(t, X_t) v ∈ W(0, T)`**: the new integrand of the Itô formula is in the class of
Definition 3.3.2. -/
theorem mul_mem_itoClassW_of_continuousOn
    (hX : IsItoProcess X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ)) (T : ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ G t (X t ω) * v t ω) ∈ itoClassW ℱ P 0 T := by
  obtain ⟨hvm, hva, hvi⟩ := hX.mem_itoClassW T
  refine ⟨(measurable_uncurry_comp_of_continuousOn hG hXm).mul hvm,
    fun t ↦ (adapted_comp_of_continuousOn hG hXa t).mul (hva t), ?_⟩
  filter_upwards [hXc, hvi] with ω hω hv
  obtain ⟨C, hC0, hC⟩ := exists_bound_comp hG hω T
  have hae : ∀ᵐ s ∂(timeVolume 0 T), s ∈ Set.Icc (0 : ℝ≥0) T :=
    ae_restrict_mem measurableSet_Icc
  calc ∫⁻ s, ENNReal.ofReal ((G s (X s ω) * v s ω) ^ 2) ∂(timeVolume 0 T)
      ≤ ∫⁻ s, ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (v s ω ^ 2) ∂(timeVolume 0 T) := by
        refine lintegral_mono_ae (hae.mono fun s hs ↦ ?_)
        rw [← ENNReal.ofReal_mul (sq_nonneg C)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.2 ((hC s hs.2).trans (le_abs_self C))) (sq_nonneg _)
    _ = ENNReal.ofReal (C ^ 2) * ∫⁻ s, ENNReal.ofReal (v s ω ^ 2) ∂(timeVolume 0 T) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv

/-- Measurability of the new drift of the Itô formula. -/
theorem measurable_drift_comp
    (hX : IsItoProcess X u v B ℱ P) (hXm : Measurable (Function.uncurry X))
    (hG₀ : ContinuousOn (Function.uncurry G₀) (Set.Ici 0 ×ˢ Set.univ))
    (hG₁ : ContinuousOn (Function.uncurry G₁) (Set.Ici 0 ×ˢ Set.univ))
    (hG₂ : ContinuousOn (Function.uncurry G₂) (Set.Ici 0 ×ˢ Set.univ)) :
    Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦
      G₀ t (X t ω) + G₁ t (X t ω) * u t ω + G₂ t (X t ω) * v t ω ^ 2 / 2) :=
  ((measurable_uncurry_comp_of_continuousOn hG₀ hXm).add
    ((measurable_uncurry_comp_of_continuousOn hG₁ hXm).mul hX.measurable_drift)).add
    (((measurable_uncurry_comp_of_continuousOn hG₂ hXm).mul
      ((hX.mem_itoClassW 0).1.pow_const 2)).div_const 2)

/-- Adaptedness of the new drift of the Itô formula. -/
theorem adapted_drift_comp
    (hX : IsItoProcess X u v B ℱ P) (hXa : Adapted ℱ X)
    (hG₀ : ContinuousOn (Function.uncurry G₀) (Set.Ici 0 ×ˢ Set.univ))
    (hG₁ : ContinuousOn (Function.uncurry G₁) (Set.Ici 0 ×ˢ Set.univ))
    (hG₂ : ContinuousOn (Function.uncurry G₂) (Set.Ici 0 ×ˢ Set.univ)) :
    Adapted ℱ fun (t : ℝ≥0) ω ↦
      G₀ t (X t ω) + G₁ t (X t ω) * u t ω + G₂ t (X t ω) * v t ω ^ 2 / 2 := fun t ↦
  ((adapted_comp_of_continuousOn hG₀ hXa t).add
    ((adapted_comp_of_continuousOn hG₁ hXa t).mul (hX.adapted_drift t))).add
    (((adapted_comp_of_continuousOn hG₂ hXa t).mul
      (((hX.mem_itoClassW 0).2.1 t).pow_const 2)).div_const 2)

/-- **(4.1.5) for the new drift**: almost surely, `∫_0^t |G₀ + G₁ u + G₂ v² / 2| ds < ∞`
for all `t`. -/
theorem ae_lintegral_drift_comp_lt_top
    (hX : IsItoProcess X u v B ℱ P) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hG₀ : ContinuousOn (Function.uncurry G₀) (Set.Ici 0 ×ˢ Set.univ))
    (hG₁ : ContinuousOn (Function.uncurry G₁) (Set.Ici 0 ×ˢ Set.univ))
    (hG₂ : ContinuousOn (Function.uncurry G₂) (Set.Ici 0 ×ˢ Set.univ)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s,
      ‖G₀ s (X s ω) + G₁ s (X s ω) * u s ω + G₂ s (X s ω) * v s ω ^ 2 / 2‖ₑ
        ∂(timeVolume 0 t) < ∞ := by
  have hn : ∀ N : ℕ, ∀ᵐ ω ∂P,
      ∫⁻ s, ENNReal.ofReal (v s ω ^ 2) ∂(timeVolume 0 N) < ∞ := fun N ↦
    (hX.mem_itoClassW N).2.2
  filter_upwards [ae_all_iff.2 hn, hX.ae_lintegral_drift_lt_top, hXc] with ω hv hu hω t
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨C₀, h₀, hC₀⟩ := exists_bound_comp hG₀ hω t
  obtain ⟨C₁, h₁, hC₁⟩ := exists_bound_comp hG₁ hω t
  obtain ⟨C₂, h₂, hC₂⟩ := exists_bound_comp hG₂ hω t
  have hae : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t :=
    ae_restrict_mem measurableSet_Icc
  have hum : Measurable fun s : ℝ≥0 ↦ u s ω :=
    Measurable.of_uncurry_right hX.measurable_drift
  have hvm : Measurable fun s : ℝ≥0 ↦ v s ω :=
    Measurable.of_uncurry_right (hX.mem_itoClassW 0).1
  have hmono : timeVolume 0 t ≤ timeVolume 0 (N : ℝ≥0) :=
    Measure.restrict_mono (Set.Icc_subset_Icc le_rfl hN) le_rfl
  have hv' : ∫⁻ s, ENNReal.ofReal (v s ω ^ 2) ∂(timeVolume 0 t) < ∞ :=
    (lintegral_mono' hmono le_rfl).trans_lt (hv N)
  have hu' := hu t
  calc ∫⁻ s, ‖G₀ s (X s ω) + G₁ s (X s ω) * u s ω + G₂ s (X s ω) * v s ω ^ 2 / 2‖ₑ
        ∂(timeVolume 0 t)
      ≤ ∫⁻ s, (ENNReal.ofReal C₀ + ENNReal.ofReal C₁ * ‖u s ω‖ₑ) +
          ENNReal.ofReal C₂ * ENNReal.ofReal (v s ω ^ 2) ∂(timeVolume 0 t) := by
        refine lintegral_mono_ae (hae.mono fun s hs ↦ ?_)
        have h1 := hC₀ s hs.2
        have h2 := hC₁ s hs.2
        have h3 := hC₂ s hs.2
        rw [← ofReal_norm, ← ofReal_norm (u s ω), ← ENNReal.ofReal_mul h₁,
          ← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_add h₀ (mul_nonneg h₁ (norm_nonneg _)),
          ← ENNReal.ofReal_add (add_nonneg h₀ (mul_nonneg h₁ (norm_nonneg _)))
            (mul_nonneg h₂ (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Real.norm_eq_abs] at *
        calc |G₀ s (X s ω) + G₁ s (X s ω) * u s ω + G₂ s (X s ω) * v s ω ^ 2 / 2|
            ≤ |G₀ s (X s ω)| + |G₁ s (X s ω)| * |u s ω| + |G₂ s (X s ω)| * v s ω ^ 2 := by
              refine (abs_add_le _ _).trans ?_
              refine add_le_add ((abs_add_le _ _).trans ?_) ?_
              · rw [abs_mul]
              · rw [abs_div, abs_mul, abs_pow, sq_abs, abs_two]
                nlinarith [mul_nonneg (abs_nonneg (G₂ s (X s ω))) (sq_nonneg (v s ω))]
          _ ≤ _ := by gcongr
    _ < ∞ := by
        rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu'⟩,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv'⟩

/-- **`g(t, X_t)` is an Itô process** (the regularity part of Øksendal, Theorem 4.1.2): if
`Y t` agrees almost surely with the Itô formula expression, then `Y` is an Itô process with
drift `G₀ + G₁ u + G₂ v² / 2` and diffusion `G₁ v`. -/
theorem isItoProcess_comp_of_ae_eq (hX : IsItoProcess X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hG₀ : ContinuousOn (Function.uncurry G₀) (Set.Ici 0 ×ˢ Set.univ))
    (hG₁ : ContinuousOn (Function.uncurry G₁) (Set.Ici 0 ×ˢ Set.univ))
    (hG₂ : ContinuousOn (Function.uncurry G₂) (Set.Ici 0 ×ˢ Set.univ)) {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ t, Y t =ᵐ[P] fun ω ↦ Y 0 ω +
      ∫ s, (G₀ s (X s ω) + G₁ s (X s ω) * u s ω + G₂ s (X s ω) * v s ω ^ 2 / 2)
        ∂(timeVolume 0 t) + itoIntegralW B ℱ P 0 t (fun s ω ↦ G₁ s (X s ω) * v s ω) ω) :
    IsItoProcess Y
      (fun t ω ↦ G₀ t (X t ω) + G₁ t (X t ω) * u t ω + G₂ t (X t ω) * v t ω ^ 2 / 2)
      (fun t ω ↦ G₁ t (X t ω) * v t ω) B ℱ P :=
  ⟨mul_mem_itoClassW_of_continuousOn hX hXm hXa hXc hG₁,
    measurable_drift_comp hX hXm hG₀ hG₁ hG₂, adapted_drift_comp hX hXa hG₀ hG₁ hG₂,
    ae_lintegral_drift_comp_lt_top hX hXc hG₀ hG₁ hG₂, hY⟩

end AnalysisBase.Stochastic
