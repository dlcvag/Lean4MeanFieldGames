/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.FokkerPlanck.ContinuityEquationSuperposition

/-!
# The Superposition Measure on `C ([0, T]; ℝ)`

From `superposition_quantile` we build the probability measure `η = Θ_# Leb|_{(0, 1)}` on
`C ([0, T]; ℝ)`, `Θ (θ) = X (θ, ·)`, and show (`exists_pathMeasure`):

* `(e_t)_# η = μ_t` for every `t ∈ [0, T]`;
* `η`-almost every path `γ` satisfies `γ (t) - γ (0) = ∫_0^t v (γ (r), r) dr` for all
  `t ∈ [0, T]` (so it is Lipschitz and `γ' = v (γ, t)` almost everywhere).

For the almost-every statement the set of good paths is shown to be measurable
(`measurableSet_goodPaths`): by continuity in `t` it suffices to test countably many times.
The paths are extended by constants to `ℝ`; the extension requires `0 ≤ T`, so `goodPaths` takes
the hypothesis `0 ≤ T` as an argument.
-/

open MeasureTheory Set Filter
open PDEBase.FokkerPlanck.IntervalForm PDEBase.FokkerPlanck.Superposition

noncomputable section

namespace PDEBase.FokkerPlanck

/-- A path on `[0,T]`, extended by constants to `ℝ`. -/
def pathExt (T : ℝ) (hT : 0 ≤ T) (γ : C(Icc 0 T, ℝ)) (r : ℝ) : ℝ := γ (projIcc 0 T hT r)

lemma measurable_pathExt (T : ℝ) (hT : 0 ≤ T) :
    Measurable fun p : C(Icc 0 T, ℝ) × ℝ => pathExt T hT p.1 p.2 := by
  have h : Measurable (Function.uncurry fun (r : ℝ) (γ : C(Icc 0 T, ℝ)) => pathExt T hT γ r) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun γ => γ.continuous.comp (continuous_projIcc (h := hT)))
      (fun r => ContinuousMap.measurable_eval _)
  exact h.comp measurable_swap

section PathMeasure

variable {T R V : ℝ} {v m : ℝ → ℝ → ℝ}

/-- The paths `γ` with `γ(t) - γ(0) = ∫_0^t v(γ(r),r) dr` for all `t ∈ [0,T]`. -/
def goodPaths (T : ℝ) (hT : 0 ≤ T) (v : ℝ → ℝ → ℝ) : Set C(Icc 0 T, ℝ) :=
  {γ | ∀ t : Icc 0 T, γ t - γ ⟨0, left_mem_Icc.2 hT⟩ =
    ∫ r in (0 : ℝ)..t, v (pathExt T hT γ r) r}

lemma intervalIntegrable_vpath (h : IsDensityCurve T R V v m) (γ : C(Icc 0 T, ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun r => v (pathExt T h.T_pos.le γ r) r) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := V) (by simp [uIoc]) ?_
    (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact h.v_bound _ _)
  have hm : Measurable fun r : ℝ => (γ, r) := measurable_const.prodMk measurable_id
  exact (h.v_meas.comp (((measurable_pathExt T h.T_pos.le).comp hm).prodMk
    measurable_id)).aestronglyMeasurable

lemma measurableSet_goodPaths (h : IsDensityCurve T R V v m) :
    MeasurableSet (goodPaths T h.T_pos.le v) := by
  have hT := h.T_pos.le
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let G : C(Icc 0 T, ℝ) → ℝ → ℝ := fun γ t => ∫ r in (0 : ℝ)..t, v (pathExt T hT γ r) r
  have hF : Measurable fun p : C(Icc 0 T, ℝ) × ℝ => v (pathExt T hT p.1 p.2) p.2 :=
    h.v_meas.comp ((measurable_pathExt T hT).prodMk measurable_snd)
  have hG : ∀ t : ℝ, 0 ≤ t → Measurable fun γ => G γ t := by
    intro t ht
    have := (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 t))
      hF.stronglyMeasurable).measurable
    have e : (fun γ => G γ t) =
        fun γ => ∫ r, v (pathExt T hT γ r) r ∂(volume.restrict (Ioc 0 t)) := by
      funext γ; simp only [G]; rw [intervalIntegral.integral_of_le ht]
    rw [e]; exact this
  have hset : goodPaths T hT v = ⋂ d ∈ D, {γ : C(Icc 0 T, ℝ) |
      γ d - γ ⟨0, left_mem_Icc.2 hT⟩ = G γ d} := by
    ext γ
    simp only [goodPaths, mem_setOf_eq, mem_iInter]
    constructor
    · intro hγ d _; exact hγ d
    · intro hγ
      have hc : Continuous fun t : Icc (0 : ℝ) T => γ t - γ ⟨0, left_mem_Icc.2 hT⟩ - G γ t := by
        have h1 : Continuous fun t : ℝ => G γ t :=
          intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_vpath h γ a b) 0
        exact (γ.continuous.sub continuous_const).sub (h1.comp continuous_subtype_val)
      have := Continuous.ext_on hDd hc
        (continuous_const : Continuous fun _ : Icc (0 : ℝ) T => (0 : ℝ)) (fun d hd => by
          simp only [hγ d hd, sub_self])
      intro t
      have h5 : γ t - γ ⟨0, left_mem_Icc.2 hT⟩ - G γ t = 0 := congrFun this t
      show γ t - γ ⟨0, left_mem_Icc.2 hT⟩ = G γ t
      linarith
  rw [hset]
  refine MeasurableSet.biInter hDc fun d _ => ?_
  exact measurableSet_eq_fun ((ContinuousMap.measurable_eval d).sub
    (ContinuousMap.measurable_eval (⟨0, left_mem_Icc.2 hT⟩ : Icc (0 : ℝ) T))) (hG d d.2.1)

/-- **The superposition measure on path space.** -/
theorem exists_pathMeasure (h : IsDensityCurve T R V v m) (hI : HasIntervalForm T v m) :
    ∃ η : Measure C(Icc 0 T, ℝ), IsProbabilityMeasure η ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 T), Measure.map (fun γ => γ ⟨t, ht⟩) η =
        volume.withDensity (fun x => ENNReal.ofReal (m x t))) ∧
      (∀ᵐ γ ∂η, γ ∈ goodPaths T h.T_pos.le v) := by
  classical
  have hT := h.T_pos.le
  obtain ⟨X, hXm, hlip, hXR, hmap, hode⟩ := Superposition.superposition_1d h hI
  have hV := h.V_nonneg
  have hcont : ∀ θ ∈ Ioo (0 : ℝ) 1, Continuous (X θ) := fun θ hθ =>
    (LipschitzWith.of_dist_le_mul (K := V.toNNReal) (fun a b => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hV]; exact hlip θ hθ b a)).continuous
  let Θ : ℝ → C(Icc 0 T, ℝ) := fun θ =>
    if hθ : θ ∈ Ioo (0 : ℝ) 1 then ⟨fun t => X θ t.1, (hcont θ hθ).comp continuous_subtype_val⟩
    else 0
  have hΘapp : ∀ θ (t : Icc 0 T), Θ θ t = if θ ∈ Ioo (0 : ℝ) 1 then X θ t.1 else 0 := by
    intro θ t
    by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
    · simp only [Θ, dif_pos hθ, if_pos hθ]; rfl
    · simp only [Θ, dif_neg hθ, if_neg hθ]; rfl
  have hXslice : ∀ t : ℝ, Measurable fun θ => X θ t := fun t => hXm.of_uncurry_right
  have hΘm : Measurable Θ := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have : (fun θ => Θ θ t) = fun θ => if θ ∈ Ioo (0 : ℝ) 1 then X θ t.1 else 0 :=
      funext fun θ => hΘapp θ t
    rw [this]
    exact Measurable.ite measurableSet_Ioo (hXslice _) measurable_const
  refine ⟨Measure.map Θ lam, inferInstance, ?_, ?_⟩
  · intro t ht
    rw [Measure.map_map (ContinuousMap.measurable_eval _) hΘm]
    have hae : ((fun γ : C(Icc 0 T, ℝ) => γ ⟨t, ht⟩) ∘ Θ) =ᵐ[lam] fun θ => X θ t := by
      filter_upwards [ae_lam_mem] with θ hθ
      show Θ θ ⟨t, ht⟩ = X θ t
      rw [hΘapp, if_pos hθ]
    rw [Measure.map_congr hae]
    exact hmap t ht
  · have hmeasP := measurableSet_goodPaths h
    refine (ae_map_iff hΘm.aemeasurable hmeasP).2 ?_
    filter_upwards [ae_lam_mem, hode] with θ hθ hodeθ
    intro t
    have h1 := hodeθ 0 ⟨le_rfl, hT⟩ t t.2
    have h2 : Θ θ t - Θ θ ⟨0, left_mem_Icc.2 hT⟩ = X θ t.1 - X θ 0 := by
      simp only [hΘapp, if_pos hθ]
    rw [h2, h1]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : r ∈ Icc 0 T := by
      rw [uIcc_of_le t.2.1] at hr
      exact ⟨hr.1, hr.2.trans t.2.2⟩
    have hpe : pathExt T hT (Θ θ) r = X θ r := by
      simp only [pathExt, hΘapp, if_pos hθ, projIcc_of_mem hT hr']
    show v (X θ r) r = v (pathExt T hT (Θ θ) r) r
    rw [hpe]

end PathMeasure

end PDEBase.FokkerPlanck
