/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.ControlledODE
import PDEBase.Control.ControlledODEExistence
import PDEBase.Spec.Control.DiscountedValue

/-!
# Discounted Value Function and Dynamic Programming Principle

This file formalizes Section 2.1 (`chapter2-HJ.tex`, lines 108–140), the uniform bound from
Theorem 2.9 (`Regularity of the value function based on DPP`, line 322), and Theorem 2.6
(`DPP`, lines 222–228; proof lines 230–301) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory
and Applications*.

The first forms of the bound and of the DPP take trajectory existence as a hypothesis `hex`.
The forms with suffix `_of_compact` are the book's: they take the standing assumptions of
Section 2.1 on `V` and `b` (`chapter2-HJ.tex`, lines 51–64), and discharge `hex` with
`isControlledTrajectory_exists`, which rests on `PDEBase.Control.controlledODE_exists`.
`discountedValue` itself is the infimum over all admissible `(v, y)` pairs.

`IsControlledTrajectory`, `discountedCost` and `discountedValue` are defined in
`PDEBase.Spec.Control.DiscountedValue`.

## Main declarations

* `PDEBase.Control.IsControlledTrajectory`: predicate for integral solutions of the controlled ODE.
* `PDEBase.Control.glueControl`, `PDEBase.Control.glueTrajectory`: concatenation at time `t`.
* `PDEBase.Control.discountedCost`: discounted infinite-horizon cost functional `J(x, v)`.
* `PDEBase.Control.discountedValue`: discounted value function `u(x) = inf_v J(x, v)`.
* `PDEBase.Control.isControlledTrajectory_shift`: shifting a trajectory and control by `t ≥ 0`.
* `PDEBase.Control.measurable_glueControl`: measurability of a glued control.
* `PDEBase.Control.isControlledTrajectory_glue`: gluing two trajectories at time `t ≥ 0`.
* `PDEBase.Control.integrableOn_discountedCost`, `PDEBase.Control.abs_discountedCost_le`:
  integrability and `C / λ` bound on `discountedCost`.
* `PDEBase.Control.discountedValue_bddBelow`, `PDEBase.Control.abs_discountedValue_le`:
  non-vacuity and `C / λ` bound on `discountedValue` (Tran Theorem 2.9, first claim).
* `PDEBase.Control.discountedValue_dpp`: Dynamic Programming Principle (Tran Theorem 2.6).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Control

/-! ### Definitions -/

/-- Concatenation of a control `v` on `(-∞, t]` with a shifted control `w(· - t)` on `(t, ∞)`
(Tran, `chapter2-HJ.tex`, lines 262–267). -/
def glueControl {V : Type*} (t : ℝ) (v w : ℝ → V) (s : ℝ) : V :=
  if s ≤ t then v s else w (s - t)

/-- Concatenation of a trajectory `y₁` on `(-∞, t]` with a shifted trajectory `y₂(· - t)` on
`(t, ∞)` (Tran, `chapter2-HJ.tex`, lines 270–275). -/
def glueTrajectory {n : ℕ} (t : ℝ) (y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n))
    (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if s ≤ t then y₁ s else y₂ (s - t)

/-! ### Shifting and gluing controls and trajectories -/

/-- Shifting a controlled trajectory `y` and control `v` by `t ≥ 0` yields a controlled trajectory
starting at `y t` (Tran, `chapter2-HJ.tex`, lines 239–245). -/
theorem isControlledTrajectory_shift {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {v : ℝ → V} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsControlledTrajectory b x v y) {t : ℝ} (ht : 0 ≤ t) :
    IsControlledTrajectory b (y t) (fun s => v (s + t)) (fun s => y (s + t)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hy.1.comp (continuous_id.add continuous_const).continuousOn
      fun s hs => show (0 : ℝ) ≤ s + t by linarith [Set.mem_Ici.mp hs]
  · intro s hs
    have hint_t : IntervalIntegrable (fun τ => b (y τ) (v τ)) volume 0 t := hy.2.1 t ht
    have hint_st : IntervalIntegrable (fun τ => b (y τ) (v τ)) volume 0 (s + t) :=
      hy.2.1 (s + t) (by linarith)
    have hint_ts : IntervalIntegrable (fun τ => b (y τ) (v τ)) volume t (s + t) :=
      hint_t.symm.trans hint_st
    simpa using hint_ts.comp_add_right t
  · intro s hs
    have hint_t : IntervalIntegrable (fun τ => b (y τ) (v τ)) volume 0 t := hy.2.1 t ht
    have hint_st : IntervalIntegrable (fun τ => b (y τ) (v τ)) volume 0 (s + t) :=
      hy.2.1 (s + t) (by linarith)
    have hint_ts : IntervalIntegrable (fun τ => b (y τ) (v τ)) volume t (s + t) :=
      hint_t.symm.trans hint_st
    have hshift : (∫ τ in (0 : ℝ)..s, b (y (τ + t)) (v (τ + t))) =
        ∫ τ in t..(s + t), b (y τ) (v τ) := by
      simpa using intervalIntegral.integral_comp_add_right (fun τ => b (y τ) (v τ)) (a := 0)
        (b := s) t
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_t hint_ts
    dsimp only
    rw [hshift, hy.2.2 t ht, hy.2.2 (s + t) (by linarith), add_assoc, hadj]

/-- Gluing two measurable controls at time `t` yields a measurable control
(Tran, `chapter2-HJ.tex`, lines 262–267). -/
theorem measurable_glueControl {V : Type*} [MeasurableSpace V]
    (t : ℝ) {v w : ℝ → V} (hv : Measurable v) (hw : Measurable w) :
    Measurable (glueControl t v w) :=
  Measurable.ite measurableSet_Iic hv (hw.comp (measurable_id.sub measurable_const))

/-- Gluing a controlled trajectory `y₁` (from `x` with control `v`) on `[0, t]` with a controlled
trajectory `y₂` (from `y₁ t` with control `w`) shifted to `[t, ∞)` yields a controlled trajectory
from `x` with control `glueControl t v w` (Tran, `chapter2-HJ.tex`, lines 269–275). -/
theorem isControlledTrajectory_glue {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {v w : ℝ → V}
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (hy₁ : IsControlledTrajectory b x v y₁)
    (hy₂ : IsControlledTrajectory b (y₁ t) w y₂) :
    IsControlledTrajectory b x (glueControl t v w) (glueTrajectory t y₁ y₂) := by
  have hy₂_zero : y₂ 0 = y₁ t := by
    simpa using hy₂.2.2 0 le_rfl
  -- Continuity of glueTrajectory on [0, ∞)
  have hcont : ContinuousOn (glueTrajectory t y₁ y₂) (Set.Ici 0) := by
    intro s hs
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have hev : glueTrajectory t y₁ y₂ =ᶠ[𝓝[Set.Ici 0] s] y₁ := by
        refine Filter.eventually_of_mem
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)) fun τ hτ => ?_
        simp [glueTrajectory, le_of_lt (Set.mem_Iio.mp hτ)]
      exact (hy₁.1 s hs).congr_of_eventuallyEq hev (by simp [glueTrajectory, le_of_lt hlt])
    · -- At s = t, glue left limit from Icc 0 t and right limit from Ici t
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhdsWithin_nhds.mp (hy₁.1 s hs) ε hε
      obtain ⟨δ₁, hδ₁, h₁⟩ := h1
      have h2 := Metric.tendsto_nhdsWithin_nhds.mp (hy₂.1 0 (Set.mem_Ici.mpr le_rfl)) ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := h2
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist => ?_⟩
      have hgt_t : glueTrajectory s y₁ y₂ s = y₁ s := by simp [glueTrajectory]
      rw [hgt_t]
      by_cases hτt : τ ≤ s
      · simp only [glueTrajectory, hτt, ↓reduceIte]
        exact h₁ hτ (lt_of_lt_of_le hdist (min_le_left _ _))
      · push Not at hτt
        simp only [glueTrajectory, not_le.mpr hτt, ↓reduceIte, ← hy₂_zero]
        have hmem : τ - s ∈ Set.Ici (0 : ℝ) := by
          rw [Set.mem_Ici]; linarith
        have hdist' : dist (τ - s) 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero]
          rw [Real.dist_eq] at hdist
          exact lt_of_lt_of_le hdist (min_le_right _ _)
        exact h₂ hmem hdist'
    · have hev : glueTrajectory t y₁ y₂ =ᶠ[𝓝[Set.Ici 0] s] fun τ => y₂ (τ - t) := by
        refine Filter.eventually_of_mem
          (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)) fun τ hτ => ?_
        simp [glueTrajectory, not_le.mpr (Set.mem_Ioi.mp hτ)]
      have hc2 : ContinuousWithinAt (fun τ => y₂ (τ - t)) (Set.Ici 0) s := by
        have hc_at : ContinuousAt (fun τ => y₂ (τ - t)) s := by
          have hst : s - t ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hgt
          have hcat : ContinuousAt y₂ (s - t) :=
            (hy₂.1.mono Set.Ioi_subset_Ici_self).continuousAt (isOpen_Ioi.mem_nhds hst)
          exact ContinuousAt.comp (g := y₂) (f := fun τ => τ - t)
            hcat (continuousAt_id.sub continuousAt_const)
        exact hc_at.continuousWithinAt
      exact hc2.congr_of_eventuallyEq hev (by simp [glueTrajectory, not_le.mpr hgt])
  -- Helper: integrand on [0, s] for s ≤ t agrees everywhere with b (y₁ τ) (v τ)
  have hcongr_le : ∀ s, 0 ≤ s → s ≤ t →
      EqOn (fun τ => b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ))
        (fun τ => b (y₁ τ) (v τ)) (Set.uIoc 0 s) := by
    intro s hs hst τ hτ
    rw [Set.uIoc_of_le hs] at hτ
    have hτt : τ ≤ t := le_trans hτ.2 hst
    simp [glueTrajectory, glueControl, hτt]
  -- Helper: integrand on (t, s] for t ≤ s agrees everywhere with b (y₂ (τ - t)) (w (τ - t))
  have hcongr_gt : ∀ s, t ≤ s →
      EqOn (fun τ => b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ))
        (fun τ => b (y₂ (τ - t)) (w (τ - t))) (Set.uIoc t s) := by
    intro s hts τ hτ
    rw [Set.uIoc_of_le hts] at hτ
    have hnt : ¬ τ ≤ t := not_le.mpr hτ.1
    simp [glueTrajectory, glueControl, hnt]
  -- IntervalIntegrable on [0, s] for all s ≥ 0
  have hint : ∀ s, 0 ≤ s →
      IntervalIntegrable (fun τ => b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ))
        volume 0 s := by
    intro s hs
    by_cases hst : s ≤ t
    · exact (hy₁.2.1 s hs).congr (fun τ hτ => (hcongr_le s hs hst hτ).symm)
    · push Not at hst
      have h1 : IntervalIntegrable
          (fun τ => b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ)) volume 0 t :=
        (hy₁.2.1 t ht).congr (fun τ hτ => (hcongr_le t ht le_rfl hτ).symm)
      have h2_raw : IntervalIntegrable (fun τ => b (y₂ (τ - t)) (w (τ - t))) volume t s := by
        simpa using (hy₂.2.1 (s - t) (by linarith)).comp_sub_right t
      have h2 : IntervalIntegrable
          (fun τ => b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ)) volume t s :=
        h2_raw.congr (fun τ hτ => (hcongr_gt s hst.le hτ).symm)
      exact h1.trans h2
  -- Integral equation on [0, ∞)
  have heq : ∀ s, 0 ≤ s →
      glueTrajectory t y₁ y₂ s =
        x + ∫ τ in (0 : ℝ)..s, b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ) := by
    intro s hs
    by_cases hst : s ≤ t
    · have hcongr := intervalIntegral.integral_congr_ae (μ := volume)
        (Filter.Eventually.of_forall fun τ hτ => hcongr_le s hs hst hτ)
      rw [show glueTrajectory t y₁ y₂ s = y₁ s by simp [glueTrajectory, hst]]
      rw [hcongr]
      exact hy₁.2.2 s hs
    · push Not at hst
      have h1_int : IntervalIntegrable
          (fun τ => b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ)) volume 0 t := hint t ht
      have h2_int : IntervalIntegrable
          (fun τ => b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ)) volume t s :=
        h1_int.symm.trans (hint s hs)
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1_int h2_int
      have h1_eq : (∫ τ in (0 : ℝ)..t,
          b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ)) =
          ∫ τ in (0 : ℝ)..t, b (y₁ τ) (v τ) :=
        intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall fun τ hτ => hcongr_le t ht le_rfl hτ)
      have h2_eq : (∫ τ in t..s,
          b (glueTrajectory t y₁ y₂ τ) (glueControl t v w τ)) =
          ∫ τ in (0 : ℝ)..(s - t), b (y₂ τ) (w τ) := by
        rw [intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall fun τ hτ => hcongr_gt s hst.le hτ)]
        simpa [sub_self] using intervalIntegral.integral_comp_sub_right
          (fun τ => b (y₂ τ) (w τ)) (a := t) (b := s) t
      rw [show glueTrajectory t y₁ y₂ s = y₂ (s - t) by simp [glueTrajectory, not_le.mpr hst]]
      rw [← hadj, h1_eq, h2_eq, ← add_assoc, ← hy₁.2.2 t ht, ← hy₂.2.2 (s - t) (by linarith)]
  exact ⟨hcont, hint, heq⟩

/-! ### Integrability and `C / λ` bound for the discounted cost -/

/-- For `λ > 0`, continuous bounded running cost `|f| ≤ C`, measurable control `v`, and continuous
trajectory `y` on `[0, ∞)`, `s ↦ e^{-λs} f(y(s), v(s))` is integrable on `[0, ∞)`. -/
theorem integrableOn_discountedCost {n : ℕ} {V : Type*}
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    {v : ℝ → V} (hv : Measurable v)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy_cont : ContinuousOn y (Set.Ici 0)) :
    IntegrableOn (fun s => Real.exp (-lam * s) * f (y s) (v s)) (Set.Ici (0 : ℝ)) := by
  have hy_aem : AEMeasurable y (volume.restrict (Set.Ici (0 : ℝ))) :=
    (hy_cont.aestronglyMeasurable measurableSet_Ici).aemeasurable
  have hv_aem : AEMeasurable v (volume.restrict (Set.Ici (0 : ℝ))) := hv.aemeasurable
  have hf_asm : AEStronglyMeasurable (fun s => f (y s) (v s))
      (volume.restrict (Set.Ici (0 : ℝ))) :=
    (hf_cont.measurable.comp_aemeasurable (hy_aem.prodMk hv_aem)).aestronglyMeasurable
  have hexp_asm : AEStronglyMeasurable (fun s : ℝ => Real.exp (-lam * s))
      (volume.restrict (Set.Ici (0 : ℝ))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hprod_asm : AEStronglyMeasurable (fun s => Real.exp (-lam * s) * f (y s) (v s))
      (volume.restrict (Set.Ici (0 : ℝ))) := hexp_asm.mul hf_asm
  have hdom : IntegrableOn (fun s : ℝ => C * Real.exp (-lam * s)) (Set.Ici (0 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul C
  refine hdom.mono' hprod_asm (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hf_bound (y s) (v s)) (Real.exp_pos _).le

/-- The discounted cost is bounded in absolute value by `C / λ`. -/
theorem abs_discountedCost_le {n : ℕ} {V : Type*}
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    {v : ℝ → V} (hv : Measurable v)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy_cont : ContinuousOn y (Set.Ici 0)) :
    |discountedCost lam f y v| ≤ C / lam := by
  have hint : IntegrableOn (fun s => Real.exp (-lam * s) * f (y s) (v s)) (Set.Ici (0 : ℝ)) :=
    integrableOn_discountedCost hlam hf_cont hf_bound hv hy_cont
  have hdom : IntegrableOn (fun s : ℝ => C * Real.exp (-lam * s)) (Set.Ici (0 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul C
  have hnorm : ‖discountedCost lam f y v‖ ≤
      ∫ s in Set.Ici (0 : ℝ), ‖Real.exp (-lam * s) * f (y s) (v s)‖ :=
    norm_integral_le_integral_norm _
  have hmono : (∫ s in Set.Ici (0 : ℝ), ‖Real.exp (-lam * s) * f (y s) (v s)‖) ≤
      ∫ s in Set.Ici (0 : ℝ), C * Real.exp (-lam * s) := by
    refine setIntegral_mono_on hint.norm hdom measurableSet_Ici fun s _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_bound (y s) (v s)) (Real.exp_pos _).le
  have hexp_int : (∫ s in Set.Ici (0 : ℝ), C * Real.exp (-lam * s)) = C / lam := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
    simp [div_eq_mul_inv]
  rw [Real.norm_eq_abs] at hnorm
  linarith

/-! ### Boundedness of the discounted value function (Theorem 2.9, first claim) -/

/-- The admissible discounted-cost set is bounded below by `-C / λ`, so `discountedValue` is a
genuine infimum rather than a junk value. -/
theorem discountedValue_bddBelow {n : ℕ} {V : Type*}
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
      Measurable v ∧ IsControlledTrajectory b x v y ∧ r = discountedCost lam f y v} := by
  refine ⟨-(C / lam), ?_⟩
  rintro r ⟨v, y, hv, hy, rfl⟩
  exact (abs_le.mp (abs_discountedCost_le hlam hf_cont hf_bound hv hy.1)).1

/-- **Uniform bound on the discounted value function** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, Theorem 2.9, first claim, `chapter2-HJ.tex`, lines 322–325):
under `[Nonempty V]` and trajectory existence `hex`, `|u(x)| ≤ C / λ` for all `x ∈ ℝⁿ`. -/
theorem abs_discountedValue_le {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y)
    (x : EuclideanSpace ℝ (Fin n)) :
    |discountedValue b lam f x| ≤ C / lam := by
  obtain ⟨a₀⟩ := ‹Nonempty V›
  obtain ⟨y₀, hy₀⟩ := hex x (fun _ => a₀) measurable_const
  have hne : {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
      Measurable v ∧ IsControlledTrajectory b x v y ∧ r = discountedCost lam f y v}.Nonempty :=
    ⟨discountedCost lam f y₀ (fun _ => a₀), fun _ => a₀, y₀, measurable_const, hy₀, rfl⟩
  have hbdd := discountedValue_bddBelow (b := b) hlam hf_cont hf_bound x
  rw [abs_le]
  constructor
  · exact le_csInf hne fun r ⟨v, y, hv, hy, hr⟩ => hr ▸
      (abs_le.mp (abs_discountedCost_le hlam hf_cont hf_bound hv hy.1)).1
  · exact le_trans (csInf_le hbdd ⟨fun _ => a₀, y₀, measurable_const, hy₀, rfl⟩)
      (abs_le.mp (abs_discountedCost_le hlam hf_cont hf_bound measurable_const hy₀.1)).2

/-! ### Helper: splitting `discountedCost` at `t ≥ 0` -/

private theorem discountedCost_split {n : ℕ} {V : Type*}
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    {v : ℝ → V} (hv : Measurable v)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy_cont : ContinuousOn y (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    discountedCost lam f y v =
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
        Real.exp (-lam * t) * discountedCost lam f (fun s => y (s + t)) (fun s => v (s + t)) := by
  let g : ℝ → ℝ := fun s => Real.exp (-lam * s) * f (y s) (v s)
  have hg_int : IntegrableOn g (Set.Ici (0 : ℝ)) :=
    integrableOn_discountedCost hlam hf_cont hf_bound hv hy_cont
  have hg_Ioi : IntegrableOn g (Set.Ioi (0 : ℝ)) := hg_int.mono_set Set.Ioi_subset_Ici_self
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi ht).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioi t) := Set.Ioc_disjoint_Ioi_same
  have hg_Ioc : IntegrableOn g (Set.Ioc (0 : ℝ) t) :=
    hg_Ioi.mono_set (Set.Ioc_subset_Ioi_self)
  have hg_Ioi_t : IntegrableOn g (Set.Ioi t) :=
    hg_Ioi.mono_set (Set.Ioi_subset_Ioi ht)
  have h1 : discountedCost lam f y v = (∫ s in Set.Ioc (0 : ℝ) t, g s) + ∫ s in Set.Ioi t, g s := by
    dsimp only [discountedCost]
    rw [integral_Ici_eq_integral_Ioi, hsplit_set,
      setIntegral_union hdisj measurableSet_Ioi hg_Ioc hg_Ioi_t]
  have h2 : (∫ s in Set.Ioc (0 : ℝ) t, g s) = ∫ s in (0 : ℝ)..t, g s :=
    (intervalIntegral.integral_of_le ht).symm
  have h3 : (∫ s in Set.Ioi t, g s) =
      Real.exp (-lam * t) * discountedCost lam f (fun s => y (s + t)) (fun s => v (s + t)) := by
    have hshift : (∫ s in Set.Ioi t, g s) = ∫ s in Set.Ioi (0 : ℝ), g (s + t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      rw [← MeasureTheory.integral_add_right_eq_self (Set.indicator (Set.Ioi t) g) t]
      congr 1
      ext s
      by_cases hs : 0 < s
      · have hst : t < s + t := by linarith
        simp [Set.indicator_of_mem, hs, hst]
      · have hst : ¬ t < s + t := by linarith
        simp [Set.indicator_of_notMem, hs, hst]
    rw [hshift]
    dsimp only [discountedCost]
    rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    congr 1
    ext s
    dsimp only [g]
    rw [show -lam * (s + t) = -lam * t + -lam * s by ring, Real.exp_add, mul_assoc]
  rw [h1, h2, h3]

/-! ### Dynamic Programming Principle (Theorem 2.6) -/

/-- **Dynamic Programming Principle (DPP)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines 230–301):

Under `[Nonempty V]`, `λ > 0`, continuous bounded running cost `|f| ≤ C`, and
trajectory existence `hex`, for every `x ∈ ℝⁿ` and `t ≥ 0` (in particular `t > 0`),
`u(x) = inf_{(v, y)} (∫₀ᵗ e^{-λs} f(y(s), v(s)) ds + e^{-λt} u(y(t)))`. -/
theorem discountedValue_dpp {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    discountedValue b lam f x =
      sInf {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v ∧ IsControlledTrajectory b x v y ∧
        r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            Real.exp (-lam * t) * discountedValue b lam f (y t)} := by
  let S_lhs : Set ℝ := {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
    Measurable v ∧ IsControlledTrajectory b x v y ∧ r = discountedCost lam f y v}
  let S_rhs : Set ℝ := {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
    Measurable v ∧ IsControlledTrajectory b x v y ∧
    r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
        Real.exp (-lam * t) * discountedValue b lam f (y t)}
  obtain ⟨a₀⟩ := ‹Nonempty V›
  obtain ⟨y₀, hy₀⟩ := hex x (fun _ => a₀) measurable_const
  have hne_lhs : S_lhs.Nonempty := ⟨discountedCost lam f y₀ (fun _ => a₀),
    fun _ => a₀, y₀, measurable_const, hy₀, rfl⟩
  have hne_rhs : S_rhs.Nonempty := ⟨_, fun _ => a₀, y₀, measurable_const, hy₀, rfl⟩
  have hbdd_lhs : BddBelow S_lhs := discountedValue_bddBelow (b := b) hlam hf_cont hf_bound x
  have hbdd_rhs : BddBelow S_rhs := by
    refine ⟨-(C * t + Real.exp (-lam * t) * (C / lam)), ?_⟩
    rintro r ⟨v, y, hv, hy, rfl⟩
    have h1 : -(C * t) ≤ ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s) := by
      have hnorm : ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)‖ ≤ C * t := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
          (f := fun s => Real.exp (-lam * s) * f (y s) (v s)) (a := 0) (b := t)
          fun s hs => by
            rw [Set.uIoc_of_le ht] at hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp_le : Real.exp (-lam * s) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
            nlinarith [hf_bound (y s) (v s), Real.exp_pos (-lam * s), abs_nonneg (f (y s) (v s))]
        simpa [sub_zero, abs_of_nonneg ht] using hbd
      rw [Real.norm_eq_abs] at hnorm
      exact (abs_le.mp hnorm).1
    have h2 : -(C / lam) ≤ discountedValue b lam f (y t) :=
      (abs_le.mp (abs_discountedValue_le hlam hf_cont hf_bound hex (y t))).1
    have h3 : Real.exp (-lam * t) * (-(C / lam)) ≤
        Real.exp (-lam * t) * discountedValue b lam f (y t) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    linarith
  apply le_antisymm
  · -- Direction 2 (Tran lines 256–300): LHS ≤ RHS (i.e. u(x) ≤ sInf S_rhs)
    -- Show u(x) - e^{-λt} * ε ≤ sInf S_rhs for every ε > 0
    have hle_eps : ∀ ε > 0, sInf S_lhs - Real.exp (-lam * t) * ε ≤ sInf S_rhs := by
      intro ε hε
      refine le_csInf hne_rhs ?_
      rintro _ ⟨v, y, hv, hy, rfl⟩
      -- Pick admissible (w, y₂) from y t with J(y t, w) < u(y t) + ε
      obtain ⟨y₂_0, hy₂_0⟩ := hex (y t) (fun _ => a₀) measurable_const
      have hne_yt : {r : ℝ | ∃ (w : ℝ → V) (y₂ : ℝ → EuclideanSpace ℝ (Fin n)),
          Measurable w ∧ IsControlledTrajectory b (y t) w y₂ ∧
          r = discountedCost lam f y₂ w}.Nonempty :=
        ⟨_, fun _ => a₀, y₂_0, measurable_const, hy₂_0, rfl⟩
      have hlt_inf : discountedValue b lam f (y t) < discountedValue b lam f (y t) + ε := by
        linarith
      obtain ⟨r₂, ⟨w, y₂, hw, hy₂, rfl⟩, hr₂_lt⟩ := exists_lt_of_csInf_lt hne_yt hlt_inf
      -- Glue (v, y) and (w, y₂) at time t
      let vstar := glueControl t v w
      let ystar := glueTrajectory t y y₂
      have hvstar : Measurable vstar := measurable_glueControl t hv hw
      have hystar : IsControlledTrajectory b x vstar ystar :=
        isControlledTrajectory_glue ht hy hy₂
      have hu_le : sInf S_lhs ≤ discountedCost lam f ystar vstar :=
        csInf_le hbdd_lhs ⟨vstar, ystar, hvstar, hystar, rfl⟩
      -- Split discountedCost of (ystar, vstar) at t
      have hsplit := discountedCost_split hlam hf_cont hf_bound hvstar hystar.1 ht
      have hpart1 : (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (ystar s) (vstar s)) =
          ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
        rw [Set.uIoc_of_le ht] at hs
        simp [ystar, vstar, glueTrajectory, glueControl, hs.2]
      have hpart2 : discountedCost lam f (fun s => ystar (s + t)) (fun s => vstar (s + t)) =
          discountedCost lam f y₂ w := by
        dsimp only [discountedCost]
        rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hnotle : ¬ s + t ≤ t := by linarith [Set.mem_Ioi.mp hs]
        simp [ystar, vstar, glueTrajectory, glueControl, hnotle]
      rw [hpart1, hpart2] at hsplit
      have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
      nlinarith
    -- Let ε → 0⁺
    by_contra hnotle
    push Not at hnotle
    change sInf S_rhs < sInf S_lhs at hnotle
    let ε := (sInf S_lhs - sInf S_rhs) / (2 * Real.exp (-lam * t))
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hnotle) (mul_pos two_pos (Real.exp_pos _))
    have h := hle_eps ε hε_pos
    have hsimp : Real.exp (-lam * t) * ε = (sInf S_lhs - sInf S_rhs) / 2 := by
      dsimp only [ε]; field_simp [(Real.exp_pos (-lam * t)).ne']
    linarith
  · -- Direction 1 (Tran lines 231–251): RHS ≤ LHS (i.e. sInf S_rhs ≤ u(x))
    refine le_csInf hne_lhs ?_
    rintro _ ⟨v, y, hv, hy, rfl⟩
    have hv_shift : Measurable (fun s => v (s + t)) :=
      hv.comp (measurable_id.add measurable_const)
    have hy_shift : IsControlledTrajectory b (y t) (fun s => v (s + t)) (fun s => y (s + t)) :=
      isControlledTrajectory_shift hy ht
    have hbdd_yt := discountedValue_bddBelow (b := b) hlam hf_cont hf_bound (y t)
    have hu_yt_le : discountedValue b lam f (y t) ≤
        discountedCost lam f (fun s => y (s + t)) (fun s => v (s + t)) :=
      csInf_le hbdd_yt ⟨fun s => v (s + t), fun s => y (s + t), hv_shift, hy_shift, rfl⟩
    have hsplit := discountedCost_split hlam hf_cont hf_bound hv hy.1 ht
    have hrhs_le : sInf S_rhs ≤
        (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
          Real.exp (-lam * t) * discountedValue b lam f (y t) :=
      csInf_le hbdd_rhs ⟨v, y, hv, hy, rfl⟩
    have hexp_nn : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
    nlinarith

/-! ### The book's forms, under the standing assumptions of Section 2.1 -/

/-- Existence of a trajectory of the controlled ODE of Tran, Section 2.1 (`chapter2-HJ.tex`,
lines 44–73), as an `IsControlledTrajectory`: if `V` is a compact metric space, `b` is continuous,
bounded by `C` and `L`-Lipschitz in the space variable, then every measurable control `v` has a
trajectory from every `x`. It is `controlledODE_exists` with the constant `max C L`. -/
theorem isControlledTrajectory_exists {n : ℕ} {V : Type*}
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C L : ℝ}
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ L * ‖z₁ - z₂‖)
    (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V) (hv : Measurable v) :
    ∃ y, IsControlledTrajectory b x v y := by
  have hM_bound : ∀ z a, ‖b z a‖ ≤ max C L := fun z a => (hb_bound z a).trans (le_max_left _ _)
  have hM_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ max C L * ‖z₁ - z₂‖ := fun z₁ z₂ a =>
    (hb_lip z₁ z₂ a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨y, hy_cont, hy_eq⟩ := controlledODE_exists hb_cont hM_bound hM_lip hv x
  exact ⟨y, hy_cont,
    fun t ht => intervalIntegrable_controlled_rhs hb_cont hM_bound hv hy_cont ht, hy_eq⟩

/-- **Uniform bound on the discounted value function**, in the book's form (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Theorem 2.9, first claim, `chapter2-HJ.tex`, lines 322–325,
under the assumptions of lines 51–64 and 117–124): if `V` is a nonempty compact metric space, `b` is
continuous, bounded by `C` and `C`-Lipschitz in `x`, and `f` is continuous and bounded by `C`, then
`|u(x)| ≤ C / λ` for all `x ∈ ℝⁿ`. The book also assumes `f` Lipschitz, which is not needed. -/
theorem abs_discountedValue_le_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    |discountedValue b lam f x| ≤ C / lam :=
  abs_discountedValue_le hlam hf_cont hf_bound
    (fun x v hv => isControlledTrajectory_exists hb_cont hb_bound hb_lip x v hv) x

/-- **Dynamic Programming Principle (DPP)**, in the book's form (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines
230–301, under the assumptions of lines 51–64 and 117–124): if `V` is a nonempty compact metric
space, `b` is continuous, bounded by `C` and `C`-Lipschitz in `x`, `f` is continuous and bounded
by `C`, and `λ > 0`, then for every `x ∈ ℝⁿ` and `t ≥ 0` (in particular `t > 0`),
`u(x) = inf_{(v, y)} (∫₀ᵗ e^{-λs} f(y(s), v(s)) ds + e^{-λt} u(y(t)))`. The book also assumes `f`
Lipschitz, which is not needed. -/
theorem discountedValue_dpp_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    discountedValue b lam f x =
      sInf {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v ∧ IsControlledTrajectory b x v y ∧
        r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            Real.exp (-lam * t) * discountedValue b lam f (y t)} :=
  discountedValue_dpp hlam hf_cont hf_bound
    (fun x v hv => isControlledTrajectory_exists hb_cont hb_bound hb_lip x v hv) x ht

end PDEBase.Control
