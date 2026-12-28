/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.DiscountedValue
import AnalysisBase.TimeSpaces.CauchyLipschitz

/-!
# Hölder and Lipschitz Regularity of the Discounted Value Function

This file formalizes Theorem 2.9 (`Regularity of the value function based on DPP`,
`chapter2-HJ.tex`, lines 322–333) and its proof (`appendix-HJ-problems.tex`, Exercise
`regularity_using_DPP`, lines 330–467) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*.

The uniform bound `|u(x)| ≤ C / λ` (Theorem 2.9, first claim) is already proved in
`PDEBase.Control.DiscountedValue` (`abs_discountedValue_le`). Here we prove:
* `controlledODE_gronwall_initial_of_lip`: the sharper Grönwall trajectory estimate
  `‖yx t - yz t‖ ≤ exp (lam₀ * t) * ‖x - z‖` using only the uniform spatial Lipschitz constant
  `lam₀` of `b`.
* `discountedValue_lipschitz_of_gt`: Theorem 2.9(a), `u` is `C / (λ - λ₀)`-Lipschitz when
  `λ > λ₀`.
* `discountedValue_holder_of_eq`: Theorem 2.9(b), `u` is `α`-Hölder for every `0 < α < 1` when
  `λ = λ₀ > 0`.
* `discountedValue_holder_of_lt`: Theorem 2.9(c), `u` is `(λ / λ₀)`-Hölder when `0 < λ < λ₀`.
* `discountedValue_uniformContinuous`: `u` is uniformly continuous in all cases (`λ > 0`).

These take trajectory existence as a hypothesis `hex`. The forms with suffix `_of_compact` are the
book's: they assume instead that `V` is compact and `b` continuous and bounded by `C`, the standing
assumptions of Section 2.1 (`chapter2-HJ.tex`, lines 51–64), and discharge `hex` with
`isControlledTrajectory_exists`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal

noncomputable section

namespace PDEBase.Control

/-! ### Sharper Grönwall trajectory estimate with `λ₀` -/

/-- **Sharper Grönwall trajectory estimate** (Tran, `appendix-HJ-problems.tex`, lines 331–354):
for any two controlled trajectories `yx`, `yz` with the same control `v` starting at `x`, `z`,
where `b` is `lam₀`-Lipschitz in space uniformly in the control (`lam₀ ≥ 0`), we have
`‖yx t - yz t‖ ≤ Real.exp (lam₀ * t) * ‖x - z‖` for all `t ≥ 0`. -/
theorem controlledODE_gronwall_initial_of_lip {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {lam₀ : ℝ}
    (hlam₀ : 0 ≤ lam₀)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {v : ℝ → V} {x z : EuclideanSpace ℝ (Fin n)}
    {yx yz : ℝ → EuclideanSpace ℝ (Fin n)}
    (hyx : IsControlledTrajectory b x v yx)
    (hyz : IsControlledTrajectory b z v yz)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖yx t - yz t‖ ≤ Real.exp (lam₀ * t) * ‖x - z‖ := by
  let φ : ℝ → ℝ := fun s => ‖yx s - yz s‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    ((hyx.1.mono Set.Icc_subset_Ici_self).sub (hyz.1.mono Set.Icc_subset_Ici_self)).norm
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) t, φ r ≤ ‖x - z‖ + lam₀ * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hdiff : yx r - yz r =
        (x - z) + ∫ s in (0 : ℝ)..r, (b (yx s) (v s) - b (yz s) (v s)) := by
      rw [hyx.2.2 r hr.1, hyz.2.2 r hr.1,
        intervalIntegral.integral_sub (hyx.2.1 r hr.1) (hyz.2.1 r hr.1)]
      abel
    have hnorm_le : φ r ≤
        ‖x - z‖ + ∫ s in (0 : ℝ)..r, ‖b (yx s) (v s) - b (yz s) (v s)‖ := by
      dsimp only [φ]
      rw [hdiff]
      exact (norm_add_le _ _).trans
        (add_le_add_right (intervalIntegral.norm_integral_le_integral_norm hr.1) _)
    have hint_diff : IntervalIntegrable (fun s => ‖b (yx s) (v s) - b (yz s) (v s)‖)
        MeasureTheory.volume 0 r :=
      ((hyx.2.1 r hr.1).sub (hyz.2.1 r hr.1)).norm
    have hint_φ : IntervalIntegrable (fun s => lam₀ * φ s) MeasureTheory.volume 0 r :=
      ((hφ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hr)).intervalIntegrable).const_mul lam₀
    have hmono : (∫ s in (0 : ℝ)..r, ‖b (yx s) (v s) - b (yz s) (v s)‖) ≤
        ∫ s in (0 : ℝ)..r, lam₀ * φ s :=
      intervalIntegral.integral_mono_on hr.1 hint_diff hint_φ fun s _ =>
        hb_lip (yx s) (yz s) (v s)
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  have hres := AnalysisBase.TimeSpaces.gronwall_integral_le hlam₀ hφ_cont hgron t ⟨ht, le_rfl⟩
  simpa [φ, mul_comm] using hres

/-! ### Helper lemmas for DPP comparison and Hölder bounds -/

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r f := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

private lemma intervalIntegrable_discounted_running {n : ℕ} {V : Type*}
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    {v : ℝ → V} (hv : Measurable v)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy_cont : ContinuousOn y (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => Real.exp (-lam * s) * f (y s) (v s)) volume 0 t := by
  have hint := integrableOn_discountedCost hlam hf_cont hf_bound hv hy_cont
  refine ⟨hint.mono_set (fun s hs => le_of_lt hs.1), ?_⟩
  rw [Set.Ioc_eq_empty (not_lt.mpr ht)]
  exact integrableOn_empty

private lemma dpp_rhs_diff_le {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlam₀ : 0 ≤ lam₀)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y)
    {x z : EuclideanSpace ℝ (Fin n)} {v : ℝ → V} (hv : Measurable v)
    {yx yz : ℝ → EuclideanSpace ℝ (Fin n)}
    (hyx : IsControlledTrajectory b x v yx) (hyz : IsControlledTrajectory b z v yz)
    {t : ℝ} (ht : 0 ≤ t) :
    ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yx s) (v s)) +
        Real.exp (-lam * t) * discountedValue b lam f (yx t)) -
      ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yz s) (v s)) +
        Real.exp (-lam * t) * discountedValue b lam f (yz t)) ≤
      C * ‖x - z‖ * (∫ s in (0 : ℝ)..t, Real.exp ((lam₀ - lam) * s)) +
        (2 * C / lam) * Real.exp (-lam * t) := by
  have hix := intervalIntegrable_discounted_running hlam hf_cont hf_bound hv hyx.1 ht
  have hiz := intervalIntegrable_discounted_running hlam hf_cont hf_bound hv hyz.1 ht
  have hsub_int : (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yx s) (v s)) -
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yz s) (v s)) =
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * (f (yx s) (v s) - f (yz s) (v s)) := by
    rw [← intervalIntegral.integral_sub hix hiz]
    congr 1; ext s; ring
  have hdiff_int : IntervalIntegrable
      (fun s => Real.exp (-lam * s) * (f (yx s) (v s) - f (yz s) (v s))) volume 0 t := by
    have heq : (fun s => Real.exp (-lam * s) * (f (yx s) (v s) - f (yz s) (v s))) =
        fun s => Real.exp (-lam * s) * f (yx s) (v s) - Real.exp (-lam * s) * f (yz s) (v s) := by
      ext s; ring
    rw [heq]
    exact hix.sub hiz
  have hexp_int : IntervalIntegrable
      (fun s => C * ‖x - z‖ * Real.exp ((lam₀ - lam) * s)) volume 0 t :=
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).intervalIntegrable 0 t).const_mul (C * ‖x - z‖)
  have hpart1 : (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yx s) (v s)) -
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yz s) (v s)) ≤
      C * ‖x - z‖ * (∫ s in (0 : ℝ)..t, Real.exp ((lam₀ - lam) * s)) := by
    rw [hsub_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht hdiff_int hexp_int fun s hs => ?_
    have hgron := controlledODE_gronwall_initial_of_lip hlam₀ hb_lip hyx hyz hs.1
    have hfl := (abs_le.mp (hf_lip (yx s) (yz s) (v s))).2
    have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hf_bound x (v 0))
    have h1 : f (yx s) (v s) - f (yz s) (v s) ≤ C * (Real.exp (lam₀ * s) * ‖x - z‖) :=
      hfl.trans (mul_le_mul_of_nonneg_left hgron hC_nn)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * s)).le
    have hexp_eq : Real.exp (-lam * s) * (C * (Real.exp (lam₀ * s) * ‖x - z‖)) =
        C * ‖x - z‖ * Real.exp ((lam₀ - lam) * s) := by
      have : Real.exp (-lam * s) * Real.exp (lam₀ * s) = Real.exp ((lam₀ - lam) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-lam * s) * (C * (Real.exp (lam₀ * s) * ‖x - z‖))
            = C * ‖x - z‖ * (Real.exp (-lam * s) * Real.exp (lam₀ * s)) := by ring
        _ = C * ‖x - z‖ * Real.exp ((lam₀ - lam) * s) := by rw [this]
    linarith
  have hpart2 : Real.exp (-lam * t) * discountedValue b lam f (yx t) -
      Real.exp (-lam * t) * discountedValue b lam f (yz t) ≤
      (2 * C / lam) * Real.exp (-lam * t) := by
    have hux := (abs_le.mp (abs_discountedValue_le hlam hf_cont hf_bound hex (yx t))).2
    have huz := (abs_le.mp (abs_discountedValue_le hlam hf_cont hf_bound hex (yz t))).1
    have hdiff_u :
        discountedValue b lam f (yx t) - discountedValue b lam f (yz t) ≤ 2 * C / lam := by
      linarith [show 2 * C / lam = C / lam + C / lam by ring]
    have hmul := mul_le_mul_of_nonneg_left hdiff_u (Real.exp_pos (-lam * t)).le
    linarith
  linarith

private lemma discountedValue_sub_le_of_dpp_bound {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y)
    {x z : EuclideanSpace ℝ (Fin n)} {t B : ℝ} (ht : 0 ≤ t)
    (hB : ∀ (v : ℝ → V) (yx yz : ℝ → EuclideanSpace ℝ (Fin n)),
      Measurable v → IsControlledTrajectory b x v yx → IsControlledTrajectory b z v yz →
      ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yx s) (v s)) +
          Real.exp (-lam * t) * discountedValue b lam f (yx t)) -
        ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yz s) (v s)) +
          Real.exp (-lam * t) * discountedValue b lam f (yz t)) ≤ B) :
    discountedValue b lam f x - discountedValue b lam f z ≤ B := by
  rw [discountedValue_dpp hlam hf_cont hf_bound hex z ht]
  have hle : discountedValue b lam f x - B ≤
      sInf {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v ∧ IsControlledTrajectory b z v y ∧
        r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            Real.exp (-lam * t) * discountedValue b lam f (y t)} := by
    obtain ⟨a₀⟩ := ‹Nonempty V›
    obtain ⟨y₀, hy₀⟩ := hex z (fun _ => a₀) measurable_const
    have hne : {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v ∧ IsControlledTrajectory b z v y ∧
        r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            Real.exp (-lam * t) * discountedValue b lam f (y t)}.Nonempty :=
      ⟨_, fun _ => a₀, y₀, measurable_const, hy₀, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨v, yz, hv, hyz, rfl⟩
    obtain ⟨yx, hyx⟩ := hex x v hv
    have hux_le : discountedValue b lam f x ≤
        (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (yx s) (v s)) +
          Real.exp (-lam * t) * discountedValue b lam f (yx t) := by
      rw [discountedValue_dpp hlam hf_cont hf_bound hex x ht]
      have hbdd : BddBelow {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
          Measurable v ∧ IsControlledTrajectory b x v y ∧
          r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
              Real.exp (-lam * t) * discountedValue b lam f (y t)} := by
        refine ⟨-(C * t + Real.exp (-lam * t) * (C / lam)), ?_⟩
        rintro _ ⟨v', y', hv', hy', rfl⟩
        have h1 : -(C * t) ≤ ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y' s) (v' s) := by
          have hnorm : ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y' s) (v' s)‖ ≤ C * t := by
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
              (f := fun s => Real.exp (-lam * s) * f (y' s) (v' s)) (a := 0) (b := t)
              fun s hs => by
                rw [Set.uIoc_of_le ht] at hs
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                have hexp_le : Real.exp (-lam * s) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
                nlinarith [hf_bound (y' s) (v' s), Real.exp_pos (-lam * s),
                  abs_nonneg (f (y' s) (v' s))]
            simpa [sub_zero, abs_of_nonneg ht] using hbd
          rw [Real.norm_eq_abs] at hnorm
          exact (abs_le.mp hnorm).1
        have h2 : -(C / lam) ≤ discountedValue b lam f (y' t) :=
          (abs_le.mp (abs_discountedValue_le hlam hf_cont hf_bound hex (y' t))).1
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-lam * t)).le
        linarith
      exact csInf_le hbdd ⟨v, yx, hv, hyx, rfl⟩
    have hstep := hB v yx yz hv hyx hyz
    linarith
  linarith

/-! ### Theorem 2.9(a): Lipschitz regularity when `λ > λ₀` -/

/-- **Theorem 2.9(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 322–328; proof `appendix-HJ-problems.tex`, lines 356–375):
when `λ > λ₀ ≥ 0`, `discountedValue b lam f` is globally Lipschitz with constant
`C / (λ - λ₀)`. -/
theorem discountedValue_lipschitz_of_gt {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam) (hC : 0 ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y) :
    LipschitzWith ⟨C / (lam - lam₀), div_nonneg hC (sub_nonneg.mpr hlam.le)⟩
      (discountedValue b lam f) := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam
  have hsub_pos : 0 < lam - lam₀ := sub_pos.mpr hlam
  have honesided : ∀ x z : EuclideanSpace ℝ (Fin n),
      discountedValue b lam f x - discountedValue b lam f z ≤ (C / (lam - lam₀)) * ‖x - z‖ := by
    intro x z
    obtain ⟨a₀⟩ := ‹Nonempty V›
    obtain ⟨y₀, hy₀⟩ := hex z (fun _ => a₀) measurable_const
    have hne_z : {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v ∧ IsControlledTrajectory b z v y ∧ r = discountedCost lam f y v}.Nonempty :=
      ⟨_, fun _ => a₀, y₀, measurable_const, hy₀, rfl⟩
    have hle : discountedValue b lam f x - (C / (lam - lam₀)) * ‖x - z‖ ≤
        discountedValue b lam f z := by
      refine le_csInf hne_z ?_
      rintro _ ⟨v, yz, hv, hyz, rfl⟩
      obtain ⟨yx, hyx⟩ := hex x v hv
      have hux_le : discountedValue b lam f x ≤ discountedCost lam f yx v :=
        csInf_le (discountedValue_bddBelow (b := b) hlam_pos hf_cont hf_bound x)
          ⟨v, yx, hv, hyx, rfl⟩
      have hix := integrableOn_discountedCost hlam_pos hf_cont hf_bound hv hyx.1
      have hiz := integrableOn_discountedCost hlam_pos hf_cont hf_bound hv hyz.1
      have hcost_diff : discountedCost lam f yx v - discountedCost lam f yz v ≤
          (C / (lam - lam₀)) * ‖x - z‖ := by
        unfold discountedCost
        rw [← integral_sub hix hiz]
        have hdom : IntegrableOn (fun s : ℝ => (C * ‖x - z‖) * Real.exp (-(lam - lam₀) * s))
            (Set.Ici (0 : ℝ)) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsub_pos) 0).const_mul (C * ‖x - z‖)
        have hmono : (∫ s in Set.Ici (0 : ℝ),
            (Real.exp (-lam * s) * f (yx s) (v s) - Real.exp (-lam * s) * f (yz s) (v s))) ≤
            ∫ s in Set.Ici (0 : ℝ), (C * ‖x - z‖) * Real.exp (-(lam - lam₀) * s) := by
          refine setIntegral_mono_on (hix.sub hiz) hdom measurableSet_Ici fun s hs => ?_
          have hgron := controlledODE_gronwall_initial_of_lip hlam₀ hb_lip hyx hyz
            (Set.mem_Ici.mp hs)
          have hfl := (abs_le.mp (hf_lip (yx s) (yz s) (v s))).2
          have h1 : f (yx s) (v s) - f (yz s) (v s) ≤ C * (Real.exp (lam₀ * s) * ‖x - z‖) :=
            hfl.trans (mul_le_mul_of_nonneg_left hgron hC)
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * s)).le
          have hexp : Real.exp (-lam * s) * Real.exp (lam₀ * s) = Real.exp (-(lam - lam₀) * s) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 : Real.exp (-lam * s) * (C * (Real.exp (lam₀ * s) * ‖x - z‖)) =
              C * ‖x - z‖ * Real.exp (-(lam - lam₀) * s) := by
            calc Real.exp (-lam * s) * (C * (Real.exp (lam₀ * s) * ‖x - z‖))
                  = C * ‖x - z‖ * (Real.exp (-lam * s) * Real.exp (lam₀ * s)) := by ring
              _ = C * ‖x - z‖ * Real.exp (-(lam - lam₀) * s) := by rw [hexp]
          linarith
        have hval : (∫ s in Set.Ici (0 : ℝ), (C * ‖x - z‖) * Real.exp (-(lam - lam₀) * s)) =
            (C / (lam - lam₀)) * ‖x - z‖ := by
          rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
            integral_exp_mul_Ioi (neg_lt_zero.mpr hsub_pos) 0]
          simp only [mul_zero, Real.exp_zero, div_neg]
          have hne : lam - lam₀ ≠ 0 := hsub_pos.ne'
          field_simp [hne]
        linarith
      linarith
    linarith
  refine LipschitzWith.of_dist_le_mul fun x z => ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |discountedValue b lam f x - discountedValue b lam f z| ≤ (C / (lam - lam₀)) * ‖x - z‖
  rw [abs_le]
  refine ⟨?_, honesided x z⟩
  have h := honesided z x
  rw [norm_sub_rev] at h
  linarith

/-! ### Theorem 2.9(b): Hölder regularity for every `α ∈ (0, 1)` when `λ = λ₀` -/

/-- **Theorem 2.9(b)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 322–329; proof `appendix-HJ-problems.tex`, lines 377–435):
when `λ = λ₀ > 0`, `discountedValue b lam₀ f` is globally `α`-Hölder continuous for every
`0 < α < 1`, with constant `(2 * C / λ₀) * (1 + 1 / (1 - α))`. -/
theorem discountedValue_holder_of_eq {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam₀ C : ℝ} (hlam₀ : 0 < lam₀) (hC : 0 ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    HolderWith
      ⟨(2 * C / lam₀) * (1 + 1 / (1 - (α : ℝ))),
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC) hlam₀.le)
          (add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr hα1.le)))⟩
      α (discountedValue b lam₀ f) := by
  let K : ℝ := (2 * C / lam₀) * (1 + 1 / (1 - (α : ℝ)))
  have hβ_pos : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
  have h1_le_fac : 1 ≤ 1 + 1 / (1 - (α : ℝ)) := le_add_of_nonneg_right (by positivity)
  have honesided : ∀ x z : EuclideanSpace ℝ (Fin n),
      discountedValue b lam₀ f x - discountedValue b lam₀ f z ≤ K * ‖x - z‖ ^ (α : ℝ) := by
    intro x z
    by_cases hxz : ‖x - z‖ = 0
    · have heq : x = z := sub_eq_zero.mp (norm_eq_zero.mp hxz)
      subst heq
      simp only [sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero, le_refl]
    · have hdist_pos : 0 < ‖x - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxz)
      by_cases hlt1 : ‖x - z‖ < 1
      · -- Case 0 < ‖x - z‖ < 1: choose t = (1 / lam₀) * log (1 / ‖x - z‖) > 0
        let s : ℝ := ‖x - z‖
        let t : ℝ := (1 / lam₀) * Real.log (1 / s)
        have h1s_gt1 : 1 < 1 / s := (one_lt_div hdist_pos).mpr hlt1
        have hlog_pos : 0 < Real.log (1 / s) := Real.log_pos h1s_gt1
        have ht_pos : 0 < t := mul_pos (one_div_pos.mpr hlam₀) hlog_pos
        have hexp_t : Real.exp (-lam₀ * t) = s := by
          have harg : -lam₀ * t = Real.log s := by
            dsimp [t]
            rw [one_div s, Real.log_inv]
            field_simp [hlam₀.ne']
          rw [harg, Real.exp_log hdist_pos]
        -- Bound s * (log (1/s) + 1) ≤ (1 + 1/(1 - α)) * s^α
        have hlog_bound : s * (Real.log (1 / s) + 1) ≤ (1 + 1 / (1 - (α : ℝ))) * s ^ (α : ℝ) := by
          let β : ℝ := 1 - (α : ℝ)
          have hw_pos : 0 < (1 / s) ^ β := Real.rpow_pos_of_pos (one_div_pos.mpr hdist_pos) β
          have hlog_le : Real.log ((1 / s) ^ β) ≤ (1 / s) ^ β :=
            (Real.log_le_sub_one_of_pos hw_pos).trans (by linarith)
          rw [Real.log_rpow (one_div_pos.mpr hdist_pos)] at hlog_le
          have hlog_s : Real.log (1 / s) ≤ (1 / β) * (1 / s) ^ β := by
            rw [one_div_mul_eq_div, le_div_iff₀ hβ_pos]
            linarith
          have hs_rpow : s ^ β * (1 / s) ^ β = 1 := by
            rw [← Real.mul_rpow hdist_pos.le (one_div_pos.mpr hdist_pos).le,
              mul_one_div_cancel hdist_pos.ne', Real.one_rpow]
          have hsβ_le1 : s ^ β ≤ 1 := Real.rpow_le_one hdist_pos.le hlt1.le hβ_pos.le
          have hsplit : s = s ^ (α : ℝ) * s ^ β := by
            rw [← Real.rpow_add hdist_pos]
            simp [β, s]
          have hstep : s ^ β * (Real.log (1 / s) + 1) ≤ 1 + 1 / β := by
            have h1 := mul_le_mul_of_nonneg_left hlog_s (Real.rpow_pos_of_pos hdist_pos β).le
            have h2 : s ^ β * ((1 / β) * (1 / s) ^ β) = 1 / β := by
              calc s ^ β * ((1 / β) * (1 / s) ^ β) = (1 / β) * (s ^ β * (1 / s) ^ β) := by ring
                _ = 1 / β := by rw [hs_rpow, mul_one]
            linarith
          calc s * (Real.log (1 / s) + 1) = (s ^ (α : ℝ) * s ^ β) * (Real.log (1 / s) + 1) := by
                rw [← hsplit]
            _ = s ^ (α : ℝ) * (s ^ β * (Real.log (1 / s) + 1)) := by ring
            _ ≤ s ^ (α : ℝ) * (1 + 1 / β) :=
                mul_le_mul_of_nonneg_left hstep (Real.rpow_pos_of_pos hdist_pos _).le
            _ = (1 + 1 / β) * s ^ (α : ℝ) := mul_comm _ _
        refine discountedValue_sub_le_of_dpp_bound hlam₀ hf_cont hf_bound hex ht_pos.le
          fun v yx yz hv hyx hyz => ?_
        have hdpp := dpp_rhs_diff_le hlam₀ hlam₀.le hb_lip hf_cont hf_bound hf_lip hex hv hyx hyz
          ht_pos.le
        simp only [sub_self, zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul, mul_one] at hdpp
        have hstep1 : C * s * t + (2 * C / lam₀) * Real.exp (-lam₀ * t) ≤
            (2 * C / lam₀) * (s * (Real.log (1 / s) + 1)) := by
          rw [hexp_t]
          have hCt : C * s * t = (C / lam₀) * (s * Real.log (1 / s)) := by dsimp [t]; ring
          have hnn : 0 ≤ (C / lam₀) * (s * Real.log (1 / s)) := by positivity
          linarith [show (2 * C / lam₀) * (s * (Real.log (1 / s) + 1)) =
            2 * ((C / lam₀) * (s * Real.log (1 / s))) + (2 * C / lam₀) * s by ring]
        have hstep2 : (2 * C / lam₀) * (s * (Real.log (1 / s) + 1)) ≤ K * s ^ (α : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hlog_bound (by positivity : 0 ≤ 2 * C / lam₀)
          dsimp [K]
          linarith
        exact hdpp.trans (hstep1.trans hstep2)
      · -- Case ‖x - z‖ ≥ 1: use uniform bound |u| ≤ C / lam₀
        push Not at hlt1
        have hux := (abs_le.mp (abs_discountedValue_le hlam₀ hf_cont hf_bound hex x)).2
        have huz := (abs_le.mp (abs_discountedValue_le hlam₀ hf_cont hf_bound hex z)).1
        have h1_le_rpow : 1 ≤ ‖x - z‖ ^ (α : ℝ) := Real.one_le_rpow hlt1 hα0.le
        have h2C_le_K : 2 * C / lam₀ ≤ K := by
          dsimp [K]
          have h := mul_le_mul_of_nonneg_left h1_le_fac (by positivity : 0 ≤ 2 * C / lam₀)
          linarith
        have hK_nn : 0 ≤ K := by dsimp [K]; positivity
        have hK_le : 2 * C / lam₀ ≤ K * ‖x - z‖ ^ (α : ℝ) := by
          have h := mul_le_mul_of_nonneg_left h1_le_rpow hK_nn
          linarith
        linarith [show 2 * C / lam₀ = C / lam₀ + C / lam₀ by ring]
  refine holderWith_of_dist_le fun x z => ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |discountedValue b lam₀ f x - discountedValue b lam₀ f z| ≤ K * ‖x - z‖ ^ (α : ℝ)
  rw [abs_le]
  refine ⟨?_, honesided x z⟩
  have h := honesided z x
  rw [norm_sub_rev] at h
  linarith

/-! ### Theorem 2.9(c): Hölder regularity of exponent `λ / λ₀` when `0 < λ < λ₀` -/

/-- **Theorem 2.9(c)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 322–330; proof `appendix-HJ-problems.tex`, lines 437–463):
when `0 < λ < λ₀`, `discountedValue b lam f` is globally `(λ / λ₀)`-Hölder continuous with
constant `2 * C * (1 / (λ₀ - λ) + 1 / λ)`. -/
theorem discountedValue_holder_of_lt {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlt : lam < lam₀) (hC : 0 ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y) :
    HolderWith
      ⟨2 * C * (1 / (lam₀ - lam) + 1 / lam),
        mul_nonneg (mul_nonneg zero_le_two hC)
          (add_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hlt.le))
            (div_nonneg zero_le_one hlam.le))⟩
      ⟨lam / lam₀, div_nonneg hlam.le (hlam.trans hlt).le⟩
      (discountedValue b lam f) := by
  have hlam₀_pos : 0 < lam₀ := hlam.trans hlt
  have hdiff_pos : 0 < lam₀ - lam := sub_pos.mpr hlt
  let K : ℝ := 2 * C * (1 / (lam₀ - lam) + 1 / lam)
  let r : ℝ := lam / lam₀
  have hr_pos : 0 < r := div_pos hlam hlam₀_pos
  have honesided : ∀ x z : EuclideanSpace ℝ (Fin n),
      discountedValue b lam f x - discountedValue b lam f z ≤ K * ‖x - z‖ ^ r := by
    intro x z
    by_cases hxz : ‖x - z‖ = 0
    · have heq : x = z := sub_eq_zero.mp (norm_eq_zero.mp hxz)
      subst heq
      simp only [sub_self, norm_zero, Real.zero_rpow hr_pos.ne', mul_zero, le_refl]
    · have hdist_pos : 0 < ‖x - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxz)
      by_cases hlt2 : ‖x - z‖ < 2
      · -- Case 0 < ‖x - z‖ < 2: choose t = (1 / lam₀) * log (2 / ‖x - z‖) > 0
        let s : ℝ := ‖x - z‖
        let t : ℝ := (1 / lam₀) * Real.log (2 / s)
        have h2s_gt1 : 1 < 2 / s := (one_lt_div hdist_pos).mpr hlt2
        have ht_pos : 0 < t := mul_pos (one_div_pos.mpr hlam₀_pos) (Real.log_pos h2s_gt1)
        have hexp_neg : Real.exp (-lam * t) = (s / 2) ^ r := by
          have harg : -lam * t = r * Real.log (s / 2) := by
            dsimp [t, r]
            rw [show (2 : ℝ) / s = (s / 2)⁻¹ by field_simp [hdist_pos.ne'], Real.log_inv]
            field_simp [hlam₀_pos.ne']
          rw [harg, Real.rpow_def_of_pos (div_pos hdist_pos two_pos), mul_comm]
        have hexp_pos : Real.exp ((lam₀ - lam) * t) = (2 / s) ^ ((lam₀ - lam) / lam₀) := by
          have harg : (lam₀ - lam) * t = ((lam₀ - lam) / lam₀) * Real.log (2 / s) := by
            dsimp [t]; ring
          rw [harg, Real.rpow_def_of_pos (div_pos two_pos hdist_pos), mul_comm]
        have h2pow_le : (2 : ℝ) ^ ((lam₀ - lam) / lam₀) ≤ 2 := by
          have hle1 : (lam₀ - lam) / lam₀ ≤ 1 := (div_le_one hlam₀_pos).mpr (by linarith)
          calc (2 : ℝ) ^ ((lam₀ - lam) / lam₀) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
            _ = 2 := Real.rpow_one 2
        refine discountedValue_sub_le_of_dpp_bound hlam hf_cont hf_bound hex ht_pos.le
          fun v yx yz hv hyx hyz => ?_
        have hdpp := dpp_rhs_diff_le hlam hlam₀_pos.le hb_lip hf_cont hf_bound hf_lip hex hv hyx
          hyz ht_pos.le
        have hint_val : (∫ τ in (0 : ℝ)..t, Real.exp ((lam₀ - lam) * τ)) =
            (Real.exp ((lam₀ - lam) * t) - 1) / (lam₀ - lam) := by
          have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
              HasDerivAt (fun u => Real.exp ((lam₀ - lam) * u) / (lam₀ - lam))
                (Real.exp ((lam₀ - lam) * τ)) τ := fun τ _ => by
            have h1 : HasDerivAt (fun u => (lam₀ - lam) * u) (lam₀ - lam) τ := by
              simpa [mul_one] using (hasDerivAt_id τ).const_mul (lam₀ - lam)
            have h2 := (Real.hasDerivAt_exp _).comp τ h1
            have h3 := h2.div_const (lam₀ - lam)
            simpa [mul_div_cancel_right₀ _ hdiff_pos.ne'] using h3
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
          simp [sub_div]
        have hint_le : (∫ τ in (0 : ℝ)..t, Real.exp ((lam₀ - lam) * τ)) ≤
            Real.exp ((lam₀ - lam) * t) / (lam₀ - lam) := by
          rw [hint_val]
          exact div_le_div_of_nonneg_right (by linarith) hdiff_pos.le
        have hpart1 : C * s * (∫ τ in (0 : ℝ)..t, Real.exp ((lam₀ - lam) * τ)) ≤
            2 * C * (1 / (lam₀ - lam)) * s ^ r := by
          have h1 : C * s * (∫ τ in (0 : ℝ)..t, Real.exp ((lam₀ - lam) * τ)) ≤
              C * s * (Real.exp ((lam₀ - lam) * t) / (lam₀ - lam)) :=
            mul_le_mul_of_nonneg_left hint_le (mul_nonneg hC hdist_pos.le)
          have hs_eq : s * Real.exp ((lam₀ - lam) * t) =
              (2 : ℝ) ^ ((lam₀ - lam) / lam₀) * s ^ r := by
            rw [hexp_pos, Real.div_rpow two_pos.le hdist_pos.le]
            have hpow : s / s ^ ((lam₀ - lam) / lam₀) = s ^ r := by
              calc s / s ^ ((lam₀ - lam) / lam₀)
                    = s ^ (1 : ℝ) / s ^ ((lam₀ - lam) / lam₀) := by rw [Real.rpow_one]
                _ = s ^ (1 - (lam₀ - lam) / lam₀) := (Real.rpow_sub hdist_pos _ _).symm
                _ = s ^ r := by
                  congr 1
                  dsimp [r]
                  field_simp [hlam₀_pos.ne']
                  ring
            calc s * ((2 : ℝ) ^ ((lam₀ - lam) / lam₀) / s ^ ((lam₀ - lam) / lam₀))
                  = (2 : ℝ) ^ ((lam₀ - lam) / lam₀) * (s / s ^ ((lam₀ - lam) / lam₀)) := by ring
              _ = (2 : ℝ) ^ ((lam₀ - lam) / lam₀) * s ^ r := by rw [hpow]
          have h2 : C * s * (Real.exp ((lam₀ - lam) * t) / (lam₀ - lam)) =
              (2 : ℝ) ^ ((lam₀ - lam) / lam₀) * (C * (1 / (lam₀ - lam)) * s ^ r) := by
            calc C * s * (Real.exp ((lam₀ - lam) * t) / (lam₀ - lam))
                  = (s * Real.exp ((lam₀ - lam) * t)) * (C * (1 / (lam₀ - lam))) := by ring
              _ = ((2 : ℝ) ^ ((lam₀ - lam) / lam₀) * s ^ r) * (C * (1 / (lam₀ - lam))) := by
                    rw [hs_eq]
              _ = (2 : ℝ) ^ ((lam₀ - lam) / lam₀) * (C * (1 / (lam₀ - lam)) * s ^ r) := by ring
          have h3 := mul_le_mul_of_nonneg_right h2pow_le
            (mul_nonneg (mul_nonneg hC (one_div_nonneg.mpr hdiff_pos.le))
              (Real.rpow_pos_of_pos hdist_pos r).le)
          linarith
        have hpart2 : (2 * C / lam) * Real.exp (-lam * t) ≤ 2 * C * (1 / lam) * s ^ r := by
          rw [hexp_neg, Real.div_rpow hdist_pos.le two_pos.le]
          have h2r : 1 ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) hr_pos.le
          have hdiv : s ^ r / (2 : ℝ) ^ r ≤ s ^ r :=
            div_le_self (Real.rpow_pos_of_pos hdist_pos r).le h2r
          have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * C / lam)
          linarith [show (2 * C / lam) * s ^ r = 2 * C * (1 / lam) * s ^ r by ring]
        have hsum : 2 * C * (1 / (lam₀ - lam)) * s ^ r + 2 * C * (1 / lam) * s ^ r = K * s ^ r := by
          dsimp [K]; ring
        linarith
      · -- Case ‖x - z‖ ≥ 2: use uniform bound |u| ≤ C / lam
        push Not at hlt2
        have hux := (abs_le.mp (abs_discountedValue_le hlam hf_cont hf_bound hex x)).2
        have huz := (abs_le.mp (abs_discountedValue_le hlam hf_cont hf_bound hex z)).1
        have h1_le_rpow : 1 ≤ ‖x - z‖ ^ r := Real.one_le_rpow (by linarith) hr_pos.le
        have h2C_le_K : 2 * C / lam ≤ K := by
          dsimp [K]
          have hnn : 0 ≤ 2 * C * (1 / (lam₀ - lam)) := by positivity
          linarith [show 2 * C * (1 / (lam₀ - lam) + 1 / lam) =
            2 * C * (1 / (lam₀ - lam)) + 2 * C / lam by ring]
        have hK_nn : 0 ≤ K := by dsimp [K]; positivity
        have hK_le : 2 * C / lam ≤ K * ‖x - z‖ ^ r := by
          have h := mul_le_mul_of_nonneg_left h1_le_rpow hK_nn
          linarith
        linarith [show 2 * C / lam = C / lam + C / lam by ring]
  refine holderWith_of_dist_le fun x z => ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |discountedValue b lam f x - discountedValue b lam f z| ≤ K * ‖x - z‖ ^ r
  rw [abs_le]
  refine ⟨?_, honesided x z⟩
  have h := honesided z x
  rw [norm_sub_rev] at h
  linarith

/-! ### Theorem 2.9 (concluding remark): uniform continuity in all cases -/

/-- **Theorem 2.9 (concluding remark)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, line 332):
for any `λ > 0` and `λ₀ ≥ 0`, `discountedValue b lam f` is uniformly continuous on `ℝⁿ`. -/
theorem discountedValue_uniformContinuous {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlam₀ : 0 ≤ lam₀) (hC : 0 ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y) :
    UniformContinuous (discountedValue b lam f) := by
  rcases lt_trichotomy lam lam₀ with hlt | rfl | hgt
  · have hhold := discountedValue_holder_of_lt hlam hlt hC hb_lip hf_cont hf_bound hf_lip hex
    exact hhold.uniformContinuous (NNReal.coe_pos.mp (div_pos hlam (hlam.trans hlt)))
  · let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    have hhold := discountedValue_holder_of_eq hlam hC hb_lip hf_cont hf_bound hf_lip hex
      (α := α) (by change (0 : ℝ) < 1 / 2; norm_num) (by change (1 / 2 : ℝ) < 1; norm_num)
    exact hhold.uniformContinuous (NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / 2; norm_num))
  · exact (discountedValue_lipschitz_of_gt hlam₀ hgt hC hb_lip hf_cont hf_bound hf_lip
      hex).uniformContinuous

/-! ### Theorem 2.9 in the book's form, under the standing assumptions of Section 2.1 -/

/-- **Theorem 2.9(a)**, in the book's form (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 322–328, under the assumptions of lines 51–64 and
117–124): if `V` is a nonempty compact metric space, `b` is continuous, bounded by `C` and
`λ₀`-Lipschitz in `x`, `f` is continuous, bounded by `C` and `C`-Lipschitz in `x`, and
`λ > λ₀ ≥ 0`, then `u` is `C / (λ - λ₀)`-Lipschitz. -/
theorem discountedValue_lipschitz_of_gt_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam) (hC : 0 ≤ C)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    LipschitzWith ⟨C / (lam - lam₀), div_nonneg hC (sub_nonneg.mpr hlam.le)⟩
      (discountedValue b lam f) :=
  discountedValue_lipschitz_of_gt hlam₀ hlam hC hb_lip hf_cont hf_bound hf_lip
    (fun x v hv => isControlledTrajectory_exists hb_cont hb_bound hb_lip x v hv)

/-- **Theorem 2.9(b)**, in the book's form (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 322–329, under the assumptions of lines 51–64 and
117–124): with `V`, `b` and `f` as in `discountedValue_lipschitz_of_gt_of_compact` and
`λ = λ₀ > 0`, `u` is `α`-Hölder for every `0 < α < 1`, with constant
`(2 * C / λ₀) * (1 + 1 / (1 - α))`. -/
theorem discountedValue_holder_of_eq_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam₀ C : ℝ} (hlam₀ : 0 < lam₀) (hC : 0 ≤ C)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    HolderWith
      ⟨(2 * C / lam₀) * (1 + 1 / (1 - (α : ℝ))),
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC) hlam₀.le)
          (add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr hα1.le)))⟩
      α (discountedValue b lam₀ f) :=
  discountedValue_holder_of_eq hlam₀ hC hb_lip hf_cont hf_bound hf_lip
    (fun x v hv => isControlledTrajectory_exists hb_cont hb_bound hb_lip x v hv) hα0 hα1

/-- **Theorem 2.9(c)**, in the book's form (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 322–330, under the assumptions of lines 51–64 and
117–124): with `V`, `b` and `f` as in `discountedValue_lipschitz_of_gt_of_compact` and
`0 < λ < λ₀`, `u` is `(λ / λ₀)`-Hölder with constant `2 * C * (1 / (λ₀ - λ) + 1 / λ)`. -/
theorem discountedValue_holder_of_lt_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlt : lam < lam₀) (hC : 0 ≤ C)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    HolderWith
      ⟨2 * C * (1 / (lam₀ - lam) + 1 / lam),
        mul_nonneg (mul_nonneg zero_le_two hC)
          (add_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hlt.le))
            (div_nonneg zero_le_one hlam.le))⟩
      ⟨lam / lam₀, div_nonneg hlam.le (hlam.trans hlt).le⟩ (discountedValue b lam f) :=
  discountedValue_holder_of_lt hlam hlt hC hb_lip hf_cont hf_bound hf_lip
    (fun x v hv => isControlledTrajectory_exists hb_cont hb_bound hb_lip x v hv)

/-- **Theorem 2.9 (concluding remark)**, in the book's form (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter2-HJ.tex`, line 332, under the assumptions of lines 51–64 and
117–124): with `V`, `b` and `f` as in `discountedValue_lipschitz_of_gt_of_compact`, for every
`λ > 0` the value function is uniformly continuous on `ℝⁿ`. -/
theorem discountedValue_uniformContinuous_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlam₀ : 0 ≤ lam₀) (hC : 0 ≤ C)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    UniformContinuous (discountedValue b lam f) :=
  discountedValue_uniformContinuous hlam hlam₀ hC hb_lip hf_cont hf_bound hf_lip
    (fun x v hv => isControlledTrajectory_exists hb_cont hb_bound hb_lip x v hv)

end PDEBase.Control
