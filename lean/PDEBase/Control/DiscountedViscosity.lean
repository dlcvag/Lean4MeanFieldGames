/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.ControlledODE
import PDEBase.Control.ControlledODEExistence
import PDEBase.Control.ControlHamiltonian
import PDEBase.Control.DiscountedValue
import PDEBase.HamiltonJacobi.StaticViscosityTest

/-!
# Discounted Value Function as a Static Viscosity Solution

This file formalizes Theorem 2.11 (`thm: Static Hamilton--Jacobi equation for the value function`,
`chapter2-HJ.tex`, lines 360–465) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*.

Under the standing hypotheses of Tran Section 2.1 (nonempty compact metric control space `V` with
its Borel σ-algebra, discount factor `λ > 0`, and jointly continuous, uniformly bounded, uniformly
spatially Lipschitz drift `b` and running cost `f`), the infinite-horizon discounted value function
`u = discountedValue b λ f` is uniformly continuous on `ℝⁿ` and is a static viscosity solution of
the Hamilton–Jacobi equation
`λ u(x) + H(x, Du(x)) = 0` in `ℝⁿ`,
where `H = controlHamiltonian b f`.

## Main results

* `PDEBase.Control.uniformContinuous_discountedValue`,
  `PDEBase.Control.continuous_discountedValue`: uniform continuity and continuity of the discounted
  value function on `ℝⁿ`.
* `PDEBase.Control.discountedValue_isStaticViscositySolution`: Tran Theorem 2.11 — the discounted
  value function is a static viscosity solution of `λ u(x) + H(x, Du(x)) = 0` on `Set.univ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

/-! ### Auxiliary lemmas -/

/-- Integrability and exact value of `∫ s in Ici T, e^{-λ s}` for `λ > 0`. -/
private lemma integrableOn_exp_neg_mul_Ici {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    IntegrableOn (fun s => Real.exp (-lam * s)) (Set.Ici T) volume ∧
      ∫ s in Set.Ici T, Real.exp (-lam * s) = Real.exp (-lam * T) / lam := by
  have hderiv : ∀ s ∈ Set.Ici T,
      HasDerivAt (fun r => -(Real.exp (-lam * r) / lam)) (Real.exp (-lam * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun r => -lam * r) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    have h2 : HasDerivAt (fun r => Real.exp (-lam * r)) (Real.exp (-lam * s) * (-lam)) s :=
      (Real.hasDerivAt_exp (-lam * s)).comp s h1
    have h3 : HasDerivAt (fun r => -(Real.exp (-lam * r) / lam))
        (-(Real.exp (-lam * s) * (-lam) / lam)) s := (h2.div_const lam).neg
    convert h3 using 1
    field_simp [hlam.ne']
  have htend : Tendsto (fun r => -(Real.exp (-lam * r) / lam)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r => -lam * r) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    have h2 : Tendsto (fun r => Real.exp (-lam * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.div_const lam).neg
  have hint_Ioi : IntegrableOn (fun s => Real.exp (-lam * s)) (Set.Ioi T) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun s _ => (Real.exp_pos _).le) htend
  have hval_Ioi : ∫ s in Set.Ioi T, Real.exp (-lam * s) = Real.exp (-lam * T) / lam := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun s _ => (Real.exp_pos _).le) htend
    linarith
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi]
  exact ⟨hint_Ioi, hval_Ioi⟩

/-- Continuity of `gradient φ` for a `C¹` function `φ : ℝⁿ → ℝ`. -/
private lemma continuous_gradient_of_contDiff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) := by
  have heq : gradient φ =
      fun z => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ z) := by
    ext z; rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hφ.continuous_fderiv (by decide))

/-- Fundamental theorem of calculus for `s ↦ e^{-λ s} φ(y(s))` along any controlled trajectory
`(v, y)` and any globally `C¹` test function `φ`. -/
private lemma discounted_test_ftc {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C lam : ℝ}
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    {x : EuclideanSpace ℝ (Fin n)} {v : ℝ → V} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsControlledTrajectory b x v y)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s => Real.exp (-lam * s) * (-lam * φ (y s) + ⟪gradient φ (y s), b (y s) (v s)⟫))
      volume 0 t ∧
    Real.exp (-lam * t) * φ (y t) - φ x =
      ∫ s in (0 : ℝ)..t,
        Real.exp (-lam * s) * (-lam * φ (y s) + ⟪gradient φ (y s), b (y s) (v s)⟫) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound x (v 0))
  have hy0 : y 0 = x := by simpa using hy.2.2 0 le_rfl
  -- `y` is `C`-Lipschitz on `[0, t]`, hence absolutely continuous on `uIcc 0 t`.
  have hy_lip : LipschitzOnWith C.toNNReal y (Set.uIcc 0 t) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
    rw [Set.uIcc_of_le ht] at hs₁ hs₂
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hC]
    exact controlledODE_lipschitz_time hb_bound hy.2.1 hy.2.2 hs₁.1 hs₂.1
  have hy_ac : AbsolutelyContinuousOnInterval y 0 t :=
    hy_lip.absolutelyContinuousOnInterval
  -- `y` maps `uIcc 0 t` into the compact convex ball `closedBall x (C * t)`.
  have hy_maps : Set.MapsTo y (Set.uIcc 0 t) (Metric.closedBall x (C * t)) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    rw [Metric.mem_closedBall, dist_eq_norm, ← hy0]
    have h1 := controlledODE_lipschitz_time hb_bound hy.2.1 hy.2.2 hs.1 le_rfl
    rw [sub_zero, abs_of_nonneg hs.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hs.2 hC)
  -- `φ` is Lipschitz on `closedBall x (C * t)`, so `φ ∘ y` is absolutely continuous.
  obtain ⟨Kφ, hKφ⟩ := hφ.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall x (C * t)) (isCompact_closedBall x (C * t))
  have hφy_ac : AbsolutelyContinuousOnInterval (fun s => φ (y s)) 0 t :=
    hKφ.comp_absolutelyContinuousOnInterval hy_maps hy_ac
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s => Real.exp (-lam * s)) 0 t :=
    ((Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn).absolutelyContinuousOnInterval
  let g : ℝ → ℝ := fun s => Real.exp (-lam * s) * φ (y s)
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t := hexp_ac.fun_mul hφy_ac
  have hftc := hg_ac.integral_deriv_eq_sub
  -- Identify `deriv g s` for a.e. `s ∈ uIoc 0 t` via Lebesgue differentiation of `y`.
  have hae_int := (hy.2.1 t ht).ae_hasDerivAt_integral
  have hae_ne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
  have hae_net : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
  have hae_eq : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
      deriv g s =
        Real.exp (-lam * s) * (-lam * φ (y s) + ⟪gradient φ (y s), b (y s) (v s)⟫) := by
    filter_upwards [hae_int, hae_ne0, hae_net] with s hs_int hs0 hst hs_mem
    rw [Set.uIoc_of_le ht] at hs_mem
    have hs_pos : 0 < s := hs_mem.1
    have hs_uIcc : s ∈ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le ht]
      exact ⟨hs_pos.le, hs_mem.2⟩
    have h0_uIcc : (0 : ℝ) ∈ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le ht]
      exact ⟨le_rfl, ht⟩
    have hderiv_int : HasDerivAt (fun r => x + ∫ τ in (0 : ℝ)..r, b (y τ) (v τ))
        (b (y s) (v s)) s := by
      simpa using (hs_int hs_uIcc 0 h0_uIcc).const_add x
    have hy_ev : y =ᶠ[𝓝 s] (fun r => x + ∫ τ in (0 : ℝ)..r, b (y τ) (v τ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with r hr
      exact hy.2.2 r (Set.mem_Ioi.mp hr).le
    have hy_deriv : HasDerivAt y (b (y s) (v s)) s :=
      hderiv_int.congr_of_eventuallyEq hy_ev
    have hφy_deriv : HasDerivAt (fun r => φ (y r)) ⟪gradient φ (y s), b (y s) (v s)⟫ s := by
      have hfd := (hφ.differentiable (by decide) (y s)).hasFDerivAt.comp_hasDerivAt s hy_deriv
      have hgrad_eq : (fderiv ℝ φ (y s)) (b (y s) (v s)) = ⟪gradient φ (y s), b (y s) (v s)⟫ := by
        simp [gradient]
      rw [hgrad_eq] at hfd
      exact hfd
    have hexp_deriv : HasDerivAt (fun r => Real.exp (-lam * r)) (-lam * Real.exp (-lam * s)) s := by
      have hlin : HasDerivAt (fun r => -lam * r) (-lam) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam)
      have hc : HasDerivAt (fun r => Real.exp (-lam * r)) (Real.exp (-lam * s) * (-lam)) s :=
        (Real.hasDerivAt_exp (-lam * s)).comp s hlin
      rwa [mul_comm] at hc
    have hg_deriv : HasDerivAt g
        (Real.exp (-lam * s) * (-lam * φ (y s) + ⟪gradient φ (y s), b (y s) (v s)⟫)) s := by
      convert hexp_deriv.mul hφy_deriv using 1
      ring
    exact hg_deriv.deriv
  have hint_rhs : IntervalIntegrable
      (fun s => Real.exp (-lam * s) * (-lam * φ (y s) + ⟪gradient φ (y s), b (y s) (v s)⟫))
      volume 0 t :=
    hg_ac.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_eq)
  have hcongr : (∫ s in (0 : ℝ)..t, deriv g s) =
      ∫ s in (0 : ℝ)..t,
        Real.exp (-lam * s) * (-lam * φ (y s) + ⟪gradient φ (y s), b (y s) (v s)⟫) :=
    intervalIntegral.integral_congr_ae hae_eq
  refine ⟨hint_rhs, ?_⟩
  rw [← hcongr, hftc]
  simp [g, hy0]

/-! ### Uniform continuity of the discounted value function -/

/-- Uniform continuity of the infinite-horizon discounted value function `discountedValue b lam f`
on `ℝⁿ` under the standing hypotheses of Tran Section 2.1. -/
theorem uniformContinuous_discountedValue {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    UniformContinuous (discountedValue b lam f) := by
  obtain ⟨a₀⟩ := ‹Nonempty V›
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound 0 a₀)
  have hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y :=
    isControlledTrajectory_exists hb_cont hb_bound hb_lip
  -- Key estimate: for every `T ≥ 0` and `x₁, x₂`,
  -- `|u x₁ - u x₂| ≤ T * C * exp (C * T) * ‖x₁ - x₂‖ + (2 * C / lam) * exp (-lam * T)`.
  have hbound_T : ∀ (T : ℝ), 0 ≤ T → ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n),
      |discountedValue b lam f x₁ - discountedValue b lam f x₂| ≤
        T * C * Real.exp (C * T) * ‖x₁ - x₂‖ + (2 * C / lam) * Real.exp (-lam * T) := by
    intro T hT
    -- One-sided bound `u x₁ ≤ u x₂ + M` by pairing each `(v, y₂)` with `y₁` for the same `v`.
    have hone : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n),
        discountedValue b lam f x₁ ≤ discountedValue b lam f x₂ +
          (T * C * Real.exp (C * T) * ‖x₁ - x₂‖ + (2 * C / lam) * Real.exp (-lam * T)) := by
      intro x₁ x₂
      let M : ℝ := T * C * Real.exp (C * T) * ‖x₁ - x₂‖ + (2 * C / lam) * Real.exp (-lam * T)
      suffices h : discountedValue b lam f x₁ - M ≤ discountedValue b lam f x₂ by linarith
      obtain ⟨y₂₀, hy₂₀⟩ := hex x₂ (fun _ => a₀) measurable_const
      have hne₂ : {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
          Measurable v ∧ IsControlledTrajectory b x₂ v y ∧
          r = discountedCost lam f y v}.Nonempty :=
        ⟨_, fun _ => a₀, y₂₀, measurable_const, hy₂₀, rfl⟩
      refine le_csInf hne₂ ?_
      rintro _ ⟨v, y₂, hv, hy₂, rfl⟩
      obtain ⟨y₁, hy₁⟩ := hex x₁ v hv
      have hbdd₁ := discountedValue_bddBelow (b := b) hlam hf_cont hf_bound x₁
      have hu₁_le : discountedValue b lam f x₁ ≤ discountedCost lam f y₁ v :=
        csInf_le hbdd₁ ⟨v, y₁, hv, hy₁, rfl⟩
      have hint₁ := integrableOn_discountedCost hlam hf_cont hf_bound hv hy₁.1
      have hint₂ := integrableOn_discountedCost hlam hf_cont hf_bound hv hy₂.1
      have hdiff_eq : discountedCost lam f y₁ v - discountedCost lam f y₂ v =
          ∫ s in Set.Ici (0 : ℝ),
            Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s)) := by
        unfold discountedCost
        rw [← integral_sub hint₁ hint₂]
        refine setIntegral_congr_fun measurableSet_Ici fun s _ => ?_
        ring
      have hint_diff : IntegrableOn
          (fun s => Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s)))
          (Set.Ici (0 : ℝ)) volume := by
        refine (hint₁.sub hint₂).congr_fun (fun s _ => ?_) measurableSet_Ici
        dsimp only [Pi.sub_apply]
        ring
      have hsplit : (∫ s in Set.Ici (0 : ℝ),
            Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s))) =
          (∫ s in Set.Ioc (0 : ℝ) T,
            Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s))) +
          (∫ s in Set.Ioi T,
            Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s))) := by
        rw [integral_Ici_eq_integral_Ioi]
        have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T ∪ Set.Ioi T :=
          (Set.Ioc_union_Ioi_eq_Ioi hT).symm
        rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_diff.mono_set (fun s hs => Set.mem_Ici.mpr hs.1.le))
          (hint_diff.mono_set (fun s hs => Set.mem_Ici.mpr (hT.trans hs.le)))]
      -- Bound on `(0, T]` using Gronwall's inequality
      have hpart1 : (∫ s in Set.Ioc (0 : ℝ) T,
            Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s))) ≤
          T * C * Real.exp (C * T) * ‖x₁ - x₂‖ := by
        have h1 : (∫ s in Set.Ioc (0 : ℝ) T,
              Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s))) ≤
            ∫ _ in Set.Ioc (0 : ℝ) T, (C * Real.exp (C * T) * ‖x₁ - x₂‖) := by
          refine setIntegral_mono_on
            (hint_diff.mono_set (fun s hs => Set.mem_Ici.mpr hs.1.le))
            (integrableOn_const (by simp)) measurableSet_Ioc fun s hs => ?_
          have hgron := controlledODE_gronwall_initial hC hb_bound hb_lip
            hy₁.2.1 hy₂.2.1 hy₁.2.2 hy₂.2.2 hs.1.le
          have hexp_le1 : Real.exp (-lam * s) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
          have hexp_CT : Real.exp (C * s) ≤ Real.exp (C * T) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC)
          have hf_diff : f (y₁ s) (v s) - f (y₂ s) (v s) ≤ C * Real.exp (C * T) * ‖x₁ - x₂‖ := by
            have hfl := (le_abs_self _).trans (hf_lip (y₁ s) (y₂ s) (v s))
            have hmul : C * ‖y₁ s - y₂ s‖ ≤ C * (Real.exp (C * T) * ‖x₁ - x₂‖) :=
              mul_le_mul_of_nonneg_left
                (hgron.trans (mul_le_mul_of_nonneg_right hexp_CT (norm_nonneg _))) hC
            linarith
          have hnn : 0 ≤ C * Real.exp (C * T) * ‖x₁ - x₂‖ := by positivity
          calc Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s))
              ≤ Real.exp (-lam * s) * (C * Real.exp (C * T) * ‖x₁ - x₂‖) :=
                mul_le_mul_of_nonneg_left hf_diff (Real.exp_pos _).le
            _ ≤ 1 * (C * Real.exp (C * T) * ‖x₁ - x₂‖) :=
                mul_le_mul_of_nonneg_right hexp_le1 hnn
            _ = C * Real.exp (C * T) * ‖x₁ - x₂‖ := one_mul _
        have hconst : (∫ _ in Set.Ioc (0 : ℝ) T, (C * Real.exp (C * T) * ‖x₁ - x₂‖)) =
            T * C * Real.exp (C * T) * ‖x₁ - x₂‖ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT]
          ring
        linarith
      -- Bound on `(T, ∞)` using `|f| ≤ C`
      have hpart2 : (∫ s in Set.Ioi T,
            Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s))) ≤
          (2 * C / lam) * Real.exp (-lam * T) := by
        obtain ⟨hexp_int, hexp_val⟩ := integrableOn_exp_neg_mul_Ici hlam T
        have h1 : (∫ s in Set.Ioi T,
              Real.exp (-lam * s) * (f (y₁ s) (v s) - f (y₂ s) (v s))) ≤
            ∫ s in Set.Ioi T, (2 * C) * Real.exp (-lam * s) := by
          refine setIntegral_mono_on
            (hint_diff.mono_set (fun s hs => Set.mem_Ici.mpr (hT.trans hs.le)))
            ((hexp_int.mono_set Set.Ioi_subset_Ici_self).const_mul (2 * C))
            measurableSet_Ioi fun s _ => ?_
          have hfd : f (y₁ s) (v s) - f (y₂ s) (v s) ≤ 2 * C := by
            have h1 := (abs_le.mp (hf_bound (y₁ s) (v s))).2
            have h2 := (abs_le.mp (hf_bound (y₂ s) (v s))).1
            linarith
          have hmul := mul_le_mul_of_nonneg_left hfd (Real.exp_pos (-lam * s)).le
          linarith
        rw [integral_Ici_eq_integral_Ioi] at hexp_val
        rw [integral_const_mul, hexp_val] at h1
        exact h1.trans_eq (by ring)
      linarith
    intro x₁ x₂
    rw [abs_le]
    constructor
    · have h := hone x₂ x₁
      rw [norm_sub_rev] at h
      linarith
    · have h := hone x₁ x₂
      linarith
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  -- Choose `T ≥ 0` large enough that `(2 * C / lam) * exp (-lam * T) < ε / 2`.
  have htend : Tendsto (fun T => (2 * C / lam) * Real.exp (-lam * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T => -lam * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * C / lam)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε))
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have htail : (2 * C / lam) * Real.exp (-lam * T) < ε / 2 := by
    have h := hT₀ T (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  let K : ℝ := T * C * Real.exp (C * T) + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨(ε / 2) / K, by positivity, fun {x₁ x₂} hdist => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  have h1 := hbound_T T hT_nn x₁ x₂
  have h2 : T * C * Real.exp (C * T) * ‖x₁ - x₂‖ < ε / 2 := by
    have ha : T * C * Real.exp (C * T) * ‖x₁ - x₂‖ ≤ K * ‖x₁ - x₂‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [K]; linarith
    have hb : K * ‖x₁ - x₂‖ < K * ((ε / 2) / K) :=
      mul_lt_mul_of_pos_left hdist hK_pos
    have hc : K * ((ε / 2) / K) = ε / 2 := mul_div_cancel₀ _ hK_pos.ne'
    linarith
  linarith

/-- Continuity of the infinite-horizon discounted value function `discountedValue b lam f`
on `ℝⁿ` under the standing hypotheses of Tran Section 2.1. -/
theorem continuous_discountedValue {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    Continuous (discountedValue b lam f) :=
  (uniformContinuous_discountedValue hlam hb_cont hb_bound hb_lip hf_cont hf_bound
    hf_lip).continuous

/-! ### Theorem 2.11: Discounted value function as a static viscosity solution -/

/-- **Theorem 2.11** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 360–465):
Under the standing hypotheses of Section 2.1, the discounted value function
`u = discountedValue b lam f` is a static viscosity solution on `ℝⁿ` of the Hamilton–Jacobi
equation `λ u(x) + H(x, Du(x)) = 0`, where `H = controlHamiltonian b f`. -/
theorem discountedValue_isStaticViscositySolution {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
      (fun x r p => lam * r + controlHamiltonian b f x p)
      (discountedValue b lam f) := by
  let u := discountedValue b lam f
  let H := controlHamiltonian b f
  obtain ⟨a₀⟩ := ‹Nonempty V›
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound 0 a₀)
  have hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y :=
    isControlledTrajectory_exists hb_cont hb_bound hb_lip
  have hu_cont : Continuous u :=
    continuous_discountedValue hlam hb_cont hb_bound hb_lip hf_cont hf_bound hf_lip
  rw [PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiff isOpen_univ
    hu_cont.continuousOn]
  constructor
  · -- Subsolution test (Tran, `chapter2-HJ.tex`, lines 380–409)
    intro φ hφ x₀ _ hmax
    -- Normalize `φ̃(z) = φ(z) + (u x₀ - φ x₀)` so `φ̃ x₀ = u x₀` and `u ≤ φ̃` near `x₀`.
    let φ' : EuclideanSpace ℝ (Fin n) → ℝ := fun z => φ z + (u x₀ - φ x₀)
    have hφ'_contDiff : ContDiff ℝ 1 φ' := hφ.add contDiff_const
    have hφ'_grad : ∀ z, gradient φ' z = gradient φ z := by
      intro z
      simp only [gradient, φ', fderiv_add_const]
    have hφ'_x0 : φ' x₀ = u x₀ := by simp [φ']
    obtain ⟨r, hr_pos, hr_le⟩ := Metric.eventually_nhds_iff.mp hmax
    have hu_le_φ' : ∀ z, dist z x₀ < r → u z ≤ φ' z := by
      intro z hz
      have h := hr_le hz
      dsimp only at h
      dsimp only [φ']
      linarith
    -- Show `lam * u x₀ + (-⟪b x₀ a, gradient φ x₀⟫ - f x₀ a) ≤ 0` for every `a : V`.
    suffices h_each : ∀ a : V, -⟪b x₀ a, gradient φ x₀⟫ - f x₀ a ≤ -(lam * u x₀) by
      have hsup : H x₀ (gradient φ x₀) ≤ -(lam * u x₀) := ciSup_le h_each
      linarith
    intro a
    -- Run the constant control `v ≡ a` starting at `x₀`.
    obtain ⟨y, hy⟩ := hex x₀ (fun _ => a) measurable_const
    have hy0 : y 0 = x₀ := by simpa using hy.2.2 0 le_rfl
    let g : ℝ → ℝ := fun s =>
      Real.exp (-lam * s) * (f (y s) a - lam * φ' (y s) + ⟪gradient φ' (y s), b (y s) a⟫)
    -- `g` is continuous on `[0, ∞)`.
    have hg_cont : ContinuousOn g (Set.Ici 0) := by
      have hexp_c : ContinuousOn (fun s => Real.exp (-lam * s)) (Set.Ici 0) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hf_c : ContinuousOn (fun s => f (y s) a) (Set.Ici 0) :=
        (hf_cont.comp (continuous_id.prodMk continuous_const)).comp_continuousOn hy.1
      have hφ_c : ContinuousOn (fun s => lam * φ' (y s)) (Set.Ici 0) :=
        (continuous_const.mul hφ'_contDiff.continuous).comp_continuousOn hy.1
      have hgrad_c : ContinuousOn (fun s => gradient φ' (y s)) (Set.Ici 0) :=
        (continuous_gradient_of_contDiff hφ'_contDiff).comp_continuousOn hy.1
      have hb_c : ContinuousOn (fun s => b (y s) a) (Set.Ici 0) :=
        (hb_cont.comp (continuous_id.prodMk continuous_const)).comp_continuousOn hy.1
      exact hexp_c.mul ((hf_c.sub hφ_c).add (hgrad_c.inner hb_c))
    -- For every `t ∈ (0, r / (C + 1))`, `0 ≤ ∫ s in 0..t, g s`.
    have hint_nonneg : ∀ t : ℝ, 0 ≤ t → t < r / (C + 1) → 0 ≤ ∫ s in (0 : ℝ)..t, g s := by
      intro t ht htr
      have hdist_yt : dist (y t) x₀ < r := by
        rw [dist_eq_norm, ← hy0]
        have h1 := controlledODE_lipschitz_time hb_bound hy.2.1 hy.2.2 ht le_rfl
        rw [sub_zero, abs_of_nonneg ht] at h1
        have h2 : C * t < r := by
          have hC1 : 0 < C + 1 := by linarith
          have h3 : (C + 1) * t < r := (lt_div_iff₀' hC1).mp htr
          nlinarith
        exact h1.trans_lt h2
      have hu_yt : u (y t) ≤ φ' (y t) := hu_le_φ' (y t) hdist_yt
      -- DPP gives `u x₀ ≤ ∫₀ᵗ e^{-λs} f(y s, a) ds + e^{-λt} u(y t)`.
      have hdpp := discountedValue_dpp hlam hf_cont hf_bound hex x₀ ht
      have hbdd_rhs : BddBelow {r' : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
          Measurable v ∧ IsControlledTrajectory b x₀ v y ∧
          r' = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            Real.exp (-lam * t) * u (y t)} := by
        refine ⟨-(C * t + Real.exp (-lam * t) * (C / lam)), ?_⟩
        rintro _ ⟨v, y', hv, hy', rfl⟩
        have h1 : -(C * t) ≤ ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y' s) (v s) := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
            (f := fun s => Real.exp (-lam * s) * f (y' s) (v s)) (a := 0) (b := t)
            fun s hs => by
              rw [Set.uIoc_of_le ht] at hs
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hexp_le : Real.exp (-lam * s) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
              nlinarith [hf_bound (y' s) (v s), Real.exp_pos (-lam * s),
                abs_nonneg (f (y' s) (v s))]
          rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at hnorm
          exact (abs_le.mp hnorm).1
        have h2 : -(C / lam) ≤ u (y' t) :=
          (abs_le.mp (abs_discountedValue_le hlam hf_cont hf_bound hex (y' t))).1
        have h3 : Real.exp (-lam * t) * (-(C / lam)) ≤ Real.exp (-lam * t) * u (y' t) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        linarith
      have hdpp_le : u x₀ ≤ (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) a) +
          Real.exp (-lam * t) * u (y t) := by
        change discountedValue b lam f x₀ ≤ _
        rw [hdpp]
        exact csInf_le hbdd_rhs ⟨fun _ => a, y, measurable_const, hy, rfl⟩
      obtain ⟨hφ_int, hftc⟩ := discounted_test_ftc (lam := lam) hb_bound hy hφ'_contDiff ht
      have hf_int : IntervalIntegrable (fun s => Real.exp (-lam * s) * f (y s) a) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((hf_cont.comp (continuous_id.prodMk continuous_const)).comp_continuousOn hy.1)).mono
          (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)
          |>.intervalIntegrable
      have hsum_int : (∫ s in (0 : ℝ)..t, g s) =
          (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) a) +
          (∫ s in (0 : ℝ)..t,
            Real.exp (-lam * s) * (-lam * φ' (y s) + ⟪gradient φ' (y s), b (y s) a⟫)) := by
        rw [← intervalIntegral.integral_add hf_int hφ_int]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp only [g]; ring
      have hexp_mul : Real.exp (-lam * t) * u (y t) ≤ Real.exp (-lam * t) * φ' (y t) :=
        mul_le_mul_of_nonneg_left hu_yt (Real.exp_pos _).le
      linarith
    -- Since `g` is continuous on `[0, ∞)` and `∫₀ᵗ g ≥ 0` for small `t > 0`, we get `0 ≤ g 0`.
    have hg0_nn : 0 ≤ g 0 := by
      by_contra hlt
      push Not at hlt
      have hcont0 := hg_cont 0 (Set.mem_Ici.mpr le_rfl)
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont0
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (-(g 0) / 2) (by linarith)
      let t : ℝ := min (δ / 2) (r / (2 * (C + 1)))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by positivity)
      have ht_lt_r : t < r / (C + 1) := by
        have h1 : t ≤ r / (2 * (C + 1)) := min_le_right _ _
        have h2 : r / (2 * (C + 1)) < r / (C + 1) := by
          have hC1 : 0 < C + 1 := by linarith
          rw [div_lt_div_iff₀ (by positivity) hC1]
          nlinarith
        exact h1.trans_lt h2
      have hint_nn := hint_nonneg t ht_pos.le ht_lt_r
      have hint_neg : ∫ s in (0 : ℝ)..t, g s ≤ ∫ _ in (0 : ℝ)..t, (g 0 / 2) := by
        refine intervalIntegral.integral_mono_on ht_pos.le
          ((hg_cont.mono (by
            rw [Set.uIcc_of_le ht_pos.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable)
          intervalIntegrable_const fun s hs => ?_
        have hs_dist : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          have : t ≤ δ / 2 := min_le_left _ _
          linarith [hs.2]
        have hgs := hδ (Set.mem_Ici.mpr hs.1) hs_dist
        rw [Real.dist_eq] at hgs
        linarith [(abs_lt.mp hgs).2]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_neg
      nlinarith
    have hg0_eq : g 0 = f x₀ a - lam * u x₀ + ⟪b x₀ a, gradient φ x₀⟫ := by
      simp only [g, hy0, hφ'_x0, hφ'_grad, mul_zero, Real.exp_zero, one_mul,
        real_inner_comm (gradient φ x₀) (b x₀ a)]
    linarith
  · -- Supersolution test (Tran, `chapter2-HJ.tex`, lines 412–459)
    intro ψ hψ x₀ _ hmin
    -- Normalize `ψ̃(z) = ψ(z) + (u x₀ - ψ x₀)` so `ψ̃ x₀ = u x₀` and `ψ̃ ≤ u` near `x₀`.
    let ψ' : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ψ z + (u x₀ - ψ x₀)
    have hψ'_contDiff : ContDiff ℝ 1 ψ' := hψ.add contDiff_const
    have hψ'_grad : ∀ z, gradient ψ' z = gradient ψ z := by
      intro z
      simp only [gradient, ψ', fderiv_add_const]
    have hψ'_x0 : ψ' x₀ = u x₀ := by simp [ψ']
    obtain ⟨r, hr_pos, hr_ge⟩ := Metric.eventually_nhds_iff.mp hmin
    have hψ'_le_u : ∀ z, dist z x₀ < r → ψ' z ≤ u z := by
      intro z hz
      have h := hr_ge hz
      dsimp only at h
      dsimp only [ψ']
      linarith
    -- Define `G(z) = lam * ψ'(z) + H(z, gradient ψ'(z))`, continuous on `ℝⁿ`.
    let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z => lam * ψ' z + H z (gradient ψ' z)
    have hH_cont : Continuous (Function.uncurry (controlHamiltonian b f)) :=
      continuous_controlHamiltonian hb_bound hb_lip hf_bound hf_lip
    have hgrad_cont : Continuous (gradient ψ') := continuous_gradient_of_contDiff hψ'_contDiff
    have hH_comp : Continuous (fun z => controlHamiltonian b f z (gradient ψ' z)) := by
      have h := hH_cont.comp (continuous_id.prodMk hgrad_cont)
      exact h
    have hG_cont : Continuous G :=
      (continuous_const.mul hψ'_contDiff.continuous).add hH_comp
    have hG_x0 : G x₀ = lam * u x₀ + H x₀ (gradient ψ x₀) := by
      simp [G, hψ'_x0, hψ'_grad]
    -- Show `0 ≤ G x₀ + ε` for every `ε > 0`, then let `ε → 0⁺`.
    suffices h_eps : ∀ ε > 0, 0 ≤ G x₀ + ε by
      by_contra hlt
      push Not at hlt
      have h := h_eps (-(G x₀) / 2) (by linarith)
      linarith
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hG_cont x₀ ε hε
    let R : ℝ := min r δ
    have hR_pos : 0 < R := lt_min hr_pos hδ_pos
    let t : ℝ := R / (2 * (C + 1))
    have ht_pos : 0 < t := by positivity
    have hCt_lt_R : C * t < R := by
      have hC1 : 0 < C + 1 := by linarith
      dsimp only [t]
      have h1 : C * (R / (2 * (C + 1))) ≤ (C + 1) * (R / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (C + 1) * (R / (2 * (C + 1))) = R / 2 := by
        field_simp [hC1.ne']
      linarith
    -- For every admissible `(v, y)` starting at `x₀`, bound the DPP expression from below.
    have hlow : ∀ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v → IsControlledTrajectory b x₀ v y →
        u x₀ - (G x₀ + ε) * (∫ s in (0 : ℝ)..t, Real.exp (-lam * s)) ≤
          (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            Real.exp (-lam * t) * u (y t) := by
      intro v y hv hy
      have hy0 : y 0 = x₀ := by simpa using hy.2.2 0 le_rfl
      have hdist_s : ∀ s ∈ Set.Icc (0 : ℝ) t, dist (y s) x₀ < R := by
        intro s hs
        rw [dist_eq_norm, ← hy0]
        have h1 := controlledODE_lipschitz_time hb_bound hy.2.1 hy.2.2 hs.1 le_rfl
        rw [sub_zero, abs_of_nonneg hs.1] at h1
        have h2 : C * s ≤ C * t := mul_le_mul_of_nonneg_left hs.2 hC
        exact (h1.trans h2).trans_lt hCt_lt_R
      have hψ'_yt : ψ' (y t) ≤ u (y t) :=
        hψ'_le_u (y t) ((hdist_s t ⟨ht_pos.le, le_rfl⟩).trans_le (min_le_left _ _))
      obtain ⟨hψ_int, hftc⟩ := discounted_test_ftc (lam := lam) hb_bound hy hψ'_contDiff ht_pos.le
      -- Integrability of the running-cost interval integral
      have hf_int : IntervalIntegrable (fun s => Real.exp (-lam * s) * f (y s) (v s))
          volume 0 t := by
        have hint := integrableOn_discountedCost hlam hf_cont hf_bound hv hy.1
        refine intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le |>.mpr ?_
        exact hint.mono_set (fun s hs => Set.mem_Ici.mpr hs.1.le)
      have hcomb : (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            (Real.exp (-lam * t) * ψ' (y t) - ψ' x₀) =
          ∫ s in (0 : ℝ)..t,
            Real.exp (-lam * s) *
              (f (y s) (v s) - lam * ψ' (y s) + ⟪gradient ψ' (y s), b (y s) (v s)⟫) := by
        rw [hftc, ← intervalIntegral.integral_add hf_int hψ_int]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      have hmono : (∫ s in (0 : ℝ)..t, -(G x₀ + ε) * Real.exp (-lam * s)) ≤
          ∫ s in (0 : ℝ)..t,
            Real.exp (-lam * s) *
              (f (y s) (v s) - lam * ψ' (y s) + ⟪gradient ψ' (y s), b (y s) (v s)⟫) := by
        refine intervalIntegral.integral_mono_on ht_pos.le
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
            (-(G x₀ + ε))).intervalIntegrable 0 t)
          ((hf_int.add hψ_int).congr fun s _ => by ring) fun s hs => ?_
        have hbdd_H :=
          bddAbove_controlHamiltonian_family hb_bound hf_bound (y s) (gradient ψ' (y s))
        have hle_H : -⟪b (y s) (v s), gradient ψ' (y s)⟫ - f (y s) (v s) ≤
            H (y s) (gradient ψ' (y s)) :=
          le_ciSup hbdd_H (v s)
        have hGs : G (y s) < G x₀ + ε := by
          have h := hδ (y s) ((hdist_s s hs).trans_le (min_le_right _ _))
          rw [Real.dist_eq] at h
          linarith [(abs_lt.mp h).2]
        have hinner : ⟪gradient ψ' (y s), b (y s) (v s)⟫ = ⟪b (y s) (v s), gradient ψ' (y s)⟫ :=
          real_inner_comm _ _
        have hpt : -(G x₀ + ε) ≤
            f (y s) (v s) - lam * ψ' (y s) + ⟪gradient ψ' (y s), b (y s) (v s)⟫ := by
          dsimp only [G] at hGs
          linarith
        have hmul := mul_le_mul_of_nonneg_left hpt (Real.exp_pos (-lam * s)).le
        linarith
      rw [intervalIntegral.integral_const_mul] at hmono
      have hexp_mul : Real.exp (-lam * t) * ψ' (y t) ≤ Real.exp (-lam * t) * u (y t) :=
        mul_le_mul_of_nonneg_left hψ'_yt (Real.exp_pos _).le
      linarith
    -- Apply DPP (`discountedValue_dpp`) and `le_csInf`.
    have hdpp := discountedValue_dpp hlam hf_cont hf_bound hex x₀ ht_pos.le
    obtain ⟨y₀, hy₀⟩ := hex x₀ (fun _ => a₀) measurable_const
    have hne_rhs : {r' : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v ∧ IsControlledTrajectory b x₀ v y ∧
        r' = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
          Real.exp (-lam * t) * u (y t)}.Nonempty :=
      ⟨_, fun _ => a₀, y₀, measurable_const, hy₀, rfl⟩
    have hinf_ge : u x₀ - (G x₀ + ε) * (∫ s in (0 : ℝ)..t, Real.exp (-lam * s)) ≤ u x₀ := by
      change _ ≤ discountedValue b lam f x₀
      rw [hdpp]
      exact le_csInf hne_rhs (by rintro _ ⟨v, y, hv, hy, rfl⟩; exact hlow v y hv hy)
    have hint_pos : 0 < ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) :=
      intervalIntegral.integral_pos ht_pos
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        (fun s _ => (Real.exp_pos _).le) ⟨0, Set.left_mem_Icc.mpr ht_pos.le, Real.exp_pos _⟩
    have hprod_nn : 0 ≤ (G x₀ + ε) * (∫ s in (0 : ℝ)..t, Real.exp (-lam * s)) := by linarith
    exact nonneg_of_mul_nonneg_left hprod_nn hint_pos

end PDEBase.Control
