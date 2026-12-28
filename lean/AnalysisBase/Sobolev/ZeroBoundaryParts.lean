/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# Integration by parts with zero boundary values

On an arbitrary open set `Ω`, with no boundary regularity:

* `integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule`: integration by parts of a function
  of `W^{1,1}_0(Ω)` against a bounded Lipschitz function. Both sides are continuous linear
  functionals of `v ∈ W^{1,1}(Ω)`, and they agree on test functions by Mathlib's integration by
  parts for Lipschitz functions.
* `integral_value_mul_lineDeriv_eq_neg_of_continuousOn_closure`: the same for a function continuous
  on `closure Ω` and vanishing on `∂Ω` (bounded `Ω`).
* `integral_norm_gradient_sq_eq_neg_integral_value_mul_laplacian`: `∫ |∇u|² = -∫ u Δu` on
  `W^{2,2}(Ω)` whose first-order part is in `W^{1,2}_0(Ω)`, by density of test functions.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Distributions Gradient

namespace AnalysisBase.Sobolev

section Aux

variable {X : Type*} [MeasurableSpace X] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- Pairing of `L¹` with a bounded measurable function is continuous. -/
private theorem continuous_integral_inner_lp {ν : Measure X} {H : X → F}
    (hH : AEStronglyMeasurable H ν) {M : ℝ} (hM : ∀ x, ‖H x‖ ≤ M) :
    Continuous fun f : Lp F 1 ν => ∫ x, ⟪f x, H x⟫_ℝ ∂ν := by
  set N : ℝ := max M 0 with hN
  have N0 : 0 ≤ N := le_max_right _ _
  have hN' : ∀ x, ‖H x‖ ≤ N := fun x => (hM x).trans (le_max_left _ _)
  have hpt : ∀ (f : Lp F 1 ν) x, ‖⟪f x, H x⟫_ℝ‖ ≤ N * ‖f x‖ := by
    intro f x
    calc ‖⟪f x, H x⟫_ℝ‖ ≤ ‖f x‖ * ‖H x‖ := norm_inner_le_norm _ _
      _ ≤ ‖f x‖ * N := by gcongr; exact hN' x
      _ = N * ‖f x‖ := mul_comm _ _
  have hint : ∀ f : Lp F 1 ν, Integrable (fun x => ⟪f x, H x⟫_ℝ) ν := by
    intro f
    exact Integrable.mono' ((L1.integrable_coeFn f).norm.const_mul N)
      ((Lp.aestronglyMeasurable f).inner hH) (ae_of_all _ fun x => hpt f x)
  have hbound : ∀ g : Lp F 1 ν, ‖∫ x, ⟪g x, H x⟫_ℝ ∂ν‖ ≤ N * ‖g‖ := by
    intro g
    calc ‖∫ x, ⟪g x, H x⟫_ℝ ∂ν‖ ≤ ∫ x, ‖⟪g x, H x⟫_ℝ‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, N * ‖g x‖ ∂ν :=
        integral_mono (hint g).norm ((L1.integrable_coeFn g).norm.const_mul N) fun x => hpt g x
      _ = N * ‖g‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]
  have hlip : LipschitzWith N.toNNReal (fun f : Lp F 1 ν => ∫ x, ⟪f x, H x⟫_ℝ ∂ν) := by
    refine LipschitzWith.of_dist_le_mul fun f f' => ?_
    have hsub : (∫ x, ⟪f x, H x⟫_ℝ ∂ν) - ∫ x, ⟪f' x, H x⟫_ℝ ∂ν =
        ∫ x, ⟪(f - f') x, H x⟫_ℝ ∂ν := by
      rw [← integral_sub (hint f) (hint f')]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f f'] with x hx
      rw [hx, Pi.sub_apply, inner_sub_left]
    rw [Real.dist_eq, ← Real.norm_eq_abs, hsub, dist_eq_norm, Real.coe_toNNReal _ N0]
    exact hbound _
  exact hlip.continuous

end Aux

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Integration by parts against a test function. -/
private theorem testFunction_identity (φ : 𝓓(Omega, ℝ)) {g : E → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) (e : E) :
    ∫ x in (Omega : Set E), φ x * lineDeriv ℝ g x e ∂mu =
      -∫ x in (Omega : Set E), ⟪∇ (φ : E → ℝ) x, e⟫_ℝ * g x ∂mu := by
  have h1 : ∀ x, x ∉ (Omega : Set E) → φ x * lineDeriv ℝ g x e = 0 := fun x hx => by
    rw [φ.zero_on_compl (show x ∈ (Omega : Set E)ᶜ from hx)]; simp
  have h2 : ∀ x, x ∉ (Omega : Set E) → ⟪∇ (φ : E → ℝ) x, e⟫_ℝ * g x = 0 := fun x hx => by
    have : x ∉ tsupport (φ : E → ℝ) := fun h => hx (φ.tsupport_subset h)
    simp [gradient, fderiv_of_notMem_tsupport ℝ this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2]
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport φ.contDiff
    (by simp)
  have hdiff : Differentiable ℝ (φ : E → ℝ) := φ.contDiff.differentiable (by simp)
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := mu) hg hD φ.hasCompactSupport e
  have e1 : ∀ x, lineDeriv ℝ (φ : E → ℝ) x (-e) = -⟪∇ (φ : E → ℝ) x, e⟫_ℝ := by
    intro x
    rw [(hdiff x).lineDeriv_eq_fderiv]
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  simp_rw [e1] at key
  calc ∫ x, φ x * lineDeriv ℝ g x e ∂mu = ∫ x, lineDeriv ℝ g x e * φ x ∂mu := by
        simp_rw [mul_comm]
    _ = ∫ x, -⟪∇ (φ : E → ℝ) x, e⟫_ℝ * g x ∂mu := key
    _ = -∫ x, ⟪∇ (φ : E → ℝ) x, e⟫_ℝ * g x ∂mu := by
        simp only [neg_mul, integral_neg]

/-- For `v ∈ W^{1,1}_0(Ω)`, a bounded Lipschitz `g` and a direction `e`,
`∫_Ω v ∂_e g = -∫_Ω (∂_e v) g`. -/
theorem integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule
    {v : W1p mu Omega 1} (hv : v ∈ w1p0Submodule mu Omega 1) {g : E → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (e : E) :
    ∫ x in (Omega : Set E), TauCeti.W1p.value v x * lineDeriv ℝ g x e ∂mu =
      -∫ x in (Omega : Set E), ⟪TauCeti.W1p.gradient v x, e⟫_ℝ * g x ∂mu := by
  have hgc : Continuous g := hg.continuous
  have hb : ∀ x, ‖lineDeriv ℝ g x e‖ ≤ K * ‖e‖ := fun x =>
    norm_lineDeriv_le_of_lipschitz ℝ hg
  have hm1 : AEStronglyMeasurable (fun x => lineDeriv ℝ g x e) (mu.restrict (Omega : Set E)) :=
    (stronglyMeasurable_lineDeriv hgc).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x => g x • e) (mu.restrict (Omega : Set E)) :=
    hgc.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hb2 : ∀ x, ‖g x • e‖ ≤ M * ‖e‖ := fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _)
  have c1 := continuous_integral_inner_lp hm1 hb
  have c2 := continuous_integral_inner_lp hm2 hb2
  have hcl : IsClosed {v : W1p mu Omega 1 |
      ∫ x in (Omega : Set E), TauCeti.W1p.value v x * lineDeriv ℝ g x e ∂mu =
        -∫ x in (Omega : Set E), ⟪TauCeti.W1p.gradient v x, e⟫_ℝ * g x ∂mu} := by
    refine isClosed_eq ?_ ?_
    · refine (c1.comp (TauCeti.W1p.valueL (mu := mu) (Omega := Omega) (p := 1)).continuous).congr
        fun v => ?_
      simp only [Function.comp_apply, TauCeti.W1p.valueL_apply, Real.inner_apply]
    · refine (c2.comp (TauCeti.W1p.gradientL (mu := mu) (Omega := Omega) (p := 1)).continuous
        |>.neg).congr fun v => ?_
      change -(∫ x, ⟪(TauCeti.W1p.gradient v) x, g x • e⟫_ℝ ∂(mu.restrict (Omega : Set E))) = _
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [real_inner_smul_right]
      rw [mul_comm]
  refine TauCeti.w1p0Submodule_subset_of_isClosed hcl (fun φ => ?_) hv
  have hval : ∀ᵐ x ∂(mu.restrict (Omega : Set E)),
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ mu Omega 1 φ) x = φ x := by
    rw [TauCeti.W1p.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae 1 φ
  have hgr : ∀ᵐ x ∂(mu.restrict (Omega : Set E)),
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 1 φ) x = ∇ (φ : E → ℝ) x := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 1 φ
  change _ = _
  have e1 : ∫ x in (Omega : Set E),
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ mu Omega 1 φ) x * lineDeriv ℝ g x e ∂mu =
      ∫ x in (Omega : Set E), φ x * lineDeriv ℝ g x e ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [hval] with x hx
    rw [hx]
  have e2 : ∫ x in (Omega : Set E),
      ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 1 φ) x, e⟫_ℝ * g x ∂mu =
      ∫ x in (Omega : Set E), ⟪∇ (φ : E → ℝ) x, e⟫_ℝ * g x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [hgr] with x hx
    rw [hx]
  rw [e1, e2]
  exact testFunction_identity φ hg e

/-- The same for `v ∈ W^{1,1}(Ω)` on a bounded `Ω` that agrees a.e. with a function continuous on
`closure Ω` and zero on `∂Ω`. -/
theorem integral_value_mul_lineDeriv_eq_neg_of_continuousOn_closure
    (hb : Bornology.IsBounded (Omega : Set E)) {v : W1p mu Omega 1} {f : E → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set E))) (hf0 : ∀ x ∈ frontier (Omega : Set E), f x = 0)
    (hvf : TauCeti.W1p.value v =ᵐ[mu.restrict Omega] f) {g : E → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (e : E) :
    ∫ x in (Omega : Set E), TauCeti.W1p.value v x * lineDeriv ℝ g x e ∂mu =
      -∫ x in (Omega : Set E), ⟪TauCeti.W1p.gradient v x, e⟫_ℝ * g x ∂mu :=
  integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule
    (TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.one_ne_top hb hf hf0 hvf)
    hg hgM e

/-- The identity `∫ |∇w|² = -∫ w tr G` for `w ∈ W^{1,2}_0(Ω)` whose gradient has weak derivative
`G`. -/
private theorem integral_norm_gradient_sq_aux {w : W1p mu Omega 2}
    (hw : w ∈ w1p0Submodule mu Omega 2) (G : Lp (E →L[ℝ] E) 2 (mu.restrict (Omega : Set E)))
    (hG : TauCeti.HasWeakFDerivOn mu Omega ⇑(TauCeti.W1p.gradient w) ⇑G) :
    ∫ x in (Omega : Set E), ‖TauCeti.W1p.gradient w x‖ ^ 2 ∂mu =
      -∫ x in (Omega : Set E), TauCeti.W1p.value w x * LinearMap.trace ℝ E (G x) ∂mu := by
  have : FiniteDimensional ℝ (E →L[ℝ] E) :=
    LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E))
  let trL : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))
  let T : Lp ℝ 2 (mu.restrict (Omega : Set E)) := trL.compLp G
  have hT : T =ᵐ[mu.restrict (Omega : Set E)] fun x => trL (G x) := trL.coeFn_compLp' G
  let Φ : W1p mu Omega 2 → ℝ := fun z =>
    ⟪TauCeti.W1p.gradient z, TauCeti.W1p.gradient w⟫_ℝ + ⟪TauCeti.W1p.value z, T⟫_ℝ
  have hΦ : Continuous Φ :=
    ((TauCeti.W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).continuous.inner
      continuous_const).add
    ((TauCeti.W1p.valueL (mu := mu) (Omega := Omega) (p := 2)).continuous.inner continuous_const)
  have hcl : IsClosed {z : W1p mu Omega 2 | Φ z = 0} := isClosed_eq hΦ continuous_const
  have key : Φ w = 0 := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed hcl (fun φ => ?_) hw
    have hval : ∀ᵐ x ∂(mu.restrict (Omega : Set E)),
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) x = φ x := by
      rw [TauCeti.W1p.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae 2 φ
    have hgr : ∀ᵐ x ∂(mu.restrict (Omega : Set E)),
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) x = ∇ (φ : E → ℝ) x := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
    change Φ _ = 0
    have c1 : ∫ x, ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient w x⟫_ℝ ∂mu =
        ∫ x in (Omega : Set E), ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient w x⟫_ℝ ∂mu := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have : x ∉ tsupport (φ : E → ℝ) := fun h => hx (φ.tsupport_subset h)
      simp [gradient, fderiv_of_notMem_tsupport ℝ this]
    have c2 : ∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (G x) ∂mu =
        ∫ x in (Omega : Set E), (φ : E → ℝ) x • LinearMap.trace ℝ E (G x) ∂mu := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [φ.zero_on_compl (show x ∈ (Omega : Set E)ᶜ from hx)]; simp
    have a1 : ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ),
        TauCeti.W1p.gradient w⟫_ℝ =
        ∫ x, ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient w x⟫_ℝ ∂mu := by
      rw [MeasureTheory.L2.inner_def, c1]
      refine integral_congr_ae ?_
      filter_upwards [hgr] with x hx
      rw [hx]
    have a2 : ⟪TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ), T⟫_ℝ =
        ∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (G x) ∂mu := by
      rw [MeasureTheory.L2.inner_def, c2]
      refine integral_congr_ae ?_
      filter_upwards [hval, hT] with x hx hx'
      rw [hx, hx', Real.inner_apply, smul_eq_mul]
      rfl
    have := hasWeakFDerivOn_integral_inner_gradient_eq_neg_integral_smul_trace hG φ
    change _ + _ = 0
    rw [a1, a2, this]
    ring
  have key' : ⟪TauCeti.W1p.gradient w, TauCeti.W1p.gradient w⟫_ℝ +
      ⟪TauCeti.W1p.value w, T⟫_ℝ = 0 := key
  have b1 : ⟪TauCeti.W1p.gradient w, TauCeti.W1p.gradient w⟫_ℝ =
      ∫ x in (Omega : Set E), ‖TauCeti.W1p.gradient w x‖ ^ 2 ∂mu := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact real_inner_self_eq_norm_sq _
  have b2 : ⟪TauCeti.W1p.value w, T⟫_ℝ =
      ∫ x in (Omega : Set E), TauCeti.W1p.value w x * LinearMap.trace ℝ E (G x) ∂mu := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hT] with x hx
    rw [hx, Real.inner_apply]
    rfl
  rw [← b1, ← b2]
  linarith

/-- For `u ∈ W^{2,2}(Ω)` whose first-order part lies in `W^{1,2}_0(Ω)`,
`∫_Ω |∇u|² = -∫_Ω u Δu`, with `Δu` the trace of the weak Hessian. -/
theorem integral_norm_gradient_sq_eq_neg_integral_value_mul_laplacian
    (u : Wkp mu Omega 2 2)
    (hu : TauCeti.Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega 2) :
    ∫ x in (Omega : Set E), ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ ^ 2 ∂mu =
      -∫ x in (Omega : Set E),
        TauCeti.Wkp.value 2 u x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂mu := by
  have hfo : TauCeti.Wkp.firstOrder 1 u = TauCeti.Wkp.lowerOrder 1 u :=
    (TauCeti.Wkp.firstOrder_succ 0 u).trans (TauCeti.Wkp.firstOrder_zero _)
  have hG : TauCeti.HasWeakFDerivOn mu Omega
      ⇑(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
      ⇑(TauCeti.Wkp.iteratedGradient 1 u) := by
    have h := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (mu := mu) (Omega := Omega) (p := 2)
      0 u
    rw [TauCeti.Wkp.iteratedGradient_zero] at h
    rw [hfo]
    exact h
  have := integral_norm_gradient_sq_aux hu (TauCeti.Wkp.iteratedGradient 1 u) hG
  rw [TauCeti.Wkp.value_firstOrder] at this
  exact this

end

end AnalysisBase.Sobolev
