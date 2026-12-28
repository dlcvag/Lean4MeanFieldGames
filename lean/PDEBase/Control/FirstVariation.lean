/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.EnvelopeTheorems
import AnalysisBase.Sobolev.IntervalWeakDerivative
import PDEBase.Control.ActionValueBasics
import PDEBase.Control.TonelliExistence
import PDEBase.Control.DynamicProgramming

/-!
# First variation of a Tonelli problem

For a minimizer `ω ∈ L^r(t, T; E)` of the action of `PDEBase.Control.ActionValueBasics` we prove
the first-order conditions (Clarke, *Optimization and Nonsmooth Analysis*, Chapter 2 and
*Functional Analysis and Optimal Control*; Buttazzo–Giaquinta–Hildebrandt, *One-dimensional
Variational Problems*, Chapter 4; Cannarsa–Sinestrari, *Semiconcave Functions, Hamilton–Jacobi
Equations, and Optimal Control*, Section 6.3; Evans, *Partial Differential Equations*,
Section 8.2.2, Theorem 4, p. 473):

* the growth `‖∂ᵥL x v‖ ≤ CD (1 + ‖v‖ ^ r)` of the velocity gradient of a convex Lagrangian;
* differentiation under the integral of the running cost along a `C¹` variation
  (`PDEBase.Control.hasFDerivAt_running`, `PDEBase.Control.hasDerivAt_running`);
* the Euler–Lagrange equation in integrated form (`PDEBase.Control.euler_lagrange_weak`);
* the Lipschitz momentum, by the du Bois-Reymond lemma coordinatewise
  (`PDEBase.Control.momentum_exists`);
* the momentum is a supergradient of the value function at every point of the optimal path
  (`PDEBase.Control.superdifferential`);
* the speed bound (`PDEBase.Control.speed_bound`), and the resulting unconditional Lipschitz
  continuity of the value function in time (`PDEBase.Control.value_time_lipschitz_of_speed`).

## Implementation notes

`∂ₓL`, `∂ᵥL` and `∂ₓc` are gradients (`gradient`), well defined since `L` and `c` are `C¹`
(`IsSmooth`). Integrability of all integrands is derived from the growth bounds before an integral
is used. The variation of the path is parametrized by a vector `k` in a normed space `P`
(`ε ∈ ℝ` for the Euler–Lagrange equation, `k ∈ E` for the superdifferential), so that one
differentiation under the integral gives both the Gateaux and the Fréchet statements.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

variable {d : ℕ}

/-! ### Gradients of the Lagrangian and of the reward -/

/-- The position gradient `∂ₓc x s` of the reward. -/
def Dxc (c : Euc d → ℝ → ℝ) (x : Euc d) (s : ℝ) : Euc d := gradient (fun y => c y s) x

/-- Differentiability hypotheses: `L` is `C¹` on `E × E`, `c (·, s)` is differentiable, and its
gradient is continuous on `E × ℝ`. -/
structure IsSmooth (L : Euc d → Euc d → ℝ) (c : Euc d → ℝ → ℝ) : Prop where
  L_contDiff : ContDiff ℝ 1 (Function.uncurry L)
  c_diff : ∀ s, Differentiable ℝ (fun x => c x s)
  c_grad_cont : Continuous (fun z : Euc d × ℝ => gradient (fun x => c x z.2) z.1)

section Gradients

variable {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {r : ℝ} {a b B A M Ac : ℝ}

lemma IsSmooth.hasFDerivAt_uncurry (hs : IsSmooth L c) (z : Euc d × Euc d) :
    HasFDerivAt (Function.uncurry L) (fderiv ℝ (Function.uncurry L) z) z :=
  ((hs.L_contDiff.differentiable (by norm_num)) z).hasFDerivAt

lemma IsSmooth.fderiv_left (hs : IsSmooth L c) (x v : Euc d) :
    fderiv ℝ (fun y => L y v) x =
      (fderiv ℝ (Function.uncurry L) (x, v)).comp (ContinuousLinearMap.inl ℝ (Euc d) (Euc d)) := by
  have h : HasFDerivAt (fun y => L y v)
      ((fderiv ℝ (Function.uncurry L) (x, v)).comp
        (ContinuousLinearMap.inl ℝ (Euc d) (Euc d))) x :=
    HasFDerivAt.comp (f := fun e : Euc d => (e, v)) x (hs.hasFDerivAt_uncurry (x, v))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)
  exact h.fderiv

lemma IsSmooth.fderiv_right (hs : IsSmooth L c) (x v : Euc d) :
    fderiv ℝ (L x) v =
      (fderiv ℝ (Function.uncurry L) (x, v)).comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc d)) := by
  have h : HasFDerivAt (L x)
      ((fderiv ℝ (Function.uncurry L) (x, v)).comp
        (ContinuousLinearMap.inr ℝ (Euc d) (Euc d))) v :=
    HasFDerivAt.comp (f := fun e : Euc d => (x, e)) v (hs.hasFDerivAt_uncurry (x, v))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)
  exact h.fderiv

lemma IsSmooth.differentiableAt_right (hs : IsSmooth L c) (x v : Euc d) :
    DifferentiableAt ℝ (L x) v :=
  (HasFDerivAt.comp (f := fun e : Euc d => (x, e)) v (hs.hasFDerivAt_uncurry (x, v))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)).differentiableAt

lemma IsSmooth.inner_DxL (hs : IsSmooth L c) (x v k : Euc d) :
    inner ℝ (DxL L x v) k = fderiv ℝ (Function.uncurry L) (x, v) (k, 0) := by
  unfold DxL
  rw [inner_gradient_left, hs.fderiv_left]
  simp

lemma IsSmooth.inner_DvL (hs : IsSmooth L c) (x v w : Euc d) :
    inner ℝ (DvL L x v) w = fderiv ℝ (Function.uncurry L) (x, v) (0, w) := by
  unfold DvL
  rw [inner_gradient_left, hs.fderiv_right]
  simp

/-- The differential of `L` in terms of the two gradients. -/
lemma IsSmooth.fderiv_uncurry_apply (hs : IsSmooth L c) (x v k w : Euc d) :
    fderiv ℝ (Function.uncurry L) (x, v) (k, w) =
      inner ℝ (DxL L x v) k + inner ℝ (DvL L x v) w := by
  have e : ((k, w) : Euc d × Euc d) = (k, 0) + (0, w) := by simp
  rw [e, map_add, hs.inner_DxL, hs.inner_DvL]

lemma IsSmooth.continuous_DxL (hs : IsSmooth L c) :
    Continuous (fun z : Euc d × Euc d => DxL L z.1 z.2) := by
  have h : (fun z : Euc d × Euc d => DxL L z.1 z.2) = fun z =>
      (InnerProductSpace.toDual ℝ (Euc d)).symm
        ((fderiv ℝ (Function.uncurry L) z).comp (ContinuousLinearMap.inl ℝ (Euc d) (Euc d))) := by
    funext z
    unfold DxL gradient
    rw [hs.fderiv_left]
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
    ((hs.L_contDiff.continuous_fderiv (by norm_num)).clm_comp continuous_const)

lemma IsSmooth.continuous_DvL (hs : IsSmooth L c) :
    Continuous (fun z : Euc d × Euc d => DvL L z.1 z.2) := by
  have h : (fun z : Euc d × Euc d => DvL L z.1 z.2) = fun z =>
      (InnerProductSpace.toDual ℝ (Euc d)).symm
        ((fderiv ℝ (Function.uncurry L) z).comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc d))) := by
    funext z
    unfold DvL gradient
    rw [hs.fderiv_right]
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
    ((hs.L_contDiff.continuous_fderiv (by norm_num)).clm_comp continuous_const)

lemma norm_gradient_eq (f : Euc d → ℝ) (x : Euc d) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

lemma norm_DxL_le (hL : IsTonelli r L a b B A) (x v : Euc d) : ‖DxL L x v‖ ≤ A := by
  unfold DxL
  rw [norm_gradient_eq]
  refine norm_fderiv_le_of_lip' ℝ hL.A_nonneg (Eventually.of_forall fun y => ?_)
  have := hL.lipschitz y x v
  simpa [Real.norm_eq_abs] using this

lemma norm_Dxc_le (hc : IsReward c M Ac) (hAc : 0 ≤ Ac) (x : Euc d) (s : ℝ) :
    ‖Dxc c x s‖ ≤ Ac := by
  unfold Dxc
  rw [norm_gradient_eq]
  refine norm_fderiv_le_of_lip' ℝ hAc (Eventually.of_forall fun y => ?_)
  have := hc.lipschitz y x s
  simpa [Real.norm_eq_abs] using this

/-! ### Growth of the velocity gradient -/

lemma rpow_add_le_two {p : ℝ} (hp : 0 ≤ p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have h1 : x + y ≤ 2 * max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (by positivity) h1 hp
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)] at h2
  have h3 : max x y ^ p ≤ x ^ p + y ^ p := by
    have := Real.rpow_nonneg hx p
    have := Real.rpow_nonneg hy p
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (x + y) ^ p ≤ 2 ^ p * max x y ^ p := h2
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma one_add_two_mul_rpow_le {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) :
    (1 + 2 * s) ^ p ≤ 3 ^ p * (1 + s ^ p) := by
  have h1 : 1 + 2 * s ≤ 3 * max 1 s := by
    rcases le_total 1 s with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (1 + 2 * s) ^ p ≤ (3 * max 1 s) ^ p := Real.rpow_le_rpow (by positivity) h1 hp
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left zero_le_one)] at h2
  have h3 : max 1 s ^ p ≤ 1 + s ^ p := by
    have := Real.rpow_nonneg hs p
    rcases le_total 1 s with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, Real.one_rpow]; linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- **Growth of `∂ᵥL`.** A convex `C¹` Lagrangian with the growth `a ‖v‖ ^ r - b ≤ L ≤
B (1 + ‖v‖ ^ r)` has `‖∂ᵥL x v‖ ≤ CD (1 + ‖v‖ ^ r)`. -/
theorem norm_DvL_le (hL : IsTonelli r L a b B A) (hs : IsSmooth L c) :
    ∃ CD : ℝ, 0 < CD ∧ ∀ x v : Euc d, ‖DvL L x v‖ ≤ CD * (1 + ‖v‖ ^ r) := by
  have hr := hL.one_lt
  have hr0 : 0 ≤ r := by linarith
  have hB := hL.B_pos
  have hb := hL.b_pos
  have hP : (0 : ℝ) < 3 ^ r := by positivity
  refine ⟨B + B * 3 ^ r + b, by positivity, fun x v => ?_⟩
  set D := DvL L x v with hDdef
  set s := ‖v‖ with hsdef
  have hs0 : 0 ≤ s := norm_nonneg v
  have hsr : 0 ≤ s ^ r := Real.rpow_nonneg hs0 r
  by_cases hD0 : D = 0
  · rw [hD0, norm_zero]; positivity
  have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD0
  set w : Euc d := ((1 + s) / ‖D‖) • D with hw
  have htan : L x v + inner ℝ D (v + w - v) ≤ L x (v + w) :=
    AnalysisBase.Convex.tangent_inequality (hL.convex x) (hs.differentiableAt_right x v) (v + w)
  have hin : inner ℝ D (v + w - v) = (1 + s) * ‖D‖ := by
    rw [add_sub_cancel_left, hw, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hwn : ‖w‖ = 1 + s := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  have hvw : ‖v + w‖ ≤ 1 + 2 * s := by
    refine (norm_add_le _ _).trans ?_
    rw [hwn]; linarith
  have hup := hL.upper x (v + w)
  have hlow := hL.lower x v
  have ha := hL.a_pos
  have hp1 : ‖v + w‖ ^ r ≤ (1 + 2 * s) ^ r := Real.rpow_le_rpow (norm_nonneg _) hvw hr0
  have hp2 := one_add_two_mul_rpow_le (p := r) hr0 hs0
  have h3 : (1 + s) * ‖D‖ ≤ B * (1 + 3 ^ r * (1 + s ^ r)) + b := by
    have : 0 ≤ a * s ^ r := by positivity
    nlinarith
  have h4 : ‖D‖ ≤ (1 + s) * ‖D‖ := le_mul_of_one_le_left hDn.le (by linarith)
  nlinarith [mul_nonneg hB.le hsr, mul_nonneg hb.le hsr, mul_nonneg (mul_nonneg hB.le hP.le) hsr]

end Gradients

/-! ### Differentiation under the integral -/

section Running

variable {r T t : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {a b B A M Ac : ℝ}

lemma aesm_of_continuousOn {β : Type*} [NormedAddCommGroup β]
    {f : ℝ → β} (hf : ContinuousOn f (Icc t T)) :
    AEStronglyMeasurable f (volume.restrict (Ioc t T)) :=
  (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

/-- **Differentiation under the integral.** Let `γ` be continuous, `ω` admissible and
`Φ, Ψ : ℝ → (P →L E)` continuous on `[t, T]`. The running cost along the variation
`(γ + Φ k, ω + Ψ k)` of the pair (path, velocity), `k ∈ P`, is Fréchet differentiable at `k = 0`,
with derivative `k ↦ ∫ ⟪∂ₓL - ∂ₓc, Φ k⟫ + ⟪∂ᵥL, Ψ k⟫`. -/
theorem hasFDerivAt_running {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac) (hs : IsSmooth L c)
    (htT : t ≤ T) (h : Admissible r T t ω) {γ : ℝ → Euc d} (hγ : ContinuousOn γ (Icc t T))
    {Φ Ψ : ℝ → P →L[ℝ] Euc d} (hΦ : ContinuousOn Φ (Icc t T)) (hΨ : ContinuousOn Ψ (Icc t T)) :
    ∃ D : P →L[ℝ] ℝ,
      HasFDerivAt (fun k : P => ∫ s in Ioc t T,
        (L (γ s + Φ s k) (ω s + Ψ s k) - c (γ s + Φ s k) s)) D 0 ∧
      ∀ k : P, D k = ∫ s in Ioc t T,
        (inner ℝ (DxL L (γ s) (ω s) - Dxc c (γ s) s) (Φ s k) +
          inner ℝ (DvL L (γ s) (ω s)) (Ψ s k)) := by
  have hr := hL.one_lt
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨CD, hCD, hD⟩ := norm_DvL_le hL hs
  obtain ⟨k1, hk1⟩ := (isCompact_Icc (a := t) (b := T)).exists_bound_of_continuousOn hΦ
  obtain ⟨k2, hk2⟩ := (isCompact_Icc (a := t) (b := T)).exists_bound_of_continuousOn hΨ
  have hk1₀ : 0 ≤ k1 := (norm_nonneg _).trans (hk1 t ⟨le_rfl, htT⟩)
  have hk2₀ : 0 ≤ k2 := (norm_nonneg _).trans (hk2 t ⟨le_rfl, htT⟩)
  set μ : Measure ℝ := volume.restrict (Ioc t T) with hμ
  have hae : ∀ {q : ℝ → Prop}, (∀ s ∈ Icc t T, q s) → ∀ᵐ s ∂μ, q s := fun h =>
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => h s (Ioc_subset_Icc_self hs)
  have hωI : Integrable ω μ := admissible_integrableOn hr h
  have hpow : Integrable (fun s => ‖ω s‖ ^ r) μ := admissible_integrableOn_rpow hr h
  have hγm : AEStronglyMeasurable γ μ := aesm_of_continuousOn hγ
  have hΦm : AEStronglyMeasurable Φ μ := aesm_of_continuousOn hΦ
  have hΨm : AEStronglyMeasurable Ψ μ := aesm_of_continuousOn hΨ
  have hΦk : ∀ k : P, AEStronglyMeasurable (fun s => Φ s k) μ := fun k =>
    aesm_of_continuousOn (hΦ.clm_apply continuousOn_const)
  have hΨk : ∀ k : P, AEStronglyMeasurable (fun s => Ψ s k) μ := fun k =>
    aesm_of_continuousOn (hΨ.clm_apply continuousOn_const)
  let F : P → ℝ → ℝ := fun k s => L (γ s + Φ s k) (ω s + Ψ s k) - c (γ s + Φ s k) s
  let F' : P → ℝ → P →L[ℝ] ℝ := fun k s =>
    (innerSL ℝ (DxL L (γ s + Φ s k) (ω s + Ψ s k) - Dxc c (γ s + Φ s k) s)).comp (Φ s) +
      (innerSL ℝ (DvL L (γ s + Φ s k) (ω s + Ψ s k))).comp (Ψ s)
  have hFm : ∀ k, AEStronglyMeasurable (F k) μ := fun k =>
    (hL.cont.comp_aestronglyMeasurable₂ (hγm.add (hΦk k))
      (hωI.aestronglyMeasurable.add (hΨk k))).sub
      (hc.cont.comp_aestronglyMeasurable₂ (hγm.add (hΦk k)) aestronglyMeasurable_id)
  have hF'm : AEStronglyMeasurable (F' 0) μ := by
    have hu : AEStronglyMeasurable (fun s => DxL L (γ s + Φ s 0) (ω s + Ψ s 0)) μ :=
      Continuous.comp_aestronglyMeasurable₂ (g := DxL L) hs.continuous_DxL
        (hγm.add (hΦk 0)) (hωI.aestronglyMeasurable.add (hΨk 0))
    have hw : AEStronglyMeasurable (fun s => Dxc c (γ s + Φ s 0) s) μ :=
      Continuous.comp_aestronglyMeasurable₂ (g := Dxc c) hs.c_grad_cont
        (hγm.add (hΦk 0)) aestronglyMeasurable_id
    have hv : AEStronglyMeasurable (fun s => DvL L (γ s + Φ s 0) (ω s + Ψ s 0)) μ :=
      Continuous.comp_aestronglyMeasurable₂ (g := DvL L) hs.continuous_DvL
        (hγm.add (hΦk 0)) (hωI.aestronglyMeasurable.add (hΨk 0))
    have h1 : AEStronglyMeasurable
        (fun s => innerSL ℝ (DxL L (γ s + Φ s 0) (ω s + Ψ s 0) - Dxc c (γ s + Φ s 0) s)) μ :=
      (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable (hu.sub hw)
    have h2 : AEStronglyMeasurable
        (fun s => innerSL ℝ (DvL L (γ s + Φ s 0) (ω s + Ψ s 0))) μ :=
      (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hv
    exact (ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.compL ℝ P (Euc d) ℝ)
      h1 hΦm).add
      (ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.compL ℝ P (Euc d) ℝ)
        h2 hΨm)
  have hF0 : Integrable (F 0) μ := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).1
      (intervalIntegrable_running hL hc htT h hγ)
    have e : F 0 = fun s => L (γ s) (ω s) - c (γ s) s := by funext s; simp [F]
    rw [e]; exact this
  set bnd : ℝ → ℝ := fun s => ((A + Ac) * k1 + k2 * CD * (1 + 2 ^ r * k2 ^ r)) +
    (k2 * CD * 2 ^ r) * ‖ω s‖ ^ r with hbnd
  have hbnd_int : Integrable bnd μ := (integrable_const _).add (hpow.const_mul _)
  have hbound : ∀ᵐ s ∂μ, ∀ k ∈ Metric.ball (0 : P) 1, ‖F' k s‖ ≤ bnd s := by
    refine hae fun s hsI k hk => ?_
    have hk1' : ‖k‖ ≤ 1 := (mem_ball_zero_iff.1 hk).le
    have hΨk' : ‖Ψ s k‖ ≤ k2 :=
      ((Ψ s).le_opNorm k).trans (by nlinarith [hk2 s hsI, norm_nonneg k, norm_nonneg (Ψ s)])
    have hv : ‖ω s + Ψ s k‖ ≤ ‖ω s‖ + k2 := (norm_add_le _ _).trans (by linarith)
    have hvp : ‖ω s + Ψ s k‖ ^ r ≤ 2 ^ r * (‖ω s‖ ^ r + k2 ^ r) :=
      (Real.rpow_le_rpow (norm_nonneg _) hv hr0).trans (rpow_add_le_two hr0 (norm_nonneg _) hk2₀)
    have hDv : ‖DvL L (γ s + Φ s k) (ω s + Ψ s k)‖ ≤ CD * (1 + 2 ^ r * (‖ω s‖ ^ r + k2 ^ r)) :=
      (hD _ _).trans (mul_le_mul_of_nonneg_left (by linarith) hCD.le)
    have hxy : ‖DxL L (γ s + Φ s k) (ω s + Ψ s k) - Dxc c (γ s + Φ s k) s‖ ≤ A + Ac :=
      (norm_sub_le _ _).trans (add_le_add (norm_DxL_le hL _ _) (norm_Dxc_le hc hAc _ _))
    have m1 : ‖(innerSL ℝ (DxL L (γ s + Φ s k) (ω s + Ψ s k) - Dxc c (γ s + Φ s k) s)).comp
        (Φ s)‖ ≤ (A + Ac) * k1 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul hxy (hk1 s hsI) (norm_nonneg _)
        (by linarith [norm_nonneg (DxL L (γ s + Φ s k) (ω s + Ψ s k) -
          Dxc c (γ s + Φ s k) s)])
    have m2 : ‖(innerSL ℝ (DvL L (γ s + Φ s k) (ω s + Ψ s k))).comp (Ψ s)‖ ≤
        CD * (1 + 2 ^ r * (‖ω s‖ ^ r + k2 ^ r)) * k2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul hDv (hk2 s hsI) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    have e : bnd s = (A + Ac) * k1 + CD * (1 + 2 ^ r * (‖ω s‖ ^ r + k2 ^ r)) * k2 := by
      simp only [hbnd]; ring
    rw [e]
    exact add_le_add m1 m2
  have hdiff : ∀ s, ∀ k : P, HasFDerivAt (fun k' => F k' s) (F' k s) k := by
    intro s k
    have hpt : HasFDerivAt (fun k' : P => (γ s + Φ s k', ω s + Ψ s k'))
        ((Φ s).prod (Ψ s)) k :=
      ((Φ s).hasFDerivAt.const_add (γ s)).prodMk ((Ψ s).hasFDerivAt.const_add (ω s))
    have h1 : HasFDerivAt (fun k' : P => L (γ s + Φ s k') (ω s + Ψ s k'))
        ((fderiv ℝ (Function.uncurry L) (γ s + Φ s k, ω s + Ψ s k)).comp ((Φ s).prod (Ψ s))) k :=
      HasFDerivAt.comp (g := Function.uncurry L)
        (f := fun k' : P => (γ s + Φ s k', ω s + Ψ s k')) k
        (hs.hasFDerivAt_uncurry (γ s + Φ s k, ω s + Ψ s k)) hpt
    have h2 : HasFDerivAt (fun k' : P => c (γ s + Φ s k') s)
        ((fderiv ℝ (fun x => c x s) (γ s + Φ s k)).comp (Φ s)) k :=
      HasFDerivAt.comp (g := fun x => c x s) (f := fun k' : P => γ s + Φ s k') k
        ((hs.c_diff s) (γ s + Φ s k)).hasFDerivAt
        ((Φ s).hasFDerivAt.const_add (γ s))
    refine (h1.sub h2).congr_fderiv ?_
    ext k'
    simp only [F', sub_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply]
    rw [hs.fderiv_uncurry_apply, Dxc, ← inner_gradient_left, inner_sub_left]
    ring
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (F := F)
    (F' := F') (x₀ := 0) (s := Metric.ball (0 : P) 1) (bound := bnd)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall hFm) hF0 hF'm hbound hbnd_int
    (Eventually.of_forall fun s k _ => hdiff s k)
  have hF'int : Integrable (F' 0) μ :=
    hbnd_int.mono' hF'm (by
      filter_upwards [hbound] with s hs
      exact hs 0 (Metric.mem_ball_self one_pos))
  refine ⟨∫ s, F' 0 s ∂μ, key, fun k => ?_⟩
  rw [ContinuousLinearMap.integral_apply hF'int k]
  congr 1
  funext s
  simp [F', inner_sub_left]

/-- The scalar version of `hasFDerivAt_running`: for a `C¹` variation `χ` of the path (with
velocity variation `χ'`) the running cost is differentiable in `ε` at `0`. -/
theorem hasDerivAt_running (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (htT : t ≤ T) (h : Admissible r T t ω) {γ : ℝ → Euc d}
    (hγ : ContinuousOn γ (Icc t T)) {χ : ℝ → Euc d} (hχ : ContDiff ℝ 1 χ) :
    HasDerivAt (fun ε : ℝ => ∫ s in Ioc t T,
        (L (γ s + ε • χ s) (ω s + ε • deriv χ s) - c (γ s + ε • χ s) s))
      (∫ s in Ioc t T, (inner ℝ (DxL L (γ s) (ω s) - Dxc c (γ s) s) (χ s) +
        inner ℝ (DvL L (γ s) (ω s)) (deriv χ s))) 0 := by
  have hχc : Continuous χ := hχ.continuous
  have hχ' : Continuous (deriv χ) := (contDiff_one_iff_deriv.1 hχ).2
  obtain ⟨D, hD, hDk⟩ := hasFDerivAt_running hL hc hAc hs htT h hγ
    (Φ := fun s => ContinuousLinearMap.toSpanSingleton ℝ (χ s))
    (Ψ := fun s => ContinuousLinearMap.toSpanSingleton ℝ (deriv χ s))
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Euc d)).continuous.comp_continuousOn
      hχc.continuousOn)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Euc d)).continuous.comp_continuousOn
      hχ'.continuousOn)
  have := hD.hasDerivAt
  rw [hDk 1] at this
  simpa using this

end Running

/-! ### Perturbed actions and the Euler–Lagrange equation -/

/-- The forcing `∂ₓL - ∂ₓc` of the Euler–Lagrange equation `ṗ = -forcing` along `(γ, ω)`. -/
def forcing (L : Euc d → Euc d → ℝ) (c : Euc d → ℝ → ℝ) (γ ω : ℝ → Euc d) (s : ℝ) : Euc d :=
  DxL L (γ s) (ω s) - Dxc c (γ s) s

section Variation

variable {r T t s : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal}

lemma admissible_perturb (h : Admissible r T s ω) {ξ : ℝ → Euc d}
    (hξ : ContDiff ℝ 1 ξ) : Admissible r T s (fun u => ω u + deriv ξ u) := by
  have hc : Continuous (deriv ξ) := (contDiff_one_iff_deriv.1 hξ).2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  have hm : MemLp (deriv ξ) (ENNReal.ofReal r) (volume.restrict (Ioc s T)) :=
    MemLp.of_bound (C := C) (hc.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hC u (Ioc_subset_Icc_self hu))
  exact h.add hm

/-- A `C¹` variation `ξ` moves the path by `ξ`: from `y + ξ s` with velocity `ω + ξ'`,
the path is `γ + ξ`. -/
lemma path_perturb (hr : 1 < r) (hsr : s ≤ t) (hrT : t ≤ T) (h : Admissible r T s ω)
    {ξ : ℝ → Euc d} (hξ : ContDiff ℝ 1 ξ) (y : Euc d) :
    path (y + ξ s) s (fun u => ω u + deriv ξ u) t = path y s ω t + ξ t := by
  have hc : Continuous (deriv ξ) := (contDiff_one_iff_deriv.1 hξ).2
  have hd : Differentiable ℝ ξ := hξ.differentiable (by norm_num)
  have hI2 : IntervalIntegrable ω volume s t :=
    intervalIntegrable_sub (admissible_intervalIntegrable hr (hsr.trans hrT) h) le_rfl hsr hrT
  have hI3 : IntervalIntegrable (deriv ξ) volume s t := hc.intervalIntegrable s t
  have hftc : ∫ u in s..t, deriv ξ u = ξ t - ξ s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (hd u).hasDerivAt) hI3
  simp only [path]
  rw [intervalIntegral.integral_add hI2 hI3, hftc]
  abel

/-- The action of the perturbed velocity, for `ξ T = 0`: the running cost along `(γ + ξ, ω + ξ')`
plus the terminal cost of `γ`, where `γ` agrees with `path y s ω` on `[s, T]`. -/
lemma action_perturb (hr : 1 < r) (hsT : s ≤ T) {y : Euc d} {γ : ℝ → Euc d}
    (h : Admissible r T s ω) (hγ : ∀ u ∈ Icc s T, path y s ω u = γ u)
    {ξ : ℝ → Euc d} (hξ : ContDiff ℝ 1 ξ) (hξT : ξ T = 0) :
    action L c g T s (y + ξ s) (fun u => ω u + deriv ξ u) =
      (∫ u in Ioc s T, (L (γ u + ξ u) (ω u + deriv ξ u) - c (γ u + ξ u) u)) + g (γ T) := by
  unfold action
  have hp : ∀ u ∈ Icc s T, path (y + ξ s) s (fun u => ω u + deriv ξ u) u = γ u + ξ u := by
    intro u hu
    rw [path_perturb hr hu.1 hu.2 h hξ y, hγ u hu]
  rw [hp T ⟨hsT, le_rfl⟩, hξT, add_zero, intervalIntegral.integral_of_le hsT]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  beta_reduce
  rw [hp u (Ioc_subset_Icc_self hu)]

variable {x : Euc d}

/-- **The Euler–Lagrange equation in integrated form.** For `ω` optimal from `(t, x)` and a `C¹`
variation `χ` with `χ t = χ T = 0`,
`∫_t^T ⟪∂ₓL - ∂ₓc, χ⟫ + ⟪∂ᵥL, χ'⟫ = 0` along `γ = path x t ω`. -/
theorem euler_lagrange_weak (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (htT : t ≤ T) (h : Admissible r T t ω)
    (hopt : ∀ ω' : ℝ → Euc d, Admissible r T t ω' →
      action L c g T t x ω ≤ action L c g T t x ω')
    {χ : ℝ → Euc d} (hχ : ContDiff ℝ 1 χ) (hχt : χ t = 0) (hχT : χ T = 0) :
    ∫ u in Ioc t T, (inner ℝ (forcing L c (path x t ω) ω u) (χ u) +
      inner ℝ (DvL L (path x t ω u) (ω u)) (deriv χ u)) = 0 := by
  have hr := hL.one_lt
  have hγ := continuousOn_path_Icc hr htT h x
  have hder := hasDerivAt_running hL hc hAc hs htT h hγ hχ
  set R : ℝ → ℝ := fun ε => ∫ u in Ioc t T, (L (path x t ω u + ε • χ u) (ω u + ε • deriv χ u) -
    c (path x t ω u + ε • χ u) u) with hR
  have hξ : ∀ ε : ℝ, ContDiff ℝ 1 (fun u => ε • χ u) := fun ε => hχ.const_smul ε
  have hξd : ∀ ε : ℝ, deriv (fun u => ε • χ u) = fun u => ε • deriv χ u := fun ε =>
    funext fun u => deriv_const_smul ε ((hχ.differentiable (by norm_num)) u)
  have hG : ∀ ε : ℝ, action L c g T t (x + ε • χ t) (fun u => ω u + ε • deriv χ u) =
      R ε + g (path x t ω T) := fun ε => by
    have := action_perturb (L := L) (c := c) (g := g) hr htT h (γ := path x t ω)
      (fun u _ => rfl) (hξ ε) (by simp [hχT])
    simp only [hξd ε] at this
    exact this
  have hmin : IsLocalMin R 0 := by
    refine Eventually.of_forall fun ε => ?_
    have h1 := hopt _ (by
      have := admissible_perturb h (hξ ε)
      simpa only [hξd ε] using this)
    have h2 := hG ε
    have h3 := hG 0
    rw [hχt, smul_zero, add_zero] at h2
    simp only [zero_smul, add_zero] at h3
    linarith
  have := hmin.hasDerivAt_eq_zero hder
  simpa [forcing, inner_sub_left] using this

end Variation

/-! ### The Lipschitz momentum (du Bois-Reymond) -/

section Momentum

variable {r T t : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal} {x : Euc d}

lemma norm_forcing_le (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (γ ω : ℝ → Euc d) (s : ℝ) : ‖forcing L c γ ω s‖ ≤ A + Ac :=
  (norm_sub_le _ _).trans (add_le_add (norm_DxL_le hL _ _) (norm_Dxc_le hc hAc _ _))

lemma integrableOn_forcing (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (h : Admissible r T t ω) {γ : ℝ → Euc d}
    (hγ : ContinuousOn γ (Icc t T)) : IntegrableOn (forcing L c γ ω) (Ioc t T) := by
  have hr := hL.one_lt
  have hωI : Integrable ω (volume.restrict (Ioc t T)) := admissible_integrableOn hr h
  have hγm := aesm_of_continuousOn hγ
  have hu : AEStronglyMeasurable (fun s => DxL L (γ s) (ω s)) (volume.restrict (Ioc t T)) :=
    Continuous.comp_aestronglyMeasurable₂ (g := DxL L) hs.continuous_DxL hγm
      hωI.aestronglyMeasurable
  have hw : AEStronglyMeasurable (fun s => Dxc c (γ s) s) (volume.restrict (Ioc t T)) :=
    Continuous.comp_aestronglyMeasurable₂ (g := Dxc c) hs.c_grad_cont hγm aestronglyMeasurable_id
  exact (integrable_const (A + Ac)).mono' (hu.sub hw) (Eventually.of_forall fun s =>
    norm_forcing_le hL hc hAc γ ω s)

lemma integrableOn_DvL (hL : IsTonelli r L a b B A) (hs : IsSmooth L c) (h : Admissible r T t ω)
    {γ : ℝ → Euc d} (hγ : ContinuousOn γ (Icc t T)) :
    IntegrableOn (fun s => DvL L (γ s) (ω s)) (Ioc t T) := by
  have hr := hL.one_lt
  obtain ⟨CD, hCD, hD⟩ := norm_DvL_le hL hs
  have hωI : Integrable ω (volume.restrict (Ioc t T)) := admissible_integrableOn hr h
  have hpow := admissible_integrableOn_rpow hr h
  have hγm := aesm_of_continuousOn hγ
  have hv : AEStronglyMeasurable (fun s => DvL L (γ s) (ω s)) (volume.restrict (Ioc t T)) :=
    Continuous.comp_aestronglyMeasurable₂ (g := DvL L) hs.continuous_DvL hγm
      hωI.aestronglyMeasurable
  exact (((integrable_const (1 : ℝ)).add hpow).const_mul CD).mono' hv
    (Eventually.of_forall fun s => hD _ _)

/-- **du Bois-Reymond**, scalar form: if `∫ φ a + φ' b = 0` for all test functions `φ` supported
in `(t, T)`, then `b - ∫ a` is a.e. constant. -/
lemma scalar_du_bois_reymond {a b : ℝ → ℝ} (htT : t < T) (ha : IntegrableOn a (Ioc t T))
    (hb : IntegrableOn b (Ioc t T))
    (hEL : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo t T →
      ∫ u in Ioc t T, (φ u * a u + deriv φ u * b u) = 0) :
    ∃ c : ℝ, ∀ᵐ u ∂(volume.restrict (Ioc t T)), b u - ∫ y in (t + T) / 2..u, a y = c := by
  have htT' := htT.le
  set μ : Measure ℝ := volume.restrict (Ioc t T) with hμ
  have hy0 : (t + T) / 2 ∈ Ioo t T := ⟨by linarith, by linarith⟩
  have ha_loc : LocallyIntegrableOn a (Ioo t T) volume :=
    (ha.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
  have hb_loc : LocallyIntegrableOn b (Ioo t T) volume :=
    (hb.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
  obtain ⟨-, -, hΦloc, hprim⟩ :=
    AnalysisBase.Sobolev.interval_primitive_weak_derivative htT hy0 ha_loc
  set Φ : ℝ → ℝ := fun u => ∫ y in (t + T) / 2..u, a y with hΦ
  have ha_ii : IntervalIntegrable a volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htT').2 ha
  have hΦc : ContinuousOn Φ (Icc t T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (a := (t + T) / 2)
      (b₁ := t) (b₂ := T) ha_ii (by rw [uIcc_of_le htT']; exact ⟨hy0.1.le, hy0.2.le⟩)
    rwa [uIcc_of_le htT'] at this
  have hf_loc : LocallyIntegrableOn (fun u => b u - Φ u) (Ioo t T) volume := hb_loc.sub hΦloc
  have hae : ∀ {q : ℝ → Prop}, (∀ s ∈ Icc t T, q s) → ∀ᵐ s ∂μ, q s := fun h =>
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => h s (Ioc_subset_Icc_self hs)
  have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo t T →
      ∫ u in t..T, (b u - Φ u) * deriv φ u = 0 := by
    intro φ hφ hcs hsub
    have hEL' := hEL φ hφ hcs hsub
    have hc : Continuous (deriv φ) := (contDiff_one_iff_deriv.1 hφ).2
    obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := t) (b := T)).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := t) (b := T)).exists_bound_of_continuousOn
      hc.continuousOn
    have i1 : Integrable (fun u => φ u * a u) μ :=
      ha.bdd_mul hφ.continuous.aestronglyMeasurable (c := B1) (hae fun s hs => hB1 s hs)
    have i2 : Integrable (fun u => deriv φ u * b u) μ :=
      hb.bdd_mul hc.aestronglyMeasurable (c := B2) (hae fun s hs => hB2 s hs)
    rw [integral_add i1 i2] at hEL'
    have hcΦ : ContinuousOn (fun u => Φ u * deriv φ u) (Icc t T) := hΦc.mul hc.continuousOn
    have i3 : Integrable (fun u => Φ u * deriv φ u) μ :=
      hcΦ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h4 := hprim φ hφ hcs hsub
    simp only [intervalIntegral.integral_of_le htT'] at h4 ⊢
    have e2 : ∫ u, (b u - Φ u) * deriv φ u ∂μ =
        (∫ u, deriv φ u * b u ∂μ) - ∫ u, Φ u * deriv φ u ∂μ := by
      rw [← integral_sub i2 i3]; congr 1; funext u; ring
    have e3 : ∫ u, a u * φ u ∂μ = ∫ u, φ u * a u ∂μ := by congr 1; funext u; ring
    have h5 : ∫ u, Φ u * deriv φ u ∂μ = -∫ u, a u * φ u ∂μ := h4
    rw [e2, h5, e3]
    linarith
  obtain ⟨c, hc⟩ := AnalysisBase.Sobolev.interval_weak_derivative_zero_constant htT hf_loc hweak
  refine ⟨c, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hc
  exact hc

/-- **The Lipschitz momentum.** For `ω` optimal from `(t, x)` and `t < T` there is `p : ℝ → E`
with `p s₂ - p s₁ = -∫_{s₁}^{s₂} (∂ₓL - ∂ₓc)` along the path (so `p` is
`(A + Ac)`-Lipschitz on `[t, T]`) and `∂ᵥL (γ, ω) = -p` almost everywhere on `(t, T]`. -/
theorem momentum_exists (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (htT : t < T) (h : Admissible r T t ω)
    (hopt : ∀ ω' : ℝ → Euc d, Admissible r T t ω' →
      action L c g T t x ω ≤ action L c g T t x ω') :
    ∃ p : ℝ → Euc d,
      (∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, s₁ ≤ s₂ →
        p s₂ - p s₁ = -∫ u in s₁..s₂, forcing L c (path x t ω) ω u) ∧
      ∀ᵐ u ∂(volume.restrict (Ioc t T)), DvL L (path x t ω u) (ω u) = -p u := by
  have hr := hL.one_lt
  have htT' := htT.le
  have hγ := continuousOn_path_Icc hr htT' h x
  have haI := integrableOn_forcing hL hc hAc hs h hγ
  have hbI := integrableOn_DvL hL hs h hγ
  set y0 : ℝ := (t + T) / 2 with hy0def
  have hy0 : y0 ∈ Icc t T := ⟨by linarith, by linarith⟩
  have hF_ii : IntervalIntegrable (forcing L c (path x t ω) ω) volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htT').2 haI
  have hii : ∀ u ∈ Icc t T, ∀ v ∈ Icc t T,
      IntervalIntegrable (forcing L c (path x t ω) ω) volume u v := fun u hu v hv =>
    hF_ii.mono_set (by rw [uIcc_of_le htT']; exact uIcc_subset_Icc hu hv)
  have hcomp : ∀ i : Fin d, ∃ ci : ℝ, ∀ᵐ u ∂(volume.restrict (Ioc t T)),
      DvL L (path x t ω u) (ω u) i - ∫ y in y0..u, forcing L c (path x t ω) ω y i = ci := by
    intro i
    refine scalar_du_bois_reymond (a := fun u => forcing L c (path x t ω) ω u i)
      (b := fun u => DvL L (path x t ω u) (ω u) i) htT
      ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp haI)
      ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp hbI) ?_
    intro φ hφ hcs hsub
    have hφt : φ t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => absurd (hsub h').1 (lt_irrefl t)
    have hφT : φ T = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => absurd (hsub h').2 (lt_irrefl T)
    have hEL := euler_lagrange_weak hL hc hAc hs htT' h hopt
      (χ := fun u => φ u • EuclideanSpace.single i (1 : ℝ)) (hφ.smul contDiff_const)
      (by simp [hφt]) (by simp [hφT])
    have hderiv : deriv (fun u => φ u • EuclideanSpace.single i (1 : ℝ)) =
        fun u => deriv φ u • EuclideanSpace.single i (1 : ℝ) :=
      funext fun u => deriv_smul_const ((hφ.differentiable (by norm_num)) u) _
    rw [hderiv] at hEL
    rw [← hEL]
    congr 1
    funext u
    simp [inner_smul_right, EuclideanSpace.inner_single_right]
  choose cc hcc using hcomp
  set cvec : Euc d := WithLp.toLp 2 cc with hcvec
  set Φ : ℝ → Euc d := fun s => ∫ y in y0..s, forcing L c (path x t ω) ω y with hΦ
  have hΦi : ∀ i, ∀ s ∈ Icc t T, Φ s i = ∫ y in y0..s, forcing L c (path x t ω) ω y i :=
    fun i s hs => by
      have := (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).intervalIntegral_comp_comm
        (hii y0 hy0 s hs)
      exact this.symm
  refine ⟨fun s => -(Φ s + cvec), ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ _
    have := intervalIntegral.integral_interval_sub_left (hii _ hy0 _ hs₂) (hii _ hy0 _ hs₁)
    have e : Φ s₂ - Φ s₁ = ∫ u in s₁..s₂, forcing L c (path x t ω) ω u := this
    change -(Φ s₂ + cvec) - -(Φ s₁ + cvec) = _
    rw [← e]
    abel
  · have hall : ∀ᵐ u ∂(volume.restrict (Ioc t T)), ∀ i : Fin d,
        DvL L (path x t ω u) (ω u) i - ∫ y in y0..u, forcing L c (path x t ω) ω y i = cc i :=
      ae_all_iff.2 hcc
    filter_upwards [hall, ae_restrict_mem measurableSet_Ioc] with u hu hum
    ext i
    have := hu i
    rw [← hΦi i u (Ioc_subset_Icc_self hum)] at this
    have hci : cvec i = cc i := rfl
    change DvL L (path x t ω u) (ω u) i = (-(-(Φ u + cvec))) i
    simp only [neg_neg, PiLp.add_apply]
    rw [hci]
    linarith

end Momentum

/-! ### The tail variation and the superdifferential -/

section Tail

variable {r T t s : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal} {x : Euc d}

/-- Integration by parts for the tail variation: if `pb(r) = pb(s) - ∫_s^r a`, `b = -pb` a.e.
and `χ ∈ C¹` has `χ(s) = 1`, `χ(T) = 0`, then `∫_s^T (χ a + χ' b) = pb(s)`. -/
lemma tail_integral {a b pb χ : ℝ → ℝ} (hsT : s ≤ T) (ha : IntervalIntegrable a volume s T)
    (hpb : ∀ r ∈ Icc s T, pb r = pb s - ∫ u in s..r, a u)
    (hb : ∀ᵐ r ∂(volume.restrict (Ioc s T)), b r = -pb r)
    (hχ : ContDiff ℝ 1 χ) (hχs : χ s = 1) (hχT : χ T = 0) :
    ∫ r in Ioc s T, (χ r * a r + deriv χ r * b r) = pb s := by
  have hc : Continuous (deriv χ) := (contDiff_one_iff_deriv.1 hχ).2
  have hd : Differentiable ℝ χ := (contDiff_one_iff_deriv.1 hχ).1
  set Ψ : ℝ → ℝ := fun r => ∫ u in s..r, a u with hΨ
  have hs_mem : s ∈ uIcc s T := by rw [uIcc_of_le hsT]; exact ⟨le_rfl, hsT⟩
  have hΨac : AbsolutelyContinuousOnInterval Ψ s T :=
    ha.absolutelyContinuousOnInterval_intervalIntegral hs_mem
  have hχac : AbsolutelyContinuousOnInterval χ s T := hχ.contDiffOn.absolutelyContinuousOnInterval
  have hΨc : ContinuousOn Ψ (Icc s T) := by
    have := hΨac.continuousOn
    rwa [uIcc_of_le hsT] at this
  have hparts := hχac.integral_mul_deriv_eq_deriv_mul hΨac
  have hΨs : Ψ s = 0 := by simp [hΨ]
  rw [hχT, hΨs] at hparts
  have hderiv : ∀ᵐ r, r ∈ uIcc s T → deriv Ψ r = a r := by
    filter_upwards [ha.ae_hasDerivAt_integral] with r hr hrm
    exact (hr hrm s hs_mem).deriv
  have h1 : ∫ r in s..T, χ r * deriv Ψ r = ∫ r in s..T, χ r * a r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv] with r hr hrm
    rw [hr (uIoc_subset_uIcc hrm)]
  have hpbc : ContinuousOn pb (Icc s T) := (continuousOn_const.sub hΨc).congr hpb
  have hcpb : ContinuousOn (fun r => deriv χ r * Ψ r) (Icc s T) := hc.continuousOn.mul hΨc
  have iχΨ : IntervalIntegrable (fun r => deriv χ r * Ψ r) volume s T :=
    hcpb.intervalIntegrable_of_Icc hsT
  have iχ' : IntervalIntegrable (deriv χ) volume s T := hc.intervalIntegrable s T
  have iχa : IntervalIntegrable (fun r => χ r * a r) volume s T :=
    ha.continuousOn_mul (by rw [uIcc_of_le hsT]; exact hχ.continuous.continuousOn)
  have hftc : ∫ r in s..T, deriv χ r = χ T - χ s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (hd u).hasDerivAt) iχ'
  have hb_ae : ∀ᵐ r, r ∈ Ioc s T → b r = -pb r := (ae_restrict_iff' measurableSet_Ioc).1 hb
  have ib : IntervalIntegrable (fun r => deriv χ r * b r) volume s T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsT]
    have h0 : IntervalIntegrable (fun r => deriv χ r * (-pb r)) volume s T :=
      (hc.continuousOn.mul hpbc.neg).intervalIntegrable_of_Icc hsT
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).1 h0
    exact this.congr (hb.mono fun r hr => by simp only [hr])
  have e1 : ∫ r in s..T, deriv χ r * b r = ∫ r in s..T, deriv χ r * (-pb r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hb_ae] with r hr hrm
    rw [uIoc_of_le hsT] at hrm
    rw [hr hrm]
  have e2 : ∫ r in s..T, deriv χ r * (-pb r) =
      ∫ r in s..T, ((-pb s) * deriv χ r + deriv χ r * Ψ r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hsT] at hr
    simp only
    rw [hpb r hr]; ring
  have e3 : ∫ r in s..T, ((-pb s) * deriv χ r + deriv χ r * Ψ r) =
      (-pb s) * (χ T - χ s) + ∫ r in s..T, deriv χ r * Ψ r := by
    rw [intervalIntegral.integral_add (iχ'.const_mul _) iχΨ, intervalIntegral.integral_const_mul,
      hftc]
  have hX : ∫ r in s..T, χ r * a r = -∫ r in s..T, deriv χ r * Ψ r := by
    rw [← h1]
    simp only [zero_mul, mul_zero, sub_zero, zero_sub] at hparts
    exact hparts
  rw [← intervalIntegral.integral_of_le hsT, intervalIntegral.integral_add iχa ib, e1, e2, e3, hX,
    hχT, hχs]
  ring

/-- The action of the tail of `ω` from the point reached at time `s`, as an integral over
`(s, T]` along the original path. -/
lemma action_tail_eq (hr : 1 < r) (hts : t ≤ s) (hsT : s ≤ T) (h : Admissible r T t ω) :
    action L c g T s (path x t ω s) ω =
      (∫ u in Ioc s T, (L (path x t ω u) (ω u) - c (path x t ω u) u)) + g (path x t ω T) := by
  unfold action
  rw [path_path hr hts hsT le_rfl h, intervalIntegral.integral_of_le hsT]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [path_path hr hts hu.1.le hu.2 h]

/-- A supergradient of a function with a one-sided Lipschitz lower bound has norm at most `Λ`. -/
lemma norm_le_of_superdiff {V : Euc d → ℝ} {y p : Euc d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlow : ∀ k, V y - Λ * ‖k‖ ≤ V (y + k))
    (hsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (0 : Euc d),
      V (y + k) ≤ V y + inner ℝ p k + ε * ‖k‖) : ‖p‖ ≤ Λ := by
  by_contra hcon
  push Not at hcon
  have hp : 0 < ‖p‖ := lt_of_le_of_lt hΛ hcon
  have hε : 0 < (‖p‖ - Λ) / 2 := by linarith
  obtain ⟨δ, hδ, hδk⟩ := Metric.eventually_nhds_iff.1 (hsup _ hε)
  set k : Euc d := (-((δ / 2) / ‖p‖)) • p with hk
  have hkn : ‖k‖ = δ / 2 := by
    rw [hk, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    field_simp
  have hkp : inner ℝ p k = -((δ / 2) * ‖p‖) := by
    rw [hk, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h1 := hδk (y := k) (by rw [dist_zero_right, hkn]; linarith)
  have h2 := hlow k
  rw [hkp, hkn] at h1
  rw [hkn] at h2
  nlinarith

/-- **The momentum is a supergradient of the value function.** For `ω` optimal from `(t, x)`, `p`
as in `momentum_exists` and `t ≤ s < T`:
`value s (γ s + k) ≤ value s (γ s) + ⟪p s, k⟫ + ε ‖k‖` for small `k`, and
`‖p s‖ ≤ K + (T - s) (A + Ac)`. -/
theorem superdifferential (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (hg : LipschitzWith K g) (hts : t ≤ s) (hsT : s < T)
    (h : Admissible r T t ω)
    (hopt : ∀ ω' : ℝ → Euc d, Admissible r T t ω' →
      action L c g T t x ω ≤ action L c g T t x ω') {p : ℝ → Euc d}
    (hpb : ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, s₁ ≤ s₂ →
      p s₂ - p s₁ = -∫ u in s₁..s₂, forcing L c (path x t ω) ω u)
    (hDv : ∀ᵐ u ∂(volume.restrict (Ioc t T)), DvL L (path x t ω u) (ω u) = -p u) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (0 : Euc d),
      value r L c g T s (path x t ω s + k) ≤
        value r L c g T s (path x t ω s) + inner ℝ (p s) k + ε * ‖k‖) ∧
    ‖p s‖ ≤ K + (T - s) * (A + Ac) := by
  have hr := hL.one_lt
  have hsT' : s ≤ T := hsT.le
  have htT : t ≤ T := hts.trans hsT'
  have hTs : 0 < T - s := by linarith
  have hγT : ContinuousOn (path x t ω) (Icc t T) := continuousOn_path_Icc hr htT h x
  have hγ : ContinuousOn (path x t ω) (Icc s T) := hγT.mono (Icc_subset_Icc hts le_rfl)
  have hωs : Admissible r T s ω := admissible_restrict hts h
  -- the variation `φ(u) k` with `φ(u) = (T - u) / (T - s)`
  set φ : ℝ → ℝ := fun u => (T - u) / (T - s) with hφdef
  have hφ : ContDiff ℝ 1 φ := (contDiff_const.sub contDiff_id).div_const _
  have hφs : φ s = 1 := by simp only [hφdef]; exact div_self hTs.ne'
  have hφT : φ T = 0 := by simp [hφdef]
  have hφd : ∀ u, deriv φ u = -(1 / (T - s)) := fun u => by
    have : HasDerivAt φ (-(1 / (T - s))) u := by
      have := ((hasDerivAt_id u).const_sub T).div_const (T - s)
      simpa [hφdef, neg_div] using this
    exact this.deriv
  set Φ : ℝ → Euc d →L[ℝ] Euc d := fun u => φ u • ContinuousLinearMap.id ℝ (Euc d) with hΦ
  set Ψ : ℝ → Euc d →L[ℝ] Euc d :=
    fun _ => (-(1 / (T - s))) • ContinuousLinearMap.id ℝ (Euc d) with hΨ
  have hΦk : ∀ u (k : Euc d), Φ u k = φ u • k := fun u k => by simp [hΦ]
  have hΨk : ∀ u (k : Euc d), Ψ u k = (-(1 / (T - s))) • k := fun u k => by simp [hΨ]
  have hΦc : ContinuousOn Φ (Icc s T) := (hφ.continuous.smul continuous_const).continuousOn
  have hΨc : ContinuousOn Ψ (Icc s T) := continuousOn_const
  obtain ⟨D, hD, hDk⟩ := hasFDerivAt_running hL hc hAc hs hsT' hωs hγ hΦc hΨc
  -- `D k = ⟪p s, k⟫`
  have hint : IntegrableOn (forcing L c (path x t ω) ω) (Ioc s T) :=
    (integrableOn_forcing hL hc hAc hs h hγT).mono_set (Ioc_subset_Ioc_left hts)
  have hDp : ∀ k : Euc d, D k = inner ℝ (p s) k := by
    intro k
    rw [hDk k]
    have ha : IntervalIntegrable (fun u => inner ℝ k (forcing L c (path x t ω) ω u)) volume s T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT').2
        ((innerSL ℝ k).integrable_comp hint)
    have hii : ∀ r' ∈ Icc s T,
        IntervalIntegrable (forcing L c (path x t ω) ω) volume s r' := fun r' hr' =>
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsT').2 hint).mono_set
        (by rw [uIcc_of_le hr'.1, uIcc_of_le hsT']; exact Icc_subset_Icc le_rfl hr'.2)
    have hpb' : ∀ r' ∈ Icc s T, inner ℝ k (p r') =
        inner ℝ k (p s) - ∫ u in s..r', inner ℝ k (forcing L c (path x t ω) ω u) := by
      intro r' hr'
      have h1 := hpb s ⟨hts, hsT'⟩ r' ⟨hts.trans hr'.1, hr'.2⟩ hr'.1
      have h2 : p r' = p s - ∫ u in s..r', forcing L c (path x t ω) ω u := by
        rw [eq_sub_iff_add_eq]
        rw [sub_eq_iff_eq_add] at h1
        rw [h1]; abel
      have h3 := (innerSL ℝ k).intervalIntegral_comp_comm (hii r' hr')
      simp only [innerSL_apply_apply] at h3
      rw [h2, inner_sub_right, h3]
    have hb' : ∀ᵐ u ∂(volume.restrict (Ioc s T)),
        inner ℝ k (DvL L (path x t ω u) (ω u)) = -inner ℝ k (p u) := by
      have hDv' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hts) hDv
      filter_upwards [hDv'] with u hu
      rw [hu, inner_neg_right]
    have hval := tail_integral (χ := φ) hsT' ha hpb' hb' hφ hφs hφT
    have hpt : ∀ u, inner ℝ (forcing L c (path x t ω) ω u) (Φ u k) +
        inner ℝ (DvL L (path x t ω u) (ω u)) (Ψ u k) =
        φ u * inner ℝ k (forcing L c (path x t ω) ω u) +
          deriv φ u * inner ℝ k (DvL L (path x t ω u) (ω u)) := by
      intro u
      rw [hφd u, hΦk u k, hΨk u k]
      simp only [inner_smul_right]
      rw [real_inner_comm k (forcing L c (path x t ω) ω u),
        real_inner_comm k (DvL L (path x t ω u) (ω u))]
    rw [real_inner_comm k, ← hval]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    exact hpt u
  -- the perturbed actions
  set R : Euc d → ℝ := fun k => ∫ u in Ioc s T, (L (path x t ω u + φ u • k)
    (ω u + (-(1 / (T - s))) • k) - c (path x t ω u + φ u • k) u) with hR
  have hD' : HasFDerivAt R D 0 := hD
  have hupper : ∀ k : Euc d, value r L c g T s (path x t ω s + k) ≤ R k + g (path x t ω T) := by
    intro k
    have hξ : ContDiff ℝ 1 (fun u => φ u • k) := hφ.smul contDiff_const
    have hξd : deriv (fun u => φ u • k) = fun _ => (-(1 / (T - s))) • k := funext fun u => by
      rw [deriv_smul_const ((hφ.differentiable (by norm_num)) u), hφd]
    have hadm := admissible_perturb hωs hξ
    have h1 := value_le_action hL hc hg hsT' hadm (path x t ω s + φ s • k)
    have h2 := action_perturb (L := L) (c := c) (g := g) hr hsT' (y := path x t ω s)
      (γ := path x t ω) hωs (fun u hu => path_path hr hts hu.1 hu.2 h) hξ (by simp [hφT])
    rw [hξd] at h1 h2
    rw [hφs, one_smul] at h1 h2
    rw [h2] at h1
    exact h1
  have hR0 : R 0 + g (path x t ω T) = value r L c g T s (path x t ω s) := by
    rw [← tail_optimal hL hc hg hts hsT' h x hopt, action_tail_eq hr hts hsT' h]
    simp [hR]
  have hsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (0 : Euc d),
      value r L c g T s (path x t ω s + k) ≤
        value r L c g T s (path x t ω s) + inner ℝ (p s) k + ε * ‖k‖ := by
    intro ε hε
    filter_upwards [hD'.isLittleO.def hε] with k hk
    simp only [sub_zero, hDp, Real.norm_eq_abs] at hk
    have h1 := (abs_le.1 (by simpa using hk)).2
    have := hupper k
    linarith
  refine ⟨hsup, ?_⟩
  have hA0 := hL.A_nonneg
  have hΛ : 0 ≤ K + (T - s) * (A + Ac) := by
    have : 0 ≤ (T - s) * (A + Ac) := by positivity
    have := K.2
    linarith
  refine norm_le_of_superdiff (V := value r L c g T s) hΛ (fun k => ?_) hsup
  have := value_lipschitz_x hL hc hg hsT' (path x t ω s) k
  have h2 := (abs_le.1 this).1
  nlinarith

end Tail

/-! ### The speed bound -/

section Speed

variable {r T t s : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal} {x : Euc d}

/-- The speed bound `max 1 (((C₀ + b + B + 1) / a) ^ (1 / (r - 1)))`: it depends only on
`(a, b, B, r, C₀)`. -/
def speedConst (r a b B C₀ : ℝ) : ℝ := max 1 (((C₀ + b + B + 1) / a) ^ (1 / (r - 1)))

lemma one_le_speedConst (r a b B C₀ : ℝ) : 1 ≤ speedConst r a b B C₀ := le_max_left _ _

/-- If `a z ^ r - b - B ≤ C₀ z` with `z ≥ 0`, then `z ≤ speedConst`. -/
lemma le_speedConst {z C₀ : ℝ} (hr : 1 < r) (ha : 0 < a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hC : 0 ≤ C₀) (hz : 0 ≤ z) (h : a * z ^ r - b - B ≤ C₀ * z) : z ≤ speedConst r a b B C₀ := by
  by_contra hcon
  push Not at hcon
  have hq : 0 < r - 1 := by linarith
  have hz1 : 1 < z := lt_of_le_of_lt (le_max_left _ _) hcon
  have hzZ : ((C₀ + b + B + 1) / a) ^ (1 / (r - 1)) < z := lt_of_le_of_lt (le_max_right _ _) hcon
  have hpos : 0 < (C₀ + b + B + 1) / a := by positivity
  have h1 : (C₀ + b + B + 1) / a < z ^ (r - 1) := by
    have := Real.rpow_lt_rpow (by positivity) hzZ hq
    rwa [← Real.rpow_mul hpos.le, one_div_mul_cancel hq.ne', Real.rpow_one] at this
  have h2 : z ^ r = z * z ^ (r - 1) := by
    rw [← Real.rpow_one_add' (by linarith : 0 ≤ z) (by linarith : 1 + (r - 1) ≠ 0)] 
    congr 1; ring
  have h3 : (C₀ + b + B + 1) < a * z ^ (r - 1) := by
    rw [div_lt_iff₀ ha] at h1; linarith
  have h4 : (C₀ + b + B + 1) * z < a * z ^ r := by
    rw [h2]
    nlinarith
  nlinarith

/-- **The speed bound.** Every optimal velocity from `(t, x)`, `0 ≤ t ≤ T`, satisfies
`‖ω‖ ≤ Mv` a.e., with `Mv = speedConst r a b B (K + T (A + Ac))` independent of `(t, x)`. The proof
combines the bound `‖∂ᵥL (γ, ω)‖ = ‖p‖ ≤ K + T (A + Ac)` with the convexity inequality
`⟪∂ᵥL x v, v⟫ ≥ L x v - L x 0 ≥ a ‖v‖ ^ r - b - B`. -/
theorem speed_bound (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (hg : LipschitzWith K g) (hT : 0 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (h : Admissible r T t ω)
    (hopt : ∀ ω' : ℝ → Euc d, Admissible r T t ω' →
      action L c g T t x ω ≤ action L c g T t x ω') :
    ∀ᵐ u ∂(volume.restrict (Ioc t T)), ‖ω u‖ ≤ speedConst r a b B (K + T * (A + Ac)) := by
  have hr := hL.one_lt
  rcases htT.lt_or_eq with htT' | rfl
  · obtain ⟨p, hpb, hDv⟩ := momentum_exists hL hc hAc hs htT' h hopt
    have hne : ∀ᵐ u ∂(volume.restrict (Ioc t T)), u ≠ T :=
      ae_restrict_of_ae ((Set.countable_singleton T).ae_notMem volume)
    filter_upwards [hDv, hne, ae_restrict_mem measurableSet_Ioc] with u hu huT hum
    have huT' : u < T := lt_of_le_of_ne hum.2 huT
    obtain ⟨-, hbd⟩ := superdifferential hL hc hAc hs hg hum.1.le huT' h hopt hpb hDv
    have hA0 := hL.A_nonneg
    have hC : 0 ≤ (K : ℝ) + T * (A + Ac) := by
      have := K.2
      have : 0 ≤ T * (A + Ac) := by positivity
      linarith
    have hpC : ‖p u‖ ≤ K + T * (A + Ac) := by
      refine hbd.trans ?_
      have : (T - u) * (A + Ac) ≤ T * (A + Ac) :=
        mul_le_mul_of_nonneg_right (by linarith [hum.1, ht0]) (by positivity)
      linarith
    set v := ω u with hv
    set D := DvL L (path x t ω u) v with hD
    have hDn : ‖D‖ = ‖p u‖ := by rw [hu, norm_neg]
    have htan : L (path x t ω u) v + inner ℝ D (0 - v) ≤ L (path x t ω u) 0 :=
      AnalysisBase.Convex.tangent_inequality (hL.convex _) (hs.differentiableAt_right _ _) 0
    have h0 := hL.upper (path x t ω u) 0
    have hlow := hL.lower (path x t ω u) v
    have hr0 : (0 : ℝ) < r := by linarith
    rw [norm_zero, Real.zero_rpow hr0.ne'] at h0
    have hin : inner ℝ D v ≤ ‖D‖ * ‖v‖ := real_inner_le_norm D v
    have h1 : -inner ℝ D v + L (path x t ω u) v ≤ L (path x t ω u) 0 := by
      rw [zero_sub, inner_neg_right] at htan; linarith
    have h2 : a * ‖v‖ ^ r - b - B ≤ (K + T * (A + Ac)) * ‖v‖ := by
      have : ‖D‖ * ‖v‖ ≤ (K + T * (A + Ac)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hDn ▸ hpC) (norm_nonneg _)
      nlinarith
    exact le_speedConst hr hL.a_pos hL.b_pos.le hL.B_pos.le hC (norm_nonneg _) h2
  · simp

/-- **Lipschitz continuity of the value function in time**, unconditionally: for `0 ≤ t ≤ s ≤ T`,
`|value t x - value s x| ≤ max (B + M) ((K + T (A + Ac)) Mv + b + M) (s - t)` with
`Mv = speedConst r a b B (K + T (A + Ac))`. -/
theorem value_time_lipschitz_of_speed (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hAc : 0 ≤ Ac) (hs : IsSmooth L c) (hg : LipschitzWith K g) (hT : 0 ≤ T) (ht0 : 0 ≤ t)
    (hts : t ≤ s) (hsT : s ≤ T) (x : Euc d) :
    |value r L c g T t x - value r L c g T s x| ≤
      max (B + M) ((K + T * (A + Ac)) * speedConst r a b B (K + T * (A + Ac)) + b + M) *
        (s - t) :=
  value_time_lipschitz hL hc hg hAc ht0 hts hsT (le_trans zero_le_one (one_le_speedConst _ _ _ _ _))
    (fun _ _ _ ht0' htT' hω hopt => speed_bound hL hc hAc hs hg hT ht0' htT' hω hopt) x

end Speed

end PDEBase.Control

end
