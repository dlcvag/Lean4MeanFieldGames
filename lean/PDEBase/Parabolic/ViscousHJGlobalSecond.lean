/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.WeaklySingularGronwall
import PDEBase.Parabolic.ViscousHJGlobalBasic

/-!
# A bound for `D²u` from a bound for `Du` (item 2 of `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE`)

PLAN.  Packet `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE`, items 2 and 3, proof-first (no notes, no
challenges).  The files, in order:

1. `ViscousHJGlobalBasic.lean`: tools (a Duhamel gradient bound with a measurable majorant, the size
   of the forcing of the equation of `∂_e u`, restriction and translation in time of a classical
   solution, the measurable function `s ↦ sup_x ‖D²u(x, s)‖`).
2. `ViscousHJGlobalSecond.lean` (this file): the second-derivative bound.
3. `ViscousHJGlobalSmoothing.lean`: the smoothing form of the bound, independent of `D²u₀`.
4. `ViscousHJGlobalGlue.lean`: gluing two classical solutions at a time `t_k`.
5. `ViscousHJGlobalContinue.lean`: the a priori bound for `|u|`, and the continuation (item 3).

**The statements** (`u` a classical solution of `u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × [0, T]`
in the sense of `IsClosedHJSolution`, so `u, Du, D²u` are continuous and bounded up to `t = 0`,
`H ∈ C²`, `‖Du‖ ≤ R`, `‖D²u(·, 0)‖ ≤ A₂`, and `C₁ ≥ ‖DH‖` on `ℝⁿ × B(0, R)`; `c₁ = 2^{n/2}`):

* `hj_second_derivative_bound`: `‖D²u(x, t)‖ ≤ 2 (A₂ + 2 A √T) exp ((16 B² + 1) T)` for
  `t ∈ [0, T]`, where `A = c₁ ε^{-1/2} (λ R + C₁)` and `B = c₁ ε^{-1/2} C₁`
  (`secondConst n ε λ R C₁ A₂ T`).
* `hj_second_derivative_smoothing` (file 3): for `t ≥ r_*`, `r_* = ε / (64 c₁² (1 + C₁)²)`,
  `‖D²u(x, t)‖ ≤ r_*^{-1/2} (2 c₁ ε^{-1/2} R + 4 A r_*)`: independent of `A₂`, of `T` and of `‖u‖`.

**The route** (the book has no such statement; this is the standard weighted argument).  The
Duhamel formula `u(t) = S(εt) u₀ - ∫₀ᵗ S(ε(t - s)) [λ u + H(·, Du)] ds` (library theorem
`heat_viscous_duhamel_representation`) is differentiated once: `∂_e u(t) = S ∂_e u₀ + ∫ S ∂_e f`
with `∂_e f = -(λ ∂_e u + DH(x, Du) · (e, D(∂_e u)))`, continuous and bounded (here `H ∈ C²`
is used, as the stage-2 solutions have `D²u` bounded).  Differentiating once more in `x`, now with
the gradient bound for the heat kernel (`‖D S(θ) g‖ ≤ c₁ θ^{-1/2} ‖g‖`) and not by putting a
derivative on `∂_e f`, gives
`‖D²u(t)‖ ≤ ‖D²u₀‖ + c₁ ∫₀ᵗ (ε (t - s))^{-1/2} (λ R + C₁ + C₁ ‖D²u(s)‖_∞) ds`.
The function `s ↦ ‖D²u(s)‖_∞` is lower semicontinuous (a supremum of continuous functions), hence
measurable, and bounded; the Grönwall inequality with a weakly singular kernel
(`AnalysisBase.TimeSpaces.weaklySingular_gronwall`) closes the estimate.

Nothing in this file needs `H ∈ C³`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators Interval

noncomputable section

namespace PDEBase.Parabolic

section Representation

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- **Duhamel's representation of `∂_e u`.**  For a classical solution on `ℝⁿ × [0, T']` with
`‖Du‖ ≤ R` there is a bounded continuous function `h`, equal to the `x`-derivative in the direction
`e` of the forcing `-(λ u + H(x, Du))` on `ℝⁿ × (0, T']`, such that
`∂_e u(x, t) = S(ε t) ∂_e u₀ (x) + ∫₀ᵗ S(ε (t - s)) h(s) ds`. -/
theorem closed_dx1_rep (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam) (hH : ContDiff ℝ 2 (hamF H))
    {R C0 C1 C2 : ℝ} (hb : HamBounds H R C0 C1 C2) {T' A0 A1 A2 : ℝ} (hT' : 0 < T')
    {u : Eucl n × ℝ → ℝ} (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2)
    (hR : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 u x t‖ ≤ R) (e : Eucl n) :
    ∃ h : Eucl n × ℝ → ℝ, Continuous h ∧ (∃ Mb : ℝ, ∀ p, ‖h p‖ ≤ Mb) ∧
      (∀ y : Eucl n, ∀ s : ℝ, 0 < s → s ≤ T' →
        h (y, s) = lamDeriv lam H y (dx1 u y s) (dx2 u y s) e) ∧
      ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T', dx1 u x t e =
        heatCauchy (fun y => dx1 u y 0 e) x (ε * t) + heatDuhamelBounded ε h x t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'.le⟩
  have hA2 : 0 ≤ A2 := (norm_nonneg _).trans (hu.bound2 0 0 h0)
  have hH1 : ContDiff ℝ 1 (hamF H) := hH.of_le (by norm_num)
  have hUc : Continuous (fun p : Eucl n × ℝ => u (p.1, clampTime T' p.2)) :=
    continuous_clamp_comp hT'.le hu.heat.cont
  have hPc : Continuous (fun p : Eucl n × ℝ => dx1 u p.1 (clampTime T' p.2)) :=
    continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx1 u p.1 p.2) hT'.le hu.dx1_cont
  have hQc : Continuous (fun p : Eucl n × ℝ => dx2 u p.1 (clampTime T' p.2)) :=
    continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx2 u p.1 p.2) hT'.le hu.dx2_cont
  have hcm := clampTime_mem hT'.le
  have hUP : ∀ x s, HasFDerivAt (fun y : Eucl n => u (y, clampTime T' s))
      (dx1 u x (clampTime T' s)) x := fun x s =>
    ((hu.smooth _ (hcm s)).differentiable (by norm_num) x).hasFDerivAt
  have hPQ : ∀ x s, HasFDerivAt (fun y : Eucl n => dx1 u y (clampTime T' s))
      (dx2 u x (clampTime T' s)) x := fun x s =>
    (((hu.smooth _ (hcm s)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      x).hasFDerivAt
  have hcl := isDuhamelForcing_lam (lam := lam) (H := H) hlam hH hb (B := A2 + 1)
    (by linarith) (U := fun p : Eucl n × ℝ => u (p.1, clampTime T' p.2)) (RU := A0)
    (P := fun p : Eucl n × ℝ => dx1 u p.1 (clampTime T' p.2))
    (Q := fun p : Eucl n × ℝ => dx2 u p.1 (clampTime T' p.2)) hUc hPc hQc hUP hPQ
    (fun p => hu.bound0 p.1 _ (hcm p.2)) (fun p => hR p.1 _ (hcm p.2))
    (fun p => (hu.bound2 p.1 _ (hcm p.2)).trans (by linarith))
  set fcl := lamForcing lam H (fun p : Eucl n × ℝ => u (p.1, clampTime T' p.2))
    (fun p : Eucl n × ℝ => dx1 u p.1 (clampTime T' p.2)) with hfcl
  have hg : ContDiff ℝ 2 (fun y => u (y, 0)) := hu.smooth 0 h0
  have hpde : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) T',
      deriv (fun s => u (p.1, s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = fcl p := by
    intro p hp
    have h := hu.eq p hp
    have hc : clampTime T' p.2 = p.2 := clampTime_of_mem ⟨hp.2.1.le, hp.2.2.le⟩
    have e1 : fcl p = -(lam * u p) + -H p.1 (gradient (fun y => u (y, p.2)) p.1) := by
      simp only [hfcl, lamForcing, viscousForcing, hc]
      rfl
    rw [e1]
    linarith [h]
  have hrep := heat_viscous_duhamel_representation hn hε hT' hcl.toOn (g := fun y => u (y, 0))
    hg.continuous (fun y => hu.bound0 y 0 h0) hu.heat hpde (fun x => rfl)
    (B := A0) (fun x t ht => by
      rw [← Real.norm_eq_abs]; exact hu.bound0 x t ht)
  have hdx : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T', dx1 u x t e =
      heatCauchy (fun y => fderiv ℝ (fun y => u (y, 0)) y e) x (ε * t) +
        heatDuhamelBounded ε (dirDeriv fcl e) x t := by
    intro x t ht
    have hεt : 0 < ε * t := mul_pos hε ht.1
    have hfun : (fun z => u (z, t)) = fun z => heatCauchy (fun y => u (y, 0)) z (ε * t) +
        heatDuhamelBounded ε fcl z t := funext fun z => hrep z t ht
    have hU : HasFDerivAt (fun z => u (z, t)) (dx1 u x t) x :=
      ((hu.smooth t ⟨ht.1.le, ht.2⟩).differentiable (by norm_num) x).hasFDerivAt
    have hfd := fderiv_heatCauchy_eq (hg.of_le (by norm_num)) (fun y => hu.bound0 y 0 h0)
      (fun y => hu.bound1 y 0 h0) x hεt
    have hS : HasFDerivAt (fun z => heatCauchy (fun y => u (y, 0)) z (ε * t))
        (fderiv ℝ (fun z => heatCauchy (fun y => u (y, 0)) z (ε * t)) x) x :=
      hfd.1.hasFDerivAt
    have hD : HasFDerivAt (fun z => heatDuhamelBounded ε fcl z t)
        (heatDuhamelBoundedGrad ε fcl x t) x :=
      hasFDerivAt_heatDuhamelBounded hε hcl.cont hcl.bound x ht.1
    rw [hfun] at hU
    have huniq := hU.unique (hS.add hD)
    have := congrArg (fun L : Eucl n →L[ℝ] ℝ => L e) huniq
    simp only [add_apply] at this
    rw [this, hfd.2.1 e, heatDuhamelBoundedGrad_apply hε hcl x ht.1 e]
  refine ⟨dirDeriv fcl e, hcl.dir_cont e, ⟨_, hcl.dir_bound e⟩, ?_, ?_⟩
  · intro y s hs hsT
    have hsC : clampTime T' s = s := clampTime_of_mem ⟨hs.le, hsT⟩
    have hd1 : dirDeriv fcl e (y, s) =
        lamDeriv lam H y (dx1 u y (clampTime T' s)) (dx2 u y (clampTime T' s)) e := by
      have := fderiv_lamForcing (lam := lam) (H := H) hH1
        (U := fun p : Eucl n × ℝ => u (p.1, clampTime T' p.2))
        (P := fun p : Eucl n × ℝ => dx1 u p.1 (clampTime T' p.2))
        (Q := fun p : Eucl n × ℝ => dx2 u p.1 (clampTime T' p.2)) hUP hPQ (y, s)
      show fderiv ℝ (fun z => fcl (z, s)) y e = _
      rw [hfcl]
      exact congrArg (fun L : Eucl n →L[ℝ] ℝ => L e) this
    rw [hd1, hsC]
  · intro x t ht
    have := hdx x t ht
    exact this

/-- **Duhamel's representation of `D²u`.**  The derivative in the direction `e'` of the
representation of `∂_e u`: `D²u(x, t)(e', e) = D S(ε t) ∂_e u₀ (x) e' + (D ∫ S h)(x) e'`. -/
theorem closed_dx2_rep (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam) (hH : ContDiff ℝ 2 (hamF H))
    {R C0 C1 C2 : ℝ} (hb : HamBounds H R C0 C1 C2) {T' A0 A1 A2 : ℝ} (hT' : 0 < T')
    {u : Eucl n × ℝ → ℝ} (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2)
    (hR : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 u x t‖ ≤ R) (e : Eucl n) :
    ∃ h : Eucl n × ℝ → ℝ, Continuous h ∧ (∃ Mb : ℝ, ∀ p, ‖h p‖ ≤ Mb) ∧
      (∀ y : Eucl n, ∀ s : ℝ, 0 < s → s ≤ T' →
        h (y, s) = lamDeriv lam H y (dx1 u y s) (dx2 u y s) e) ∧
      ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T', ∀ e' : Eucl n, dx2 u x t e' e =
        fderiv ℝ (fun z => heatCauchy (fun y => dx1 u y 0 e) z (ε * t)) x e' +
          heatDuhamelBoundedGrad ε h x t e' := by
  obtain ⟨h, hc, ⟨Mb, hMb⟩, hid, hrep⟩ := closed_dx1_rep hn hε hlam hH hb hT' hu hR e
  refine ⟨h, hc, ⟨Mb, hMb⟩, hid, ?_⟩
  intro x t ht e'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'.le⟩
  have hεt : 0 < ε * t := mul_pos hε ht.1
  have hsm : ContDiff ℝ 2 (fun y => u (y, t)) := hu.smooth t ⟨ht.1.le, ht.2⟩
  have hU : HasFDerivAt (fun y => dx1 u y t e) ((dx2 u x t).flip e) x :=
    hasFDerivAt_dx1_dir hsm x e
  have hg1 : ContDiff ℝ 1 (fun y => dx1 u y 0 e) :=
    ((hu.smooth 0 h0).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hM1 : ∀ y, ‖dx1 u y 0 e‖ ≤ A1 * ‖e‖ := fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hu.bound1 y 0 h0) (norm_nonneg _))
  have hS : HasFDerivAt (fun z => heatCauchy (fun y => dx1 u y 0 e) z (ε * t))
      (fderiv ℝ (fun z => heatCauchy (fun y => dx1 u y 0 e) z (ε * t)) x) x :=
    (heatCauchy_fderiv_norm_le hg1.continuous hM1 x hεt).1.hasFDerivAt
  have hD : HasFDerivAt (fun z => heatDuhamelBounded ε h z t)
      (heatDuhamelBoundedGrad ε h x t) x :=
    hasFDerivAt_heatDuhamelBounded hε hc hMb x ht.1
  have hfun : (fun y => dx1 u y t e) = fun y => heatCauchy (fun y => dx1 u y 0 e) y (ε * t) +
      heatDuhamelBounded ε h y t := funext fun y => hrep y t ht
  rw [hfun] at hU
  have huniq := hU.unique (hS.add hD)
  have := congrArg (fun L : Eucl n →L[ℝ] ℝ => L e') huniq
  simp only [add_apply, ContinuousLinearMap.flip_apply] at this
  exact this

end Representation

section Estimates

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The Duhamel part of `D²u(x, t)(e', e)` is at most
`‖e‖ ‖e'‖ c₁ ∫₀ᵗ (ε (t - s))^{-1/2} (λ R + C₁ + C₁ z(s)) ds` for any measurable bounded
`z ≥ ‖D²u(·, s)‖_∞`. -/
theorem closed_dx2_sub_le (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ContDiff ℝ 2 (hamF H)) {R C0 C1 C2 : ℝ} (hb : HamBounds H R C0 C1 C2) {T' A0 A1 A2 : ℝ}
    (hT' : 0 < T') {u : Eucl n × ℝ → ℝ} (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2)
    (hR : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 u x t‖ ≤ R) {z : ℝ → ℝ}
    (hz : Measurable z) (hzb : ∃ Zb : ℝ, ∀ s ∈ Icc (0 : ℝ) T', |z s| ≤ Zb)
    (hzu : ∀ y : Eucl n, ∀ s : ℝ, 0 < s → s ≤ T' → ‖dx2 u y s‖ ≤ z s)
    (x : Eucl n) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T') (e e' : Eucl n) :
    |dx2 u x t e' e - fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'| ≤
      ‖e‖ * ‖e'‖ * (2 ^ ((n : ℝ) / 2) *
        ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * z s)) := by
  obtain ⟨h, hc, ⟨Mb, hMb⟩, hid, hrep⟩ := closed_dx2_rep hn hε hlam hH hb hT' hu hR e
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'.le⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 0 h0)
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (hb 0 0 (by simpa using hR0)).2.1
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  have hsing : IsSingularForcing h Mb 0 :=
    { a_nonneg := hMb0
      b_nonneg := le_rfl
      cont := hc.continuousOn
      bound := fun y s _ => by simpa [singBound] using hMb (y, s) }
  have hsub : dx2 u x t e' e - fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t))
      x e' = heatDuhamelBoundedGrad ε h x t e' := by
    rw [hrep x t ht e']; ring
  obtain ⟨Zb, hZb⟩ := hzb
  set m : ℝ → ℝ := fun s => ‖e‖ * (lam * R + C1 + C1 * z s) with hm
  have hmeas : Measurable m := measurable_const.mul
    (measurable_const.add (measurable_const.mul hz))
  have hmb : ∃ Mm : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ‖m s‖ ≤ Mm := by
    refine ⟨‖e‖ * (lam * R + C1 + C1 * Zb), fun s hs => ?_⟩
    have hsT : s ∈ Icc (0 : ℝ) T' := ⟨hs.1, hs.2.trans ht.2⟩
    have hzs : |z s| ≤ Zb := hZb s hsT
    have hlr : 0 ≤ lam * R := mul_nonneg hlam hR0
    simp only [hm]
    rw [norm_mul, norm_norm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    calc |lam * R + C1 + C1 * z s| ≤ |lam * R + C1| + |C1 * z s| := abs_add_le _ _
      _ ≤ (lam * R + C1) + C1 * Zb := by
          refine add_le_add (le_of_eq (abs_of_nonneg (by linarith))) ?_
          rw [abs_mul, abs_of_nonneg hC1]
          exact mul_le_mul_of_nonneg_left hzs hC1
      _ = lam * R + C1 + C1 * Zb := by ring
  have hmh : ∀ y s, 0 < s → s ≤ t → ‖h (y, s)‖ ≤ m s := by
    intro y s hs hst
    rw [hid y s hs (hst.trans ht.2)]
    have h1 := norm_lamDeriv_apply_le hlam hb (x := y) (ℓ := dx1 u y s) (Qm := dx2 u y s)
      (hR y s ⟨hs.le, hst.trans ht.2⟩) e
    refine h1.trans ?_
    simp only [hm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hq : ‖dx2 u y s‖ ≤ z s := hzu y s hs (hst.trans ht.2)
    have hq0 : 0 ≤ ‖dx2 u y s‖ := norm_nonneg _
    have : max 1 ‖dx2 u y s‖ ≤ 1 + z s := max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hC1]
  have hg := norm_heatDuhamelBoundedGrad_le_integral_meas hε hsing hmeas ht.1 hmb hmh x
  have hint : ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s =
      ‖e‖ * ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * z s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [hm]
    ring
  rw [hint] at hg
  rw [hsub]
  calc |heatDuhamelBoundedGrad ε h x t e'| ≤ ‖heatDuhamelBoundedGrad ε h x t e'‖ :=
        (Real.norm_eq_abs _).symm.le
    _ ≤ ‖heatDuhamelBoundedGrad ε h x t‖ * ‖e'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 ^ ((n : ℝ) / 2) * (‖e‖ * ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) *
          (lam * R + C1 + C1 * z s))) * ‖e'‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ = ‖e‖ * ‖e'‖ * (2 ^ ((n : ℝ) / 2) *
          ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * z s)) := by
        ring

/-- The free term of `D²u(x, t)(e', e)` is at most `‖D²u₀‖ ‖e‖ ‖e'‖`. -/
theorem closed_free_le_A2d (hε : 0 < ε) {T' A0 A1 A2 A2d : ℝ} (hT' : 0 < T')
    {u : Eucl n × ℝ → ℝ} (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2)
    (hA2d : ∀ y : Eucl n, ‖dx2 u y 0‖ ≤ A2d) (x : Eucl n) {t : ℝ} (ht : 0 < t) (e e' : Eucl n) :
    |fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'| ≤
      A2d * ‖e‖ * ‖e'‖ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'.le⟩
  have hsm : ContDiff ℝ 2 (fun y => u (y, 0)) := hu.smooth 0 h0
  have hg1 : ContDiff ℝ 1 (fun y => dx1 u y 0 e) :=
    (hsm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hM1 : ∀ y, ‖dx1 u y 0 e‖ ≤ A1 * ‖e‖ := fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hu.bound1 y 0 h0) (norm_nonneg _))
  have hL : ∀ y, ‖fderiv ℝ (fun y => dx1 u y 0 e) y‖ ≤ A2d * ‖e‖ := fun y => by
    rw [(hasFDerivAt_dx1_dir hsm y e).fderiv]
    exact (norm_flip_apply_le _ _).trans (mul_le_mul_of_nonneg_right (hA2d y) (norm_nonneg _))
  have hfd := (fderiv_heatCauchy_eq hg1 hM1 hL x (mul_pos hε ht)).2.2
  calc |fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'|
      ≤ ‖fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'‖ :=
        (Real.norm_eq_abs _).symm.le
    _ ≤ ‖fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x‖ * ‖e'‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (A2d * ‖e‖) * ‖e'‖ := mul_le_mul_of_nonneg_right hfd (norm_nonneg _)
    _ = A2d * ‖e‖ * ‖e'‖ := rfl

/-- **The integral inequality for `D²u`**: for every measurable bounded `z ≥ ‖D²u(·, s)‖_∞`,
`‖D²u(x, t)‖ ≤ F + c₁ ∫₀ᵗ (ε (t - s))^{-1/2} (λ R + C₁ + C₁ z(s)) ds`, where `F ‖e‖ ‖e'‖` bounds the
free term `D S(ε t) ∂_e u₀ · e'`. -/
theorem closed_dx2_norm_le (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ContDiff ℝ 2 (hamF H)) {R C0 C1 C2 : ℝ} (hb : HamBounds H R C0 C1 C2) {T' A0 A1 A2 : ℝ}
    (hT' : 0 < T') {u : Eucl n × ℝ → ℝ} (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2)
    (hR : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 u x t‖ ≤ R) {z : ℝ → ℝ}
    (hz : Measurable z) (hz0 : ∀ s ∈ Icc (0 : ℝ) T', 0 ≤ z s)
    (hzb : ∃ Zb : ℝ, ∀ s ∈ Icc (0 : ℝ) T', |z s| ≤ Zb)
    (hzu : ∀ y : Eucl n, ∀ s : ℝ, 0 < s → s ≤ T' → ‖dx2 u y s‖ ≤ z s)
    (x : Eucl n) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T') {F : ℝ} (hF : 0 ≤ F)
    (hfree : ∀ e e' : Eucl n,
      |fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'| ≤ F * ‖e‖ * ‖e'‖) :
    ‖dx2 u x t‖ ≤ F + 2 ^ ((n : ℝ) / 2) *
      ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * z s) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'.le⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 0 h0)
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (hb 0 0 (by simpa using hR0)).2.1
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * z s) := by
    refine intervalIntegral.integral_nonneg ht.1.le (fun s hs => ?_)
    refine mul_nonneg (Real.rpow_nonneg (mul_nonneg hε.le (by linarith [hs.2])) _) ?_
    have := hz0 s ⟨hs.1, hs.2.trans ht.2⟩
    have : 0 ≤ lam * R := mul_nonneg hlam hR0
    nlinarith [mul_nonneg hC1 (hz0 s ⟨hs.1, hs.2.trans ht.2⟩)]
  set K : ℝ := F + 2 ^ ((n : ℝ) / 2) *
      ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * z s) with hK
  have hK0 : 0 ≤ K := add_nonneg hF (mul_nonneg (by positivity) hI)
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun e' => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (norm_nonneg _)) fun e => ?_
  have h1 := closed_dx2_sub_le hn hε hlam hH hb hT' hu hR hz hzb hzu x ht e e'
  have h2 := hfree e e'
  rw [Real.norm_eq_abs]
  calc |dx2 u x t e' e| = |(dx2 u x t e' e - fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e)
          z' (ε * t)) x e') + fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z'
          (ε * t)) x e'| := by rw [sub_add_cancel]
    _ ≤ |dx2 u x t e' e - fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t))
          x e'| + |fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'| :=
        abs_add_le _ _
    _ ≤ ‖e‖ * ‖e'‖ * (2 ^ ((n : ℝ) / 2) * ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) *
          (lam * R + C1 + C1 * z s)) + F * ‖e‖ * ‖e'‖ := add_le_add h1 h2
    _ = K * ‖e'‖ * ‖e‖ := by rw [hK]; ring

end Estimates

section Gronwall

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The constant of the second-derivative bound:
`2 (A₂ + 2 A √T) exp ((16 B² + 1) T)` with `A = c₁ ε^{-1/2} (λ R + C₁)`, `B = c₁ ε^{-1/2} C₁`,
`c₁ = 2^{n/2}` (the constants of `weaklySingular_gronwall`). -/
def secondConst (n : ℕ) (ε lam R C1 A2 T : ℝ) : ℝ :=
  2 * (A2 + 2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * √T) *
    rexp ((16 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * C1) ^ 2 + 1) * T)

theorem secondConst_mono {R C1 A2 T T' : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (hC1 : 0 ≤ C1) (hA2 : 0 ≤ A2) (hT : 0 ≤ T) (hTT : T ≤ T') :
    secondConst n ε lam R C1 A2 T ≤ secondConst n ε lam R C1 A2 T' := by
  unfold secondConst
  have hc : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) := by positivity
  have hA : 0 ≤ 2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1) :=
    mul_nonneg hc (by positivity)
  have hs : √T ≤ √T' := Real.sqrt_le_sqrt hTT
  have hB : 0 ≤ 16 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * C1) ^ 2 + 1 := by positivity
  have he : rexp ((16 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * C1) ^ 2 + 1) * T) ≤
      rexp ((16 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * C1) ^ 2 + 1) * T') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTT hB)
  have h1 : A2 + 2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * √T ≤
      A2 + 2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * √T' := by
    gcongr
  have h2 : 0 ≤ A2 + 2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * √T := by
    positivity
  have h3 : 0 ≤ A2 + 2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * √T' := by
    positivity
  calc _ ≤ 2 * (A2 + 2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * √T') *
        rexp ((16 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * C1) ^ 2 + 1) * T) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by linarith)

theorem le_secondConst_A2 {R C1 A2 T : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (hC1 : 0 ≤ C1) (hA2 : 0 ≤ A2) (hT : 0 ≤ T) : A2 ≤ secondConst n ε lam R C1 A2 T := by
  unfold secondConst
  have hA : 0 ≤ 2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * √T := by
    positivity
  have h1 : 1 ≤ rexp ((16 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * C1) ^ 2 + 1) * T) :=
    Real.one_le_exp (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (A2 + 2 * (2 ^ ((n : ℝ) / 2) *
    ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * √T))]

/-- **G3: the second-derivative bound.**  Let `u` be a classical solution of
`u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × [0, T']` (with `u`, `Du`, `D²u` continuous and bounded up to
`t = 0`), `H ∈ C²`, `‖Du‖ ≤ R` on `ℝⁿ × [0, T']`, `‖D²u(·, 0)‖ ≤ A₂`, and `C₁` a bound for `‖DH‖`
on `ℝⁿ × B(0, R)`.  Then `‖D²u(x, t)‖ ≤ secondConst n ε λ R C₁ A₂ T'` for `t ∈ [0, T']`, a constant
that depends only on `n, ε, λ, R, C₁, A₂, T'` (not on `u`, nor on the qualitative bound of `D²u`).
Role in the chain: it makes the local time of `viscous_hj_local_existence_fromL`, which depends on a
bound for `D²u` at the restart time, uniform in the continuation (item 3). -/
theorem hj_second_derivative_bound (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ContDiff ℝ 2 (hamF H)) {R C0 C1 C2 : ℝ} (hb : HamBounds H R C0 C1 C2)
    {T' A0 A1 A2 A2d : ℝ} (hT' : 0 < T') {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2)
    (hR : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 u x t‖ ≤ R)
    (hA2d : ∀ y : Eucl n, ‖dx2 u y 0‖ ≤ A2d) :
    ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx2 u x t‖ ≤ secondConst n ε lam R C1 A2d T' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'.le⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 0 h0)
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (hb 0 0 (by simpa using hR0)).2.1
  have hA2d0 : 0 ≤ A2d := (norm_nonneg _).trans (hA2d 0)
  set z : ℝ → ℝ := secondSup T' u with hzdef
  have hzm : Measurable z := hu.measurable_secondSup hT'.le
  have hz0 : ∀ s ∈ Icc (0 : ℝ) T', 0 ≤ z s := fun s _ => hu.secondSup_nonneg hT'.le s
  have hzA : ∀ s, z s ≤ A2 := fun s => hu.secondSup_le_A2 hT'.le s
  have hzb : ∃ Zb : ℝ, ∀ s ∈ Icc (0 : ℝ) T', |z s| ≤ Zb :=
    ⟨A2, fun s hs => by rw [abs_of_nonneg (hz0 s hs)]; exact hzA s⟩
  have hzu : ∀ y : Eucl n, ∀ s : ℝ, 0 < s → s ≤ T' → ‖dx2 u y s‖ ≤ z s :=
    fun y s hs hsT => hu.le_secondSup hT'.le y ⟨hs.le, hsT⟩
  -- the integral inequality for `z`
  set c : ℝ := 2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hineq : ∀ t ∈ Ioc (0 : ℝ) T', z t ≤ A2d +
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * (c * (lam * R + C1) + (c * C1) * z s) := by
    intro t ht
    have hint : 2 ^ ((n : ℝ) / 2) *
        ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * z s) =
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * (c * (lam * R + C1) + (c * C1) * z s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [uIcc_of_le ht.1.le] at hs
      have hts : 0 ≤ t - s := by linarith [hs.2]
      simp only [hc]
      rw [Real.mul_rpow hε.le hts]
      ring
    have hmain : ∀ x : Eucl n, ‖dx2 u x t‖ ≤ A2d + 2 ^ ((n : ℝ) / 2) *
        ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * z s) :=
      fun x => closed_dx2_norm_le hn hε hlam hH hb hT' hu hR hzm hz0 hzb hzu x ht hA2d0
        (fun e e' => closed_free_le_A2d hε hT' hu hA2d x ht.1 e e')
    have hz_t : z t = ⨆ x : Eucl n, ‖dx2 u x t‖ := by
      simp only [hzdef, secondSup, clampTime_of_mem (⟨ht.1.le, ht.2⟩ : t ∈ Icc (0 : ℝ) T')]
    rw [← hint, hz_t]
    exact ciSup_le hmain
  have hG := AnalysisBase.TimeSpaces.weaklySingular_gronwall (z := z) hzm hT' hA2d0
    (A := c * (lam * R + C1))
    (B := c * C1) (Y₀ := A2) (mul_nonneg hc0 (add_nonneg (mul_nonneg hlam hR0) hC1))
    (mul_nonneg hc0 hC1)
    (fun s hs => hz0 s ⟨hs.1.le, hs.2⟩) (fun s _ => hzA s) hineq
  intro x t ht
  have hconst : secondConst n ε lam R C1 A2d T' =
      2 * (A2d + 2 * (c * (lam * R + C1)) * √T') * rexp ((16 * (c * C1) ^ 2 + 1) * T') := rfl
  rcases ht.1.eq_or_lt with h00 | hpos
  · subst h00
    exact (hA2d x).trans (le_secondConst_A2 hε hlam hR0 hC1 hA2d0 hT'.le)
  · have := hG t ⟨hpos, ht.2⟩
    rw [hconst]
    exact (hu.le_secondSup hT'.le x ht).trans this

end Gronwall

end PDEBase.Parabolic

end
