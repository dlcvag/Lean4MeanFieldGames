/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierTrace

/-!
# The trace estimate for the half kernel

`main.tex` 2336–2371. With `Ψ(s) = ∫_s^1 ζ̂` and `Φ(t,y) = Ψ(t/τ) ξ^{-d} ζ̄(y/ξ)`, the half
kernel is `K_{ξ,τ} = -∂ₜ Φ`, so `halfMollify_trace_identity` applies, and
`halfMollify_halfKernel_trace_bound` gives, for `ξ < 1/2`, `0 < τ ≤ T`, `ζ̂, ζ̄ ≥ 0`,
`|υ_{ξ,τ}(0,x) - ∫_𝕋 a φ_x(0,·)| ≤ ξ^{-d} ‖ζ̄‖_∞ |τ_υ|((0,τ) × 𝕋)`,
with `φ_x = shiftTest Φ (0,x)` (the periodization of `ξ^{-d} ζ̄((· - x)/ξ)` at time `0`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- `Ψ(s) = ∫_s^1 ζ̂`. -/
def profile (ζt : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in s..1, ζt r

theorem hasDerivAt_profile {ζt : ℝ → ℝ} (hζ : Continuous ζt) (s : ℝ) :
    HasDerivAt (profile ζt) (-ζt s) s := by
  have h := (hζ.integral_hasStrictDerivAt 1 s).hasDerivAt.neg
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [profile]
  rw [intervalIntegral.integral_symm]
  rfl

theorem contDiff_profile {ζt : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζt) : ContDiff ℝ ∞ (profile ζt) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_profile hζ.continuous s).differentiableAt, ?_⟩
  have : deriv (profile ζt) = fun s => -ζt s :=
    funext fun s => (hasDerivAt_profile hζ.continuous s).deriv
  rw [this]
  exact hζ.neg

theorem profile_eq_zero {ζt : ℝ → ℝ} (hζt : Function.support ζt ⊆ Ioo 0 1) {s : ℝ}
    (hs : 1 ≤ s) : profile ζt s = 0 := by
  unfold profile
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans
    (by simp)
  rw [uIcc_of_le hs] at hr
  by_contra h
  exact absurd (hζt h).2 (not_lt.2 hr.1)

theorem profile_nonneg {ζt : ℝ → ℝ} (hζt : Function.support ζt ⊆ Ioo 0 1)
    (hζ0 : ∀ r, 0 ≤ ζt r) (s : ℝ) : 0 ≤ profile ζt s := by
  by_cases hs : s ≤ 1
  · exact intervalIntegral.integral_nonneg hs fun r _ => hζ0 r
  · rw [profile_eq_zero hζt (not_le.1 hs).le]

theorem profile_le_one {ζt : ℝ → ℝ} (hζt : Function.support ζt ⊆ Ioo 0 1)
    (hζ0 : ∀ r, 0 ≤ ζt r) (hζc : Continuous ζt) (hζcs : HasCompactSupport ζt)
    (hζ1 : ∫ r, ζt r = 1) (s : ℝ) : profile ζt s ≤ 1 := by
  by_cases hs : s ≤ 1
  · unfold profile
    rw [intervalIntegral.integral_of_le hs, ← hζ1]
    exact setIntegral_le_integral (hζc.integrable_of_hasCompactSupport hζcs)
      (Eventually.of_forall hζ0)
  · rw [profile_eq_zero hζt (not_le.1 hs).le]; exact zero_le_one

/-- The half kernel vanishes at times `≤ 0` and `≥ τ`. -/
theorem halfKernel_eq_zero_of_not_mem {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ}
    {τ ξ : ℝ} (hζt : Function.support ζt ⊆ Ioo 0 1) (hτ : 0 < τ)
    {v : ℝ × EuclideanSpace ℝ (Fin d)} (hv : v.1 ≤ 0 ∨ τ ≤ v.1) :
    halfKernel ζt ζx τ ξ v = 0 := by
  have : ζt (v.1 / τ) = 0 := by
    by_contra h
    obtain ⟨h1, h2⟩ := hζt h
    rcases hv with hv | hv
    · exact absurd ((div_pos_iff_of_pos_right hτ).1 h1) (not_lt.2 hv)
    · exact absurd ((div_lt_one hτ).1 h2) (not_lt.2 hv)
  simp [halfKernel, this]

/-- The primitive `Φ(t,y) = Ψ(t/τ) ξ^{-d} ζ̄(y/ξ)` of the half kernel in time. -/
def halfPrimitive (ζt : ℝ → ℝ) (ζx : EuclideanSpace ℝ (Fin d) → ℝ) (τ ξ : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  profile ζt (p.1 / τ) * ((ξ ^ d)⁻¹ * ζx (ξ⁻¹ • p.2))

theorem contDiff_halfPrimitive {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ : ℝ}
    (hζt : ContDiff ℝ ∞ ζt) (hζx : ContDiff ℝ ∞ ζx) :
    ContDiff ℝ ∞ (halfPrimitive ζt ζx τ ξ) := by
  unfold halfPrimitive
  exact ((contDiff_profile hζt).comp (contDiff_fst.div_const τ)).mul
    (contDiff_const.mul (hζx.comp (contDiff_snd.const_smul ξ⁻¹)))

/-- `K_{ξ,τ} = -∂ₜ Φ`. -/
theorem fderiv_halfPrimitive {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ : ℝ}
    (hζt : ContDiff ℝ ∞ ζt) (hζx : ContDiff ℝ ∞ ζx) (hτ : 0 < τ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (halfPrimitive ζt ζx τ ξ) p (1, 0) = -halfKernel ζt ζx τ ξ p := by
  set B : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • y) with hB
  have hBd : Differentiable ℝ B :=
    (contDiff_const.mul (hζx.comp (contDiff_id.const_smul ξ⁻¹))).differentiable (by simp)
  set L : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    τ⁻¹ • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) with hL
  have hLq : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), L q = q.1 / τ := fun q => by
    simp [hL, div_eq_inv_mul]
  have hA : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => profile ζt (q.1 / τ))
      (-ζt (p.1 / τ) • L) p := by
    have := (hasDerivAt_profile hζt.continuous (L p)).comp_hasFDerivAt p
      (L.hasFDerivAt (x := p))
    rw [hLq p] at this
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin d) => profile ζt (q.1 / τ)) =
        profile ζt ∘ ⇑L := by
      funext q; simp [hLq]
    rw [hfun]
    exact this
  have hB' : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => B q.2)
      ((fderiv ℝ B p.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) p :=
    (hBd p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h := hA.mul hB'
  change HasFDerivAt (halfPrimitive ζt ζx τ ξ) _ p at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    map_zero, smul_eq_mul, halfKernel, hB, hLq]
  ring

theorem halfPrimitive_eq_zero_far {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ : ℝ}
    (hζxs : Function.support ζx ⊆ Metric.closedBall 0 1) (hξ : 0 < ξ)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : ξ < ‖p.2‖) : halfPrimitive ζt ζx τ ξ p = 0 := by
  have : ζx (ξ⁻¹ • p.2) = 0 := by
    by_contra h
    have := mem_closedBall_zero_iff.1 (hζxs h)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hξ.le, inv_mul_le_iff₀ hξ, mul_one] at this
    exact absurd hp (not_lt.2 this)
  simp [halfPrimitive, this]

theorem halfPrimitive_eq_zero_late {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ : ℝ}
    (hζts : Function.support ζt ⊆ Ioo 0 1) (hτ : 0 < τ) {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hp : τ ≤ p.1) : halfPrimitive ζt ζx τ ξ p = 0 := by
  simp [halfPrimitive, profile_eq_zero hζts ((one_le_div hτ).2 hp)]

/-- **The trace estimate for the half kernel** (`main.tex` 2336–2371): for `ξ < 1/2`,
`0 < τ ≤ T`, and `f = u` on `0 < t < T`,
`|υ_{ξ,τ}(0,x) - ∫_𝕋 a φ_x(0,·)| ≤ ξ^{-d} ‖ζ̄‖_∞ |τ_υ|((0,τ) × 𝕋)`, `φ_x = shiftTest Φ (0,x)`. -/
theorem halfMollify_halfKernel_trace_bound {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ' : SignedMeasure (ℝ × UnitAddTorus (Fin d))} (hBV : HasAnisotropicBV T u g τ')
    {a b : UnitAddTorus (Fin d) → ℝ} (htr : HasTimeTraces T u a b)
    {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {Mx : ℝ}
    (hζt : ContDiff ℝ ∞ ζt) (hζx : ContDiff ℝ ∞ ζx) (hζts : Function.support ζt ⊆ Ioo 0 1)
    (hζxs : Function.support ζx ⊆ Metric.closedBall 0 1) (hζt0 : ∀ r, 0 ≤ ζt r)
    (hζx0 : ∀ y, 0 ≤ ζx y) (hζtcs : HasCompactSupport ζt) (hζt1 : ∫ r, ζt r = 1)
    (hMx : ∀ y, ζx y ≤ Mx) {τ ξ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hξ : 0 < ξ) (hξ2 : ξ < 1 / 2)
    (x : EuclideanSpace ℝ (Fin d)) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : ∀ q : ℝ × UnitAddTorus (Fin d), 0 < q.1 → q.1 < T → f q = u q) :
    |halfMollify (halfKernel ζt ζx τ ξ) f (0, x) -
        ∫ y, a y * (shiftTest (contDiff_halfPrimitive (τ := τ) (ξ := ξ) hζt hζx)
          (R := ξ) (fun _ hp => halfPrimitive_eq_zero_far hζxs hξ hp) (0, x)).toCylinder (0, y)
          ∂torusMeasure d| ≤
      ((ξ ^ d)⁻¹ * Mx) * (τ'.variation (Prod.fst ⁻¹' Ioo 0 τ)).toReal := by
  have hid := halfMollify_trace_identity hBV htr (contDiff_halfKernel hζt hζx)
    (hasCompactSupport_halfKernel hζts hζxs hτ hξ)
    (fun v hv => halfKernel_eq_zero_of_not_mem hζts hτ (Or.inl hv))
    (fun v hv => halfKernel_eq_zero_of_not_mem hζts hτ (Or.inr (hτT.trans hv)))
    (contDiff_halfPrimitive hζt hζx) (R := ξ) (fun _ hp => halfPrimitive_eq_zero_far hζxs hξ hp)
    (fun p hp => halfPrimitive_eq_zero_late hζts hτ (hτT.trans hp))
    (fun p => fderiv_halfPrimitive hζt hζx hτ p) x hf
  set φ := shiftTest (contDiff_halfPrimitive (τ := τ) (ξ := ξ) hζt hζx)
    (R := ξ) (fun _ hp => halfPrimitive_eq_zero_far hζxs hξ hp) (0, x) with hφ
  rw [hid, add_sub_cancel_right]
  have hCpt : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
      |halfPrimitive ζt ζx τ ξ (p - (0, x))| ≤ (ξ ^ d)⁻¹ * Mx := by
    intro p
    unfold halfPrimitive
    have h1 := profile_nonneg hζts hζt0 ((p - (0, x)).1 / τ)
    have h2 := profile_le_one hζts hζt0 hζt.continuous hζtcs hζt1 ((p - (0, x)).1 / τ)
    have h3 : 0 ≤ (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • (p - (0, x)).2) :=
      mul_nonneg (inv_nonneg.2 (pow_pos hξ d).le) (hζx0 _)
    have h4 : (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • (p - (0, x)).2) ≤ (ξ ^ d)⁻¹ * Mx :=
      mul_le_mul_of_nonneg_left (hMx _) (inv_nonneg.2 (pow_pos hξ d).le)
    rw [abs_of_nonneg (mul_nonneg h1 h3)]
    calc _ ≤ 1 * ((ξ ^ d)⁻¹ * ζx (ξ⁻¹ • (p - (0, x)).2)) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ _ := by linarith
  have hC : ∀ z : ℝ × UnitAddTorus (Fin d), |φ.toCylinder z| ≤ (ξ ^ d)⁻¹ * Mx := fun z =>
    abs_periodizeX_le (x := x) (r := ξ) hξ2
      (fun p hp => halfPrimitive_eq_zero_far hζxs hξ (by simpa using hp)) hCpt _
  have hr : ∀ z : ℝ × UnitAddTorus (Fin d), τ ≤ z.1 → φ.toCylinder z = 0 := by
    intro z hz
    change periodizeX (fun w => halfPrimitive ζt ζx τ ξ (w - (0, x))) (cylinderSection d z) = 0
    unfold periodizeX
    refine (tsum_congr fun n => ?_).trans tsum_zero
    exact halfPrimitive_eq_zero_late hζts hτ (by simpa [cylinderSection] using hz)
  exact abs_integral_vec_le hBV.2.2.2.1 hC hr

end

end AnalysisBase.BoundedVariation
