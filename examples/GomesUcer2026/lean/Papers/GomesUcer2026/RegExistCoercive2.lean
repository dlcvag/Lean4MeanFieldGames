/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.RegExistCoercive

/-!
# Regularized existence, step 7: coercivity of `A_ε` (integrated part)

Gomes and Üçer, `main.tex` 1521–1546. The difference
`⟨A_ε[μ, υ] - A_ε[0, u_T], (μ, υ - u_T)⟩` is the integral of the sum of the two brackets of
`RegExistCoercive.lean`; its lower bound `(1/C) ∫ μ^β + ε c (∫ |Dν|^γ + ∫ |ν_t|^γ) - C` is
compared with the norms of `X`
(`‖μ‖_{L^β}^β = ∫ μ^β` for `μ ≥ 0`, and, with the terminal Poincaré inequality for the value
coordinate, `‖ν‖_{W^{1,γ}}^γ ≤ c (∫ |Dν|^γ + ∫ |ν_t|^γ)` for `ν ∈ W^{1,γ}_T`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Norms

variable {Ω E' : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E']

/-- `‖f‖_{L^r}^r = ∫ ‖f‖^r`. -/
theorem norm_rpow_eq_integral {r : ℝ} (hr : 0 < r) (f : Lp E' (ENNReal.ofReal r) μ) :
    ‖f‖ ^ r = ∫ z, ‖f z‖ ^ r ∂μ := by
  have hp0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hptop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm hp0 hptop
  rw [ENNReal.toReal_ofReal hr.le] at h1
  rw [Lp.norm_def, h1, ENNReal.toReal_ofReal (by positivity)]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity) hr.ne'

end Norms

section Lin

variable {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]

theorem dt_add (u v : SobolevGraph d T g) :
    ∀ᵐ z ∂cylinderMeasure d T, dt (u + v) z = dt u z + dt v z :=
  (Lp.coeFn_add (u.1 (some none)) (v.1 (some none))).mono fun _ hz => hz

theorem dx_add (u v : SobolevGraph d T g) :
    ∀ᵐ z ∂cylinderMeasure d T, dx (u + v) z = dx u z + dx v z := by
  filter_upwards [ae_all_iff.2 fun i : Fin d =>
    Lp.coeFn_add (u.1 (some (some i))) (v.1 (some (some i)))] with z hz
  ext i
  exact hz i

end Lin

section Difference

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem liftU_zero : liftU D (0 : CylinderLp d T b × ↥(terminalWeakGraph d T g)) = liftT D := by
  simp [liftU]

/-- The difference of two values of `form` with the same test is one genuine integral. -/
theorem form_sub_eq (ε : ℝ) (m m' : CylinderLp d T b) (u u' : SobolevGraph d T g)
    (η : CylinderLp d T b) (φ : SobolevGraph d T g) :
    Integrable (fun z => (hj D m u z * η z - hj D m' u' z * η z) +
      (transport D m u φ z - transport D m' u' φ z) +
      ε * (regularizer (gamma α β) u φ z - regularizer (gamma α β) u' φ z))
      (cylinderMeasure d T) ∧
    form D ε m u η φ - form D ε m' u' η φ =
      ∫ z, ((hj D m u z * η z - hj D m' u' z * η z) +
        (transport D m u φ z - transport D m' u' φ z) +
        ε * (regularizer (gamma α β) u φ z - regularizer (gamma α β) u' φ z))
        ∂cylinderMeasure d T := by
  set μ := cylinderMeasure d T with hμ
  obtain ⟨g1, g2, g3, -⟩ := integrable_form_parts D m' u' η φ
  obtain ⟨h1, h2, h3, -⟩ := integrable_form_parts D m u η φ
  have i1 : Integrable (fun z => hj D m u z * η z - hj D m' u' z * η z) μ := h1.sub g1
  have i2 : Integrable (fun z => transport D m u φ z - transport D m' u' φ z) μ := h2.sub g2
  have i3 : Integrable (fun z => regularizer (gamma α β) u φ z -
      regularizer (gamma α β) u' φ z) μ := h3.sub g3
  have i12 : Integrable (fun z => (hj D m u z * η z - hj D m' u' z * η z) +
      (transport D m u φ z - transport D m' u' φ z)) μ := i1.add i2
  refine ⟨i12.add (i3.const_mul ε), ?_⟩
  rw [integral_add i12 (i3.const_mul ε), integral_add i1 i2, integral_sub h1 g1,
    integral_sub h2 g2, integral_const_mul, integral_sub h3 g3]
  simp only [form]
  ring

end Difference

section Bound

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- The integrated lower bound of `eq:coercive.Aepsi` (`main.tex` 1534–1546): for `μ ≥ 0`,
`⟨A_ε[μ, u_T + ν] - A_ε[0, u_T], (μ, ν)⟩ ≥ (1/C) ∫ μ^β + ε (c ∫ |Dν|^γ + ∫ |ν_t|^γ) - C'`. -/
theorem coercive_integral_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C₃ c₅ C₁₁ : ℝ, 0 < C₃ ∧ 0 < c₅ ∧
      ∀ w : CylinderLp d T b × ↥(terminalWeakGraph d T g), 0 ≤ w.1 →
        (∫ z, (w.1 z) ^ β ∂cylinderMeasure d T) / C₃ +
          ε * (c₅ * (∫ z, ‖dx (toSob d T g w.2) z‖ ^ gamma α β ∂cylinderMeasure d T) +
            ∫ z, |dt (toSob d T g w.2) z| ^ gamma α β ∂cylinderMeasure d T) - C₁₁ ≤
          (regOp D ε w - regOp D ε 0) (w - 0) := by
  have hγ := D.gamma_gt_one
  obtain ⟨K, hK0, hKb⟩ := exists_bound_dxT D
  obtain ⟨C₃, hC₃, hA⟩ := coercive_pointwise_A D hK0 hKb
  obtain ⟨c₅, c₈, hc₅, hc₈, hB⟩ := coercive_pointwise_B (F := E d) hγ hK0
  set μ := cylinderMeasure d T with hμ
  refine ⟨C₃, c₅, C₃ * ((∫ z, D.V z ^ bp β ∂μ) + μ.real univ) + ε * (c₈ * μ.real univ),
    hC₃, hc₅, ?_⟩
  intro w hw
  set ν := toSob d T g w.2 with hν
  have hsub : (regOp D ε w - regOp D ε 0) (w - 0) =
      form D ε w.1 (liftU D w) w.1 ν - form D ε 0 (liftT D) w.1 ν := by
    rw [sub_apply, sub_zero, regOp_apply, regOp_apply, liftU_zero]
    rfl
  obtain ⟨hΔint, hΔ⟩ := form_sub_eq D ε w.1 0 (liftU D w) (liftT D) w.1 ν
  rw [hsub, hΔ]
  have iμ := integrable_m_ae_nonneg D hw
  have iV := integrable_V_rpow D
  have ix := integrable_norm_dx_pow_gamma D ν
  have it := integrable_abs_dt_pow_gamma D ν
  set L : Q d → ℝ := fun z => (w.1 z ^ β / C₃ - C₃ * (D.V z ^ bp β + 1)) +
    ε * (c₅ * ‖dx ν z‖ ^ gamma α β + |dt ν z| ^ gamma α β - c₈) with hL
  have j1 : Integrable (fun z => w.1 z ^ β / C₃) μ := iμ.div_const C₃
  have j5 : Integrable (fun z => D.V z ^ bp β + 1) μ := iV.add (integrable_const 1)
  have j2 : Integrable (fun z => C₃ * (D.V z ^ bp β + 1)) μ := j5.const_mul C₃
  have j3 : Integrable (fun z => c₅ * ‖dx ν z‖ ^ gamma α β + |dt ν z| ^ gamma α β) μ :=
    (ix.const_mul c₅).add it
  have j4 : Integrable (fun z => c₅ * ‖dx ν z‖ ^ gamma α β + |dt ν z| ^ gamma α β - c₈) μ :=
    j3.sub (integrable_const c₈)
  have j6 : Integrable (fun z => w.1 z ^ β / C₃ - C₃ * (D.V z ^ bp β + 1)) μ := j1.sub j2
  have j7 : Integrable (fun z => ε * (c₅ * ‖dx ν z‖ ^ gamma α β + |dt ν z| ^ gamma α β - c₈)) μ :=
    j4.const_mul ε
  have iL : Integrable L μ := j6.add j7
  have eL : ∫ z, L z ∂μ = (∫ z, (w.1 z) ^ β ∂μ) / C₃ +
      ε * (c₅ * (∫ z, ‖dx ν z‖ ^ gamma α β ∂μ) + ∫ z, |dt ν z| ^ gamma α β ∂μ) -
      (C₃ * ((∫ z, D.V z ^ bp β ∂μ) + μ.real univ) + ε * (c₈ * μ.real univ)) := by
    have e1 : ∫ z, (w.1 z ^ β / C₃ - C₃ * (D.V z ^ bp β + 1)) ∂μ =
        (∫ z, (w.1 z) ^ β ∂μ) / C₃ - C₃ * ((∫ z, D.V z ^ bp β ∂μ) + μ.real univ) := by
      rw [integral_sub j1 j2, integral_div, integral_const_mul,
        integral_add iV (integrable_const 1),
        integral_const, smul_eq_mul, mul_one]
    have e2 : ∫ z, ε * (c₅ * ‖dx ν z‖ ^ gamma α β + |dt ν z| ^ gamma α β - c₈) ∂μ =
        ε * (c₅ * (∫ z, ‖dx ν z‖ ^ gamma α β ∂μ) + ∫ z, |dt ν z| ^ gamma α β ∂μ) -
          ε * (c₈ * μ.real univ) := by
      rw [integral_const_mul, integral_sub j3 (integrable_const c₈),
        integral_add (ix.const_mul c₅) it, integral_const_mul, integral_const, smul_eq_mul]
      ring
    simp only [hL]
    rw [integral_add j6 j7, e1, e2]
    ring
  rw [← eL]
  refine integral_mono_ae iL hΔint ?_
  have hu : liftU D w = liftT D + ν := rfl
  filter_upwards [hA, hKb, dt_add (liftT D) ν, dx_add (liftT D) ν, liftT_dt_zero D,
    liftT_dx D, Lp.coeFn_zero ℝ b μ, (Lp.coeFn_nonneg w.1).2 hw] with z hAz hKz h1 h2 h3 h4 h5 hμz
  have h5' : ((0 : ↥(CylinderLp d T b)) : Q d → ℝ) z = 0 := h5
  have hμz' : 0 ≤ (w.1 : Q d → ℝ) z := hμz
  simp only [hL, hj, transport, regularizer, hu, h1, h2, h3, h4, h5', Real.toNNReal_zero,
    zero_mul, zero_add, sub_zero, mul_zero, zero_sub, abs_zero]
  have hA' := hAz (dxT D z + dx ν z) (w.1 z) hμz'
  have hB' := hB (dxT D z + dx ν z) (dxT D z) (dt ν z) hKz
  rw [add_sub_cancel_left] at hA' hB'
  rw [inner_sub_left] at hB'
  have hP0 : 0 ≤ (w.1 z) * ‖dxT D z + dx ν z‖ ^ α / C₃ :=
    div_nonneg (mul_nonneg hμz' (Real.rpow_nonneg (norm_nonneg _) _)) hC₃.le
  have e : (w.1 z * ‖dxT D z + dx ν z‖ ^ α + w.1 z ^ β) / C₃ =
      w.1 z * ‖dxT D z + dx ν z‖ ^ α / C₃ + w.1 z ^ β / C₃ := by ring
  rw [e] at hA'
  have hB'' := mul_le_mul_of_nonneg_left hB' hε.le
  nlinarith [hA', hB'', hP0]

end Bound

section GraphNorm

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- On `W^{1,γ}_T` the graph norm is controlled by the energy: with the terminal Poincaré
inequality for the value coordinate (`main.tex` 1544–1545),
`‖ν‖^γ ≤ max(T^γ, 1) (∫ |ν_t|^γ + ∫ |Dν|^γ)`. -/
theorem norm_pow_le_energy (w : ↥(terminalWeakGraph d T g)) :
    ‖w‖ ^ gamma α β ≤ max (T ^ gamma α β) 1 *
      ((∫ z, |dt (toSob d T g w) z| ^ gamma α β ∂cylinderMeasure d T) +
        ∫ z, ‖dx (toSob d T g w) z‖ ^ gamma α β ∂cylinderMeasure d T) := by
  have hγ := D.gamma_gt_one
  have hγ0 : 0 < gamma α β := by linarith
  have hT := D.hT
  have hnorm : ∀ f : Lp ℝ g (cylinderMeasure d T), ‖f‖ ^ gamma α β =
      ∫ z, |f z| ^ gamma α β ∂cylinderMeasure d T := by
    intro f
    have hg := D.hg
    subst hg
    simpa only [Real.norm_eq_abs] using norm_rpow_eq_integral hγ0 f
  set μ := cylinderMeasure d T with hμ
  set ν := toSob d T g w with hν
  set It := ∫ z, |dt ν z| ^ gamma α β ∂μ with hIt
  set Ix := ∫ z, ‖dx ν z‖ ^ gamma α β ∂μ with hIx
  have hIt0 : 0 ≤ It := integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hIx0 : 0 ≤ Ix := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  set c := max (T ^ gamma α β) 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  have hcT : T ^ gamma α β ≤ c := le_max_left _ _
  have hS0 : 0 ≤ c * (It + Ix) := by positivity
  -- coordinatewise bounds
  have hcoord : ∀ j, ‖ν.1 j‖ ^ gamma α β ≤ c * (It + Ix) := by
    intro j
    rcases j with _ | _ | i
    · -- the value coordinate
      have h1 := norm_value_le_of_mem_terminalWeakGraph hT ν w.2
      have h2 : ‖ν.1 none‖ ^ gamma α β ≤ (T * ‖ν.1 (some none)‖) ^ gamma α β :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hγ0.le
      rw [Real.mul_rpow hT.le (norm_nonneg _), hnorm (ν.1 (some none))] at h2
      have h3 : ∫ z, |ν.1 (some none) z| ^ gamma α β ∂μ = It := rfl
      rw [h3] at h2
      nlinarith [mul_le_mul_of_nonneg_right hcT hIt0, mul_nonneg (zero_le_one.trans hc1) hIx0]
    · rw [hnorm]
      have h3 : ∫ z, |ν.1 (some none) z| ^ gamma α β ∂μ = It := rfl
      rw [h3]
      nlinarith [mul_nonneg (sub_nonneg.2 hc1) (add_nonneg hIt0 hIx0)]
    · rw [hnorm]
      have h4 : ∫ z, |ν.1 (some (some i)) z| ^ gamma α β ∂μ ≤ Ix := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => Real.rpow_nonneg
          (abs_nonneg _) _) (integrable_norm_dx_pow_gamma D ν) (Eventually.of_forall fun z => ?_)
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hγ0.le
        have := PiLp.norm_apply_le (dx ν z) i
        simpa [dx, Real.norm_eq_abs] using this
      nlinarith [mul_nonneg (sub_nonneg.2 hc1) (add_nonneg hIt0 hIx0)]
  have hr : ‖(w : Jet d T g)‖ ≤ (c * (It + Ix)) ^ (gamma α β)⁻¹ := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hS0 _)).2 fun j => ?_
    calc ‖(w : Jet d T g) j‖ = (‖(w : Jet d T g) j‖ ^ gamma α β) ^ (gamma α β)⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg _) hγ0.ne').symm
      _ ≤ (c * (It + Ix)) ^ (gamma α β)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hcoord j) (inv_nonneg.2 hγ0.le)
  calc ‖w‖ ^ gamma α β = ‖(w : Jet d T g)‖ ^ gamma α β := rfl
    _ ≤ ((c * (It + Ix)) ^ (gamma α β)⁻¹) ^ gamma α β :=
        Real.rpow_le_rpow (norm_nonneg _) hr hγ0.le
    _ = c * (It + Ix) := Real.rpow_inv_rpow hS0 hγ0.ne'

end GraphNorm

end

end Papers.GomesUcer2026
