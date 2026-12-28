/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicLift
import Papers.GomesUcer2026.BasicYoung

/-!
# The energy estimate: Step 1 of `prop:uinitial.and.m.bound`

Testing the transport equation `transport-strong-epsi` with `φ = u_ε - u_T` and using the
Hamilton–Jacobi equation `hjb-times-m` gives `basic-equality` (`main.tex` 1634–1654); the lower
bounds `dphdotp-minus-h.lower.bound` and `eq:assH.DpH.upper.simple` followed by Young's inequality
give `first-estimate` (lines 1655–1667). As in the paper, the integrals are split:
`basic_equality` is the identity `basic-equality` between the integrals of `lagr`, `zterm` and
`rterm`; `first_estimate_crude` is `first-estimate-crude`, an inequality between integrals, each of
which is shown to be finite; `first_estimate_young` applies Young's inequality to each integral
(lines 1661–1667) and absorbs the small terms; `energy_estimate` adds the boundary terms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGreen

namespace Papers.GomesUcer2026

noncomputable section

section Coordinates

variable {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]

theorem dt_sub (u v : SobolevGraph d T g) :
    ∀ᵐ z ∂cylinderMeasure d T, dt (u - v) z = dt u z - dt v z :=
  (Lp.coeFn_sub (u.1 (some none)) (v.1 (some none))).mono fun _ hz => hz

theorem dx_sub (u v : SobolevGraph d T g) :
    ∀ᵐ z ∂cylinderMeasure d T, dx (u - v) z = dx u z - dx v z := by
  filter_upwards [ae_all_iff.2 fun i : Fin d =>
    Lp.coeFn_sub (u.1 (some (some i))) (v.1 (some (some i)))] with z hz
  ext i
  exact hz i

end Coordinates

section Pointwise

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- Slice traces are integrable on the torus. -/
theorem integrable_sliceTrace {s : ℝ} (hs : s ∈ Icc 0 T) (u : SobolevGraph d T g) :
    Integrable (fun x => sliceTrace D.hT g hs u x) (torusMeasure d) :=
  (Lp.memLp (sliceTrace D.hT g hs u)).integrable (Fact.out : 1 ≤ g)

theorem integrable_m_ae_nonneg {m : CylinderLp d T b} (hm : 0 ≤ m) :
    Integrable (fun z => (m z) ^ β) (cylinderMeasure d T) := by
  refine (integrable_m_pow D m).congr ?_
  filter_upwards [(Lp.coeFn_nonneg m).2 hm] with z hz
  rw [Real.norm_of_nonneg hz]

theorem integrable_V_rpow :
    Integrable (fun z => D.V z ^ bp β) (cylinderMeasure d T) := by
  refine (integrable_V_pow D).congr ?_
  filter_upwards [D.potential_one] with z hz
  rw [Real.norm_of_nonneg (by linarith)]

end Pointwise

section BasicEquality

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- `m (D_pH(t,x,Du,m) · Du - H(t,x,Du,m))`, the first integrand of `basic-equality`
(`main.tex` 1636). -/
def lagr (m : CylinderLp d T b) (u : SobolevGraph d T g) (z : Q d) : ℝ :=
  m z * (inner ℝ (D.G z (dx u z) (Real.toNNReal (m z))) (dx u z) -
    D.H z (dx u z) (Real.toNNReal (m z)))

/-- `m D_pH(t,x,Du,m) · Du_T`, the second integrand of `basic-equality`. -/
def zterm (m : CylinderLp d T b) (u : SobolevGraph d T g) (z : Q d) : ℝ :=
  m z * inner ℝ (D.G z (dx u z) (Real.toNNReal (m z))) (dxT D z)

/-- `|Du|^γ - |Du|^(γ-2) Du · Du_T + |u_t|^γ`, the `ε`-integrand of `basic-equality`. -/
def rterm (u : SobolevGraph d T g) (z : Q d) : ℝ :=
  ‖dx u z‖ ^ gamma α β - inner ℝ (‖dx u z‖ ^ (gamma α β - 2) • dx u z) (dxT D z) +
    |dt u z| ^ gamma α β

include D

/-- **`basic-equality`** (`main.tex` 1634–1654): the transport equation tested with
`φ = u - u_T` (`transport-against-u`), combined with the Hamilton–Jacobi equation
(`hjb-times-m`), as an identity between the integrals of `lagr`, `zterm` and `rterm`, all of which
are integrable. -/
theorem basic_equality {ε : ℝ} {m : CylinderLp d T b} {u : SobolevGraph d T g}
    (h : Regularized D ε m u) :
    Integrable (lagr D m u) (cylinderMeasure d T) ∧
    Integrable (zterm D m u) (cylinderMeasure d T) ∧
    Integrable (rterm D u) (cylinderMeasure d T) ∧
    (∫ z, lagr D m u z ∂cylinderMeasure d T) - (∫ z, zterm D m u z ∂cylinderMeasure d T) +
      ε * (∫ z, rterm D u z ∂cylinderMeasure d T) = boundary D (u - liftT D) := by
  have hγ0 : 0 < gamma α β := by linarith [D.gamma_gt_one]
  have hφ0 := terminalTrace_sub_liftT D h.2.1
  have hS := regularized_transport D h (u - liftT D) hφ0
  have hint_u := (h.2.2.1 0 u).2.1
  have hint_l := (h.2.2.1 0 (liftT D)).2.1
  have hint_r := (h.2.2.1 0 (u - liftT D)).2.2.1
  have hjc := hj_complementarity D h
  have e_lagr : ∀ᵐ z ∂cylinderMeasure d T, transport D m u u z = lagr D m u z := by
    filter_upwards [hjc] with z hz
    have h0 : m z * (dt u z - D.H z (dx u z) (Real.toNNReal (m z))) = 0 := hz.2.1
    unfold transport lagr
    linear_combination (-1 : ℝ) * h0
  have e_zterm : ∀ᵐ z ∂cylinderMeasure d T, transport D m u (liftT D) z = zterm D m u z := by
    filter_upwards [liftT_dt_zero D, liftT_dx D] with z h1 h2
    unfold transport zterm
    rw [h1, h2]; ring
  have e_trans : ∀ᵐ z ∂cylinderMeasure d T,
      transport D m u (u - liftT D) z = lagr D m u z - zterm D m u z := by
    filter_upwards [hjc, dt_sub u (liftT D), dx_sub u (liftT D), liftT_dt_zero D, liftT_dx D]
      with z hz h1 h2 h3 h4
    have h0 : m z * (dt u z - D.H z (dx u z) (Real.toNNReal (m z))) = 0 := hz.2.1
    unfold transport lagr zterm
    rw [h1, h2, h3, h4, inner_sub_right]
    linear_combination (-1 : ℝ) * h0
  have e_reg : ∀ᵐ z ∂cylinderMeasure d T,
      regularizer (gamma α β) u (u - liftT D) z = rterm D u z := by
    filter_upwards [dt_sub u (liftT D), dx_sub u (liftT D), liftT_dt_zero D, liftT_dx D]
      with z h1 h2 h3 h4
    unfold regularizer rterm
    rw [h1, h2, h3, h4, sub_zero, inner_sub_right, inner_rpow_self _ hγ0,
      rpow_sub_two_mul_sq _ hγ0]
  have hL : Integrable (lagr D m u) (cylinderMeasure d T) := hint_u.congr e_lagr
  have hZ : Integrable (zterm D m u) (cylinderMeasure d T) := hint_l.congr e_zterm
  have hR : Integrable (rterm D u) (cylinderMeasure d T) := hint_r.congr e_reg
  refine ⟨hL, hZ, hR, ?_⟩
  rw [← hS, integral_congr_ae e_trans, integral_sub hL hZ, integral_congr_ae e_reg]

end BasicEquality

section Crude

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- The integrand `m (|Du|^(α-1) + m^((α-1)(β-1)/α) + V^((α-1)/α))` of the third line of
`first-estimate-crude`. -/
def Wterm (m : CylinderLp d T b) (u : SobolevGraph d T g) (z : Q d) : ℝ :=
  m z * (‖dx u z‖ ^ (α - 1) + (m z) ^ ((α - 1) / α * (β - 1)) + D.V z ^ ((α - 1) / α))

include D

theorem integrable_mV (m : CylinderLp d T b) :
    Integrable (fun z => m z * D.V z) (cylinderMeasure d T) := by
  have := holder_bp D.hβ
  exact (memLp_m D m).integrable_mul D.potential

theorem integrable_Wterm {m : CylinderLp d T b} (hm : 0 ≤ m) (u : SobolevGraph d T g) :
    Integrable (Wterm D m u) (cylinderMeasure d T) := by
  obtain ⟨c, hc, hY⟩ := W3_young D.hα D.hβ (θ := 1) one_pos
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := (Lp.coeFn_nonneg m).2 hm
  have hP := integrable_m_mul_norm_dx_pow D m u
  have hX := integrable_m_ae_nonneg D hm
  have hVi := integrable_V_rpow D
  have henv : Integrable (fun z => 1 * (m z * ‖dx u z‖ ^ α + (m z) ^ β) +
      c * (D.V z ^ bp β + 1)) (cylinderMeasure d T) :=
    ((hP.add hX).const_mul 1).add ((hVi.add (integrable_const 1)).const_mul c)
  have ham : AEStronglyMeasurable (fun z => ‖dx u z‖) (cylinderMeasure d T) :=
    (memLp_dx D u).aestronglyMeasurable.norm
  have hmm : AEStronglyMeasurable (fun z => m z) (cylinderMeasure d T) :=
    (Lp.aestronglyMeasurable m)
  have hWm : AEStronglyMeasurable (Wterm D m u) (cylinderMeasure d T) := by
    unfold Wterm
    exact hmm.mul (((ham.aemeasurable.pow_const _).aestronglyMeasurable.add
      (hmm.aemeasurable.pow_const _).aestronglyMeasurable).add
      (D.potential.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
  refine henv.mono' hWm ?_
  filter_upwards [hm0, D.potential_one] with z hz hV1
  have h0 : 0 ≤ Wterm D m u z := by
    unfold Wterm
    have := Real.rpow_nonneg (norm_nonneg (dx u z)) (α - 1)
    have := Real.rpow_nonneg hz ((α - 1) / α * (β - 1))
    have := Real.rpow_nonneg (by linarith : 0 ≤ D.V z) ((α - 1) / α)
    positivity
  rw [Real.norm_of_nonneg h0]
  exact hY (m z) ‖dx u z‖ (D.V z) hz (norm_nonneg _) hV1

theorem integrable_norm_dx_pow_gamma_sub_one (u : SobolevGraph d T g) :
    Integrable (fun z => ‖dx u z‖ ^ (gamma α β - 1)) (cylinderMeasure d T) := by
  have hγ := D.gamma_gt_one
  obtain ⟨c, hc, hY⟩ := rpow_le_eps (e := gamma α β - 1) (r := gamma α β) (by linarith)
    (by linarith) (θ := 1) one_pos
  have henv : Integrable (fun z => 1 * ‖dx u z‖ ^ gamma α β + c) (cylinderMeasure d T) :=
    ((integrable_norm_dx_pow_gamma D u).const_mul 1).add (integrable_const c)
  refine henv.mono' ((memLp_dx D u).aestronglyMeasurable.norm.aemeasurable.pow_const _
    |>.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hY _ (norm_nonneg _)

/-- **`first-estimate-crude`** (`main.tex` 1655–1660): the integrals of `basic-equality` are
bounded below with `dphdotp-minus-h.lower.bound` (the `m (D_pH · Du - H)` term), above with
`eq:assH.DpH.upper.simple` (the `m D_pH · Du_T` term, with `‖Du_T‖ ≤ K`), and the `ε`-term with
Hölder. Every integral occurring is a genuine, finite integral. -/
theorem first_estimate_crude {C₂ K : ℝ} (hC₂ : 0 < C₂) (hK0 : 0 ≤ K)
    (hlag : ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (m : ℝ≥0), 0 < m →
      ‖p‖ ^ α / C₂ + (m : ℝ) ^ (β - 1) / C₂ - C₂ * D.V z ≤
        inner ℝ (D.G z p m) p - D.H z p m)
    (hKb : ∀ᵐ z ∂cylinderMeasure d T, ‖dxT D z‖ ≤ K)
    {ε : ℝ} (hε : 0 < ε) {m : CylinderLp d T b} {u : SobolevGraph d T g}
    (h : Regularized D ε m u) :
    ((∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T) +
        ∫ z, (m z) ^ β ∂cylinderMeasure d T) / C₂ -
      C₂ * (∫ z, m z * D.V z ∂cylinderMeasure d T) -
      K * D.C * (∫ z, Wterm D m u z ∂cylinderMeasure d T) +
      ε * ((∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T) -
        K * (∫ z, ‖dx u z‖ ^ (gamma α β - 1) ∂cylinderMeasure d T) +
        ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T) ≤ boundary D (u - liftT D) := by
  obtain ⟨hL, hZ, hR, hbe⟩ := basic_equality D h
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := (Lp.coeFn_nonneg m).2 h.1
  have hP := integrable_m_mul_norm_dx_pow D m u
  have hX := integrable_m_ae_nonneg D h.1
  have hV := integrable_mV D m
  have hG := integrable_norm_dx_pow_gamma D u
  have hT := integrable_abs_dt_pow_gamma D u
  have hW := integrable_Wterm D h.1 u
  have hG1 := integrable_norm_dx_pow_gamma_sub_one D u
  -- the pointwise bounds
  have pL : ∀ᵐ z ∂cylinderMeasure d T, m z * ‖dx u z‖ ^ α / C₂ + (m z) ^ β / C₂ -
      C₂ * (m z * D.V z) ≤ lagr D m u z := by
    filter_upwards [hlag, hm0] with z hlagz hmz
    have hMnn : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) = m z := Real.coe_toNNReal _ hmz
    rcases hmz.eq_or_lt with h0 | hpos
    · have h0' : m z = 0 := h0.symm
      simp [lagr, h0', Real.zero_rpow (by linarith [D.hβ] : β ≠ 0)]
    · have hpos' : 0 < Real.toNNReal (m z) := Real.toNNReal_pos.2 hpos
      have h1 := hlagz (dx u z) (Real.toNNReal (m z)) hpos'
      rw [hMnn] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hmz
      have e : m z * (m z) ^ (β - 1) = (m z) ^ β := by
        rw [mul_rpow_self hmz (by linarith [D.hβ])]
        congr 1; ring
      have e2 : m z * (‖dx u z‖ ^ α / C₂ + (m z) ^ (β - 1) / C₂ - C₂ * D.V z) =
          m z * ‖dx u z‖ ^ α / C₂ + (m z) ^ β / C₂ - C₂ * (m z * D.V z) := by
        rw [← e]; ring
      rw [← e2]
      exact h2
  have pZ : ∀ᵐ z ∂cylinderMeasure d T, zterm D m u z ≤ K * D.C * Wterm D m u z := by
    filter_upwards [hm0, hKb, D.growth, D.potential_one] with z hmz hKz hgrowth hV1
    have hMnn : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) = m z := Real.coe_toNNReal _ hmz
    have hG := (hgrowth (dx u z) (Real.toNNReal (m z))).2.1
    rw [hMnn] at hG
    have h1 : inner ℝ (D.G z (dx u z) (Real.toNNReal (m z))) (dxT D z) ≤
        ‖D.G z (dx u z) (Real.toNNReal (m z))‖ * ‖dxT D z‖ := real_inner_le_norm _ _
    have hsum : 0 ≤ ‖dx u z‖ ^ (α - 1) + (m z) ^ ((α - 1) / α * (β - 1)) +
        D.V z ^ ((α - 1) / α) := by
      have := Real.rpow_nonneg (norm_nonneg (dx u z)) (α - 1)
      have := Real.rpow_nonneg hmz ((α - 1) / α * (β - 1))
      have := Real.rpow_nonneg (by linarith : 0 ≤ D.V z) ((α - 1) / α)
      positivity
    have h2 : ‖D.G z (dx u z) (Real.toNNReal (m z))‖ * ‖dxT D z‖ ≤
        D.C * (‖dx u z‖ ^ (α - 1) + (m z) ^ ((α - 1) / α * (β - 1)) +
          D.V z ^ ((α - 1) / α)) * K :=
      mul_le_mul hG hKz (norm_nonneg _) (mul_nonneg D.hC.le hsum)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hmz
    unfold zterm Wterm
    nlinarith [h3]
  have pR : ∀ᵐ z ∂cylinderMeasure d T, ‖dx u z‖ ^ gamma α β -
      ‖dx u z‖ ^ (gamma α β - 1) * K + |dt u z| ^ gamma α β ≤ rterm D u z := by
    filter_upwards [hKb] with z hKz
    have h2 := abs_inner_rpow_le D.gamma_gt_one (dx u z) (dxT D z)
    have h3 : |inner ℝ (‖dx u z‖ ^ (gamma α β - 2) • dx u z) (dxT D z)| ≤
        ‖dx u z‖ ^ (gamma α β - 1) * K :=
      h2.trans (mul_le_mul_of_nonneg_left hKz (Real.rpow_nonneg (norm_nonneg _) _))
    unfold rterm
    linarith [le_abs_self (inner ℝ (‖dx u z‖ ^ (gamma α β - 2) • dx u z) (dxT D z))]
  -- integrate
  have iL : Integrable (fun z => m z * ‖dx u z‖ ^ α / C₂ + (m z) ^ β / C₂ -
      C₂ * (m z * D.V z)) (cylinderMeasure d T) :=
    ((hP.div_const C₂).add (hX.div_const C₂)).sub (hV.const_mul C₂)
  have hI1 := integral_mono_ae iL hL pL
  have eI1 : (∫ z, (m z * ‖dx u z‖ ^ α / C₂ + (m z) ^ β / C₂ - C₂ * (m z * D.V z))
      ∂cylinderMeasure d T) = ((∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T) +
        ∫ z, (m z) ^ β ∂cylinderMeasure d T) / C₂ -
      C₂ * (∫ z, m z * D.V z ∂cylinderMeasure d T) := by
    have j1 : Integrable (fun z => m z * ‖dx u z‖ ^ α / C₂) (cylinderMeasure d T) :=
      hP.div_const C₂
    have j2 : Integrable (fun z => (m z) ^ β / C₂) (cylinderMeasure d T) := hX.div_const C₂
    have j3 : Integrable (fun z => m z * ‖dx u z‖ ^ α / C₂ + (m z) ^ β / C₂)
        (cylinderMeasure d T) := j1.add j2
    have j4 : Integrable (fun z => C₂ * (m z * D.V z)) (cylinderMeasure d T) :=
      hV.const_mul C₂
    rw [integral_sub j3 j4, integral_add j1 j2, integral_div, integral_div, integral_const_mul]
    ring
  have hI2 := integral_mono_ae hZ (hW.const_mul (K * D.C)) pZ
  rw [integral_const_mul] at hI2
  have iR : Integrable (fun z => ‖dx u z‖ ^ gamma α β - ‖dx u z‖ ^ (gamma α β - 1) * K +
      |dt u z| ^ gamma α β) (cylinderMeasure d T) :=
    (hG.sub (hG1.mul_const K)).add hT
  have hI3 := integral_mono_ae iR hR pR
  have eI3 : (∫ z, (‖dx u z‖ ^ gamma α β - ‖dx u z‖ ^ (gamma α β - 1) * K +
      |dt u z| ^ gamma α β) ∂cylinderMeasure d T) =
      (∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T) -
        K * (∫ z, ‖dx u z‖ ^ (gamma α β - 1) ∂cylinderMeasure d T) +
        ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T := by
    have k2 : Integrable (fun z => ‖dx u z‖ ^ (gamma α β - 1) * K) (cylinderMeasure d T) :=
      hG1.mul_const K
    have k3 : Integrable (fun z => ‖dx u z‖ ^ gamma α β - ‖dx u z‖ ^ (gamma α β - 1) * K)
        (cylinderMeasure d T) := hG.sub k2
    rw [integral_add k3 hT, integral_sub hG k2, integral_mul_const]
    ring
  rw [eI1] at hI1
  rw [eI3] at hI3
  have hI3' := mul_le_mul_of_nonneg_left hI3 hε.le
  linarith [hbe, hI1, hI2, hI3']

end Crude


section YoungStep

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- **`first-estimate`, before the boundary terms** (`main.tex` 1661–1667): Young's inequality
applied, term by term, to the integrals of `first-estimate-crude`, with small weights chosen so
that the terms `m^β`, `m |Du|^α` and `|Du|^γ` are absorbed by the positive terms of the first and
fourth lines. The constant `R₀` depends on the data only. -/
theorem first_estimate_young {C₂ K : ℝ} (hC₂ : 0 < C₂) (hK0 : 0 ≤ K)
    (hlag : ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (m : ℝ≥0), 0 < m →
      ‖p‖ ^ α / C₂ + (m : ℝ) ^ (β - 1) / C₂ - C₂ * D.V z ≤
        inner ℝ (D.G z p m) p - D.H z p m)
    (hKb : ∀ᵐ z ∂cylinderMeasure d T, ‖dxT D z‖ ≤ K) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        ((∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T) +
            ∫ z, (m z) ^ β ∂cylinderMeasure d T) / (2 * C₂) +
          ε * ((∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T) / 2 +
            ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T) - R₀ ≤ boundary D (u - liftT D) := by
  have hγ := D.gamma_gt_one
  have hDC := D.hC
  set κ : ℝ := (cylinderMeasure d T).real univ with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  have hθ1 : 0 < 1 / (4 * C₂ ^ 2) := by positivity
  have hθ2 : 0 < 1 / (4 * C₂ * (K * D.C + 1)) := by positivity
  have hθ3 : 0 < 1 / (2 * (K + 1)) := by positivity
  obtain ⟨c1, hc1, hY1⟩ := mul_le_eps_bp D.hβ hθ1
  obtain ⟨c2, hc2, hY2⟩ := W3_young D.hα D.hβ hθ2
  obtain ⟨c3, hc3, hY3⟩ := rpow_le_eps (e := gamma α β - 1) (r := gamma α β) (by linarith)
    (by linarith) hθ3
  have k1 : C₂ ^ 2 * (1 / (4 * C₂ ^ 2)) = 1 / 4 := by field_simp
  have k2 : C₂ * K * D.C * (1 / (4 * C₂ * (K * D.C + 1))) ≤ 1 / 4 := by
    have h0 : 0 ≤ K * D.C := mul_nonneg hK0 hDC.le
    rw [show C₂ * K * D.C * (1 / (4 * C₂ * (K * D.C + 1))) =
        (K * D.C) / (4 * (K * D.C + 1)) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have k3 : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨C₂ * c1 * D.C + K * D.C * c2 * (D.C + κ) + K * c3 * κ, by positivity,
    fun ε hε hε1 m u h => ?_⟩
  have hcrude := first_estimate_crude D hC₂ hK0 hlag hKb hε h
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := (Lp.coeFn_nonneg m).2 h.1
  have hP := integrable_m_mul_norm_dx_pow D m u
  have hX := integrable_m_ae_nonneg D h.1
  have hV := integrable_mV D m
  have hG1 := integrable_norm_dx_pow_gamma_sub_one D u
  have hG := integrable_norm_dx_pow_gamma D u
  have hW := integrable_Wterm D h.1 u
  have hVi := integrable_V_rpow D
  -- Young for each integral
  have iV : (∫ z, m z * D.V z ∂cylinderMeasure d T) ≤
      1 / (4 * C₂ ^ 2) * (∫ z, (m z) ^ β ∂cylinderMeasure d T) +
        c1 * ∫ z, D.V z ^ bp β ∂cylinderMeasure d T := by
    have henv : Integrable (fun z => 1 / (4 * C₂ ^ 2) * (m z) ^ β + c1 * D.V z ^ bp β)
        (cylinderMeasure d T) := (hX.const_mul _).add (hVi.const_mul c1)
    have h1 := integral_mono_ae hV henv (by
      filter_upwards [hm0, D.potential_one] with z hz hV1
      exact hY1 (m z) (D.V z) hz (by linarith))
    rwa [integral_add (hX.const_mul _) (hVi.const_mul c1), integral_const_mul,
      integral_const_mul] at h1
  have iW : (∫ z, Wterm D m u z ∂cylinderMeasure d T) ≤
      1 / (4 * C₂ * (K * D.C + 1)) * ((∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T) +
        ∫ z, (m z) ^ β ∂cylinderMeasure d T) +
        c2 * ((∫ z, D.V z ^ bp β ∂cylinderMeasure d T) + κ) := by
    have henv : Integrable (fun z => 1 / (4 * C₂ * (K * D.C + 1)) *
        (m z * ‖dx u z‖ ^ α + (m z) ^ β) + c2 * (D.V z ^ bp β + 1)) (cylinderMeasure d T) :=
      ((hP.add hX).const_mul _).add ((hVi.add (integrable_const 1)).const_mul c2)
    have h1 := integral_mono_ae hW henv (by
      filter_upwards [hm0, D.potential_one] with z hz hV1
      exact hY2 (m z) ‖dx u z‖ (D.V z) hz (norm_nonneg _) hV1)
    have l1 : Integrable (fun z => m z * ‖dx u z‖ ^ α + (m z) ^ β) (cylinderMeasure d T) :=
      hP.add hX
    have l2 : Integrable (fun z => 1 / (4 * C₂ * (K * D.C + 1)) *
        (m z * ‖dx u z‖ ^ α + (m z) ^ β)) (cylinderMeasure d T) := l1.const_mul _
    have l3 : Integrable (fun z => D.V z ^ bp β + 1) (cylinderMeasure d T) :=
      hVi.add (integrable_const 1)
    have l4 : Integrable (fun z => c2 * (D.V z ^ bp β + 1)) (cylinderMeasure d T) :=
      l3.const_mul c2
    rw [integral_add l2 l4, integral_const_mul, integral_const_mul, integral_add hP hX,
      integral_add hVi (integrable_const 1)] at h1
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    simpa [hκ] using h1
  have iG : (∫ z, ‖dx u z‖ ^ (gamma α β - 1) ∂cylinderMeasure d T) ≤
      1 / (2 * (K + 1)) * (∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T) + c3 * κ := by
    have henv : Integrable (fun z => 1 / (2 * (K + 1)) * ‖dx u z‖ ^ gamma α β + c3)
        (cylinderMeasure d T) := (hG.const_mul _).add (integrable_const c3)
    have h1 := integral_mono_ae hG1 henv (Eventually.of_forall fun z => hY3 _ (norm_nonneg _))
    rw [integral_add (hG.const_mul _) (integrable_const c3), integral_const_mul] at h1
    simp only [integral_const, smul_eq_mul] at h1
    simpa [hκ, mul_comm] using h1
  have hVb : (∫ z, D.V z ^ bp β ∂cylinderMeasure d T) ≤ D.C := D.potential_bound
  -- nonnegativity
  have hIa : 0 ≤ ∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T :=
    integral_nonneg_of_ae (by
      filter_upwards [hm0] with z hz
      exact mul_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _))
  have hIb : 0 ≤ ∫ z, (m z) ^ β ∂cylinderMeasure d T :=
    integral_nonneg_of_ae (by
      filter_upwards [hm0] with z hz
      exact Real.rpow_nonneg hz _)
  have hIg : 0 ≤ ∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hIVb : 0 ≤ ∫ z, D.V z ^ bp β ∂cylinderMeasure d T :=
    integral_nonneg_of_ae (by
      filter_upwards [D.potential_one] with z hz
      exact Real.rpow_nonneg (by linarith) _)
  have hIt : 0 ≤ ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T :=
    integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  set Ia := ∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T with hIa'
  set Ib := ∫ z, (m z) ^ β ∂cylinderMeasure d T with hIb'
  set IV := ∫ z, m z * D.V z ∂cylinderMeasure d T with hIV'
  set IW := ∫ z, Wterm D m u z ∂cylinderMeasure d T with hIW'
  set Ig := ∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T with hIg'
  set Ig1 := ∫ z, ‖dx u z‖ ^ (gamma α β - 1) ∂cylinderMeasure d T with hIg1'
  set It := ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T with hIt'
  set IVb := ∫ z, D.V z ^ bp β ∂cylinderMeasure d T with hIVb'
  set B := boundary D (u - liftT D) with hB
  -- multiply by `C₂`
  have m0 : C₂ * ((Ia + Ib) / C₂ - C₂ * IV - K * D.C * IW + ε * (Ig - K * Ig1 + It)) ≤ C₂ * B :=
    mul_le_mul_of_nonneg_left hcrude hC₂.le
  have e0 : C₂ * ((Ia + Ib) / C₂) = Ia + Ib := mul_div_cancel₀ _ hC₂.ne'
  have m1 : C₂ ^ 2 * IV ≤ 1 / 4 * Ib + C₂ ^ 2 * c1 * IVb := by
    have := mul_le_mul_of_nonneg_left iV (sq_nonneg C₂)
    have e : C₂ ^ 2 * (1 / (4 * C₂ ^ 2) * Ib + c1 * IVb) =
        (C₂ ^ 2 * (1 / (4 * C₂ ^ 2))) * Ib + C₂ ^ 2 * c1 * IVb := by ring
    rw [e, k1] at this
    exact this
  have m2 : C₂ * K * D.C * IW ≤ 1 / 4 * (Ia + Ib) + C₂ * K * D.C * c2 * (IVb + κ) := by
    have h0 : 0 ≤ C₂ * K * D.C := by positivity
    have := mul_le_mul_of_nonneg_left iW h0
    have e : C₂ * K * D.C * (1 / (4 * C₂ * (K * D.C + 1)) * (Ia + Ib) + c2 * (IVb + κ)) =
        (C₂ * K * D.C * (1 / (4 * C₂ * (K * D.C + 1)))) * (Ia + Ib) +
          C₂ * K * D.C * c2 * (IVb + κ) := by ring
    rw [e] at this
    have h1 := mul_le_mul_of_nonneg_right k2 (add_nonneg hIa hIb)
    linarith
  have m3 : C₂ * ε * (K * Ig1) ≤ C₂ * ε * (1 / 2 * Ig) + C₂ * K * c3 * κ := by
    have h0 : 0 ≤ C₂ * ε * K := by positivity
    have := mul_le_mul_of_nonneg_left iG h0
    have e : C₂ * ε * K * (1 / (2 * (K + 1)) * Ig + c3 * κ) =
        C₂ * ε * (K * (1 / (2 * (K + 1)))) * Ig + C₂ * ε * K * c3 * κ := by ring
    rw [e] at this
    have h1 : C₂ * ε * (K * (1 / (2 * (K + 1)))) * Ig ≤ C₂ * ε * (1 / 2) * Ig :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k3 (by positivity)) hIg
    have h2 : C₂ * ε * K * c3 * κ ≤ C₂ * K * c3 * κ := by
      have h0 : 0 ≤ C₂ * K * c3 * κ := by positivity
      have := mul_le_mul_of_nonneg_left hε1 h0
      linarith
    linarith
  have hfin : (Ia + Ib) / 2 + C₂ * ε * (Ig / 2 + It) -
      C₂ * (C₂ * c1 * D.C + K * D.C * c2 * (D.C + κ) + K * c3 * κ) ≤ C₂ * B := by
    have a1 : C₂ ^ 2 * c1 * IVb ≤ C₂ ^ 2 * c1 * D.C :=
      mul_le_mul_of_nonneg_left hVb (by positivity)
    have a2 : C₂ * K * D.C * c2 * (IVb + κ) ≤ C₂ * K * D.C * c2 * (D.C + κ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [m0, e0, m1, m2, m3, a1, a2, hIa, hIb]
  have hC2' : C₂ ≠ 0 := hC₂.ne'
  have e1 : (Ia + Ib) / (2 * C₂) + ε * (Ig / 2 + It) -
      (C₂ * c1 * D.C + K * D.C * c2 * (D.C + κ) + K * c3 * κ) =
      ((Ia + Ib) / 2 + C₂ * ε * (Ig / 2 + It) -
        C₂ * (C₂ * c1 * D.C + K * D.C * c2 * (D.C + κ) + K * c3 * κ)) / C₂ := by
    field_simp
  rw [e1, div_le_iff₀ hC₂]
  linarith

end YoungStep

section Energy

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)
/-- The boundary term is controlled by the positive part of the initial trace. -/
theorem boundary_le {M₀ K₀ : ℝ} (hM₀ : ∀ x, |D.m₀ x| ≤ M₀)
    (hK₀ : ∀ x : UnitAddTorus (Fin d), |D.uT.toCylinder (0, x)| ≤ K₀) (u : SobolevGraph d T g) :
    boundary D (u - liftT D) + (∫ x, D.m₀ x * max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d)
      ≤ M₀ * ∫ x, max (initialTrace D.hT g u x) 0 ∂torusMeasure d + M₀ * K₀ := by
  set a : UnitAddTorus (Fin d) → ℝ := fun x => initialTrace D.hT g u x with ha
  have hai : Integrable a (torusMeasure d) := integrable_sliceTrace D (left_mem_Icc.2 D.hT.le) u
  have hm₀m : AEStronglyMeasurable D.m₀ (torusMeasure d) := D.m₀_continuous.aestronglyMeasurable
  have hm₀b : ∀ᵐ x ∂torusMeasure d, ‖D.m₀ x‖ ≤ M₀ :=
    Eventually.of_forall fun x => by simpa using hM₀ x
  have hpos : Integrable (fun x => max (a x) 0) (torusMeasure d) := hai.pos_part
  have hneg : Integrable (fun x => max (-(a x)) 0) (torusMeasure d) := hai.neg_part
  have hI1 : Integrable (fun x => D.m₀ x * max (a x) 0) (torusMeasure d) :=
    hpos.bdd_mul hm₀m hm₀b
  have hI2 : Integrable (fun x => D.m₀ x * max (-(a x)) 0) (torusMeasure d) :=
    hneg.bdd_mul hm₀m hm₀b
  have hu0m : Measurable (fun x : UnitAddTorus (Fin d) => D.uT.toCylinder (0, x)) :=
    D.uT.contDiff.continuous.measurable.comp (measurable_const.prodMk (torusSection_measurable d))
  have hI3 : Integrable (fun x => D.m₀ x * D.uT.toCylinder (0, x)) (torusMeasure d) := by
    refine (integrable_const (M₀ * K₀)).mono' (hm₀m.mul hu0m.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM₀ x) (hK₀ x) (abs_nonneg _) ((abs_nonneg _).trans (hM₀ x))
  -- the initial trace of `u - u_T`
  have hinit : ∀ᵐ x ∂torusMeasure d, initialTrace D.hT g (u - liftT D) x =
      a x - D.uT.toCylinder (0, x) := by
    filter_upwards [Lp.coeFn_sub (initialTrace D.hT g u) (initialTrace D.hT g (liftT D)),
      initialTrace_liftT D] with x h1 h2
    rw [map_sub, h1, Pi.sub_apply, h2]
  have hbd : boundary D (u - liftT D) =
      (∫ x, D.m₀ x * max (a x) 0 ∂torusMeasure d) -
        (∫ x, D.m₀ x * max (-(a x)) 0 ∂torusMeasure d) -
        ∫ x, D.m₀ x * D.uT.toCylinder (0, x) ∂torusMeasure d := by
    unfold boundary
    have e1 : ∫ x, (D.m₀ x * max (a x) 0 - D.m₀ x * max (-(a x)) 0) ∂torusMeasure d =
        (∫ x, D.m₀ x * max (a x) 0 ∂torusMeasure d) -
          ∫ x, D.m₀ x * max (-(a x)) 0 ∂torusMeasure d := integral_sub hI1 hI2
    have e2 : ∫ x, ((D.m₀ x * max (a x) 0 - D.m₀ x * max (-(a x)) 0) -
        D.m₀ x * D.uT.toCylinder (0, x)) ∂torusMeasure d =
        (∫ x, (D.m₀ x * max (a x) 0 - D.m₀ x * max (-(a x)) 0) ∂torusMeasure d) -
          ∫ x, D.m₀ x * D.uT.toCylinder (0, x) ∂torusMeasure d :=
      integral_sub (hI1.sub hI2) hI3
    rw [← e1, ← e2]
    refine integral_congr_ae ?_
    filter_upwards [hinit] with x hx
    rw [hx]
    have h3 := max_zero_sub_max_neg_zero_eq_self (a x)
    have h4 : D.m₀ x * a x = D.m₀ x * max (a x) 0 - D.m₀ x * max (-(a x)) 0 := by
      rw [← mul_sub, h3]
    rw [mul_sub, h4]
  have h1 : (∫ x, D.m₀ x * max (a x) 0 ∂torusMeasure d) ≤
      M₀ * ∫ x, max (a x) 0 ∂torusMeasure d := by
    rw [← integral_const_mul]
    refine integral_mono_ae hI1 (hpos.const_mul M₀) (Eventually.of_forall fun x => ?_)
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM₀ x)) (le_max_right _ _)
  have h2 : -(M₀ * K₀) ≤ ∫ x, D.m₀ x * D.uT.toCylinder (0, x) ∂torusMeasure d := by
    have := integral_mono_ae (integrable_const (-(M₀ * K₀))) hI3 (Eventually.of_forall fun x => by
      have := abs_le.1 (show |D.m₀ x * D.uT.toCylinder (0, x)| ≤ M₀ * K₀ by
        rw [abs_mul]; exact mul_le_mul (hM₀ x) (hK₀ x) (abs_nonneg _)
          ((abs_nonneg _).trans (hM₀ x)))
      exact this.1)
    simpa using this
  rw [hbd]
  linarith
/-- The first estimate of `prop:uinitial.and.m.bound` (`first-estimate`, `main.tex` 1663–1667):
the constant is independent of `ε ∈ (0,1]` and of the solution. It is the combination of
`first_estimate_young` (the integral estimate of Step 1) with the bound `boundary_le` of the
boundary terms. -/
theorem energy_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        ((∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T) + (∫ z, (m z) ^ β ∂cylinderMeasure d T) +
          ε * ((∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T) +
            ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T)) / C +
          (∫ x, D.m₀ x * max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d) ≤
        C * (∫ x, max (initialTrace D.hT g u x) 0 ∂torusMeasure d) + C := by
  obtain ⟨K, hK0, hKb⟩ := exists_bound_dxT D
  obtain ⟨C₂, hC₂, hlag⟩ := lagrangian_pointwise D
  obtain ⟨R₀, hR₀, hY⟩ := first_estimate_young D hC₂ hK0 hlag hKb
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  obtain ⟨K₀, hK₀⟩ := exists_bound_comp_cylinderSection (T := T) D.uT.contDiff.continuous
  have hK₀' : ∀ x : UnitAddTorus (Fin d), |D.uT.toCylinder (0, x)| ≤ max K₀ 0 := fun x =>
    (hK₀ 0 ⟨le_rfl, D.hT.le⟩ x).trans (le_max_left _ _)
  have hDC := D.hC
  have hmaxK : 0 ≤ max K₀ 0 := le_max_right _ _
  set C₃ : ℝ := 2 * C₂ with hC₃def
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨max C₃ 2 + M₀ + R₀ + M₀ * max K₀ 0 + 1, by positivity,
    fun ε hε hε1 m u h => ?_⟩
  set C := max C₃ 2 + M₀ + R₀ + M₀ * max K₀ 0 + 1 with hC
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := (Lp.coeFn_nonneg m).2 h.1
  have hmono := hY ε hε hε1 m u h
  have hbl := boundary_le D hM₀ hK₀' u
  -- nonnegativity of the integrals
  have hPq : 0 ≤ ∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T :=
    integral_nonneg_of_ae (by
      filter_upwards [hm0] with z hz
      exact mul_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _))
  have hXq : 0 ≤ ∫ z, (m z) ^ β ∂cylinderMeasure d T :=
    integral_nonneg_of_ae (by
      filter_upwards [hm0] with z hz
      exact Real.rpow_nonneg hz _)
  have hGq : 0 ≤ ∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hTq : 0 ≤ ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T :=
    integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hUq : 0 ≤ ∫ x, max (initialTrace D.hT g u x) 0 ∂torusMeasure d :=
    integral_nonneg fun x => le_max_right _ _
  set Pq := ∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T
  set Xq := ∫ z, (m z) ^ β ∂cylinderMeasure d T
  set Gq := ∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T
  set Tq := ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T
  set Uq := ∫ x, max (initialTrace D.hT g u x) 0 ∂torusMeasure d
  set Nq := ∫ x, D.m₀ x * max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d
  have hmaxC : max C₃ 2 ≤ C := by
    have : 0 ≤ M₀ + R₀ + M₀ * max K₀ 0 + 1 := by positivity
    rw [hC]; linarith
  have hC0 : 0 < C := lt_of_lt_of_le (lt_max_of_lt_right (by norm_num)) hmaxC
  -- lower bound of the left-hand side
  have hdiv1 : (Pq + Xq) / C₃ ≥ (Pq + Xq) / max C₃ 2 :=
    div_le_div_of_nonneg_left (add_nonneg hPq hXq) hC₃ (le_max_left _ _)
  have hdiv2 : ε * (Gq / 2 + Tq) ≥ ε * (Gq + Tq) / max C₃ 2 := by
    have : (Gq + Tq) / max C₃ 2 ≤ Gq / 2 + Tq := by
      have h2 : (Gq + Tq) / max C₃ 2 ≤ (Gq + Tq) / 2 :=
        div_le_div_of_nonneg_left (add_nonneg hGq hTq) (by norm_num) (le_max_right _ _)
      have h3 : (Gq + Tq) / 2 ≤ Gq / 2 + Tq := by linarith
      exact h2.trans h3
    calc ε * (Gq + Tq) / max C₃ 2 = ε * ((Gq + Tq) / max C₃ 2) := by ring
      _ ≤ ε * (Gq / 2 + Tq) := mul_le_mul_of_nonneg_left this hε.le
  have hdiv3 : (Pq + Xq + ε * (Gq + Tq)) / C ≤ (Pq + Xq + ε * (Gq + Tq)) / max C₃ 2 :=
    div_le_div_of_nonneg_left (by positivity) (lt_max_of_lt_right (by norm_num)) hmaxC
  have hsplit : (Pq + Xq + ε * (Gq + Tq)) / max C₃ 2 =
      (Pq + Xq) / max C₃ 2 + ε * (Gq + Tq) / max C₃ 2 := by ring
  have hM₀C : M₀ ≤ C := by
    rw [hC]; linarith [mul_nonneg hM₀0 hmaxK, hR₀, le_max_right C₃ 2]
  have hrest : R₀ + M₀ * max K₀ 0 ≤ C := by
    rw [hC]; linarith [le_max_right C₃ 2, hM₀0]
  have hMU : M₀ * Uq ≤ C * Uq := mul_le_mul_of_nonneg_right hM₀C hUq
  linarith [hmono, hbl, hdiv1, hdiv2, hdiv3, hsplit, hMU, hrest]

end Energy



end

end Papers.GomesUcer2026
