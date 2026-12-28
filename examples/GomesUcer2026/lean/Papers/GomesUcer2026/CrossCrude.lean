/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.CrossEquality

/-!
# The crude estimate of `cross-estimate`

`crude-estimate.epsi-delta-shifted` (`main.tex` 1939–1941): the left-hand side of
`basic-equality.epsi-delta-shifted` is bounded below with `eq:assH.lower.simple`, the `G`-term
with `eq:assH.DpH.upper.simple` (the growth bounds of `Data`), and the `ε′`-term with Hölder's
inequality. The integrands of the two terms of the right-hand side that are not controlled by the
data are named `crossE3` (the `m_δ`-weighted `G`-term) and `crossE4` (the `ε′`-term), with the
bound `‖Du_T‖ ≤ K` of the terminal datum in place of `|Du_T^{[y]}|`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.Sobolev.CylinderGluing

namespace Papers.GomesUcer2026

noncomputable section

theorem aesm_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (r : ℝ) : AEStronglyMeasurable (fun z => f z ^ r) μ :=
  (hf.aemeasurable.pow_const r).aestronglyMeasurable

theorem rpow_mul_le_abs {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) :
    |x| ^ (γ - 2) * x * y ≤ |x| ^ (γ - 1) * |y| := by
  rcases eq_or_ne x 0 with h | h
  · simp [h, Real.zero_rpow (by linarith : γ - 1 ≠ 0)]
  · have hx : 0 < |x| := abs_pos.2 h
    have e : |x| ^ (γ - 2) * |x| = |x| ^ (γ - 1) := by
      rw [← Real.rpow_add_one hx.ne']; congr 1; ring
    calc |x| ^ (γ - 2) * x * y ≤ |(|x| ^ (γ - 2) * x * y)| := le_abs_self _
      _ = |x| ^ (γ - 2) * |x| * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
      _ = |x| ^ (γ - 1) * |y| := by rw [e]

section Cross

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- The `m_δ`-weighted growth integrand of `crude-estimate.epsi-delta-shifted` (third line),
`C m_δ (|Du_δ|^{α-1} + m_δ^{(α-1)(β-1)/α} + V^{(α-1)/α}) (|Du_ε^{[s,y]}| + K)`. -/
def crossE3 (mδ : CylinderLp d T b) (uδ uε : SobolevGraph d T g) (s : ℝ)
    (y : UnitAddTorus (Fin d)) (K : ℝ) (z : Q d) : ℝ :=
  D.C * (mδ z * (‖dx uδ z‖ ^ (α - 1) + (mδ z) ^ ((α - 1) / α * (β - 1)) +
    D.V z ^ ((α - 1) / α)) * (‖dx uε (z.1 + s, z.2 + y)‖ + K))

/-- The `ε′`-integrand of `crude-estimate.epsi-delta-shifted` (fourth line). -/
def crossE4 (D : Data d T α β b g) (uδ uε : SobolevGraph d T g) (s : ℝ)
    (y : UnitAddTorus (Fin d)) (K : ℝ)
    (z : Q d) : ℝ :=
  ‖dx uδ z‖ ^ (gamma α β - 1) * (‖dx uε (z.1 + s, z.2 + y)‖ + K) +
    |dt uδ z| ^ (gamma α β - 1) * |dt uε (z.1 + s, z.2 + y)|

/-- Young's inequality for `crossE3` (`main.tex` 1942–1943). -/
theorem crossE3_le {K : ℝ} (hK0 : 0 ≤ K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (mδ : CylinderLp d T b), 0 ≤ mδ → ∀ (uδ uε : SobolevGraph d T g)
      (s : ℝ) (y : UnitAddTorus (Fin d)),
      ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ mδ z → crossE3 D mδ uδ uε s y K z ≤
        θ * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α) +
          c * (mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β + 1) := by
  obtain ⟨c0, hc0, hY⟩ := cross_young D.hα D.hβ hK0 (div_pos hθ D.hC)
  refine ⟨D.C * c0, mul_pos D.hC hc0, fun mδ _ uδ uε s y => ?_⟩
  filter_upwards [D.potential_one] with z hV hM
  have h := hY (mδ z) ‖dx uδ z‖ ‖dx uε (z.1 + s, z.2 + y)‖ (D.V z) K hM (norm_nonneg _)
    (norm_nonneg _) hV hK0 le_rfl
  unfold crossE3
  have h2 := mul_le_mul_of_nonneg_left h D.hC.le
  have e : D.C * (θ / D.C * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α) +
      c0 * (mδ z * ‖dx uδ z‖ ^ α + mδ z ^ β + D.V z ^ (β / (β - 1)) + 1)) =
      θ * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α) +
        D.C * c0 * (mδ z * ‖dx uδ z‖ ^ α + mδ z ^ β + D.V z ^ bp β + 1) := by
    have := D.hC.ne'
    unfold bp
    field_simp
  linarith

/-- The pointwise bound `crossE4 ≤ 2 a^γ + P^γ + K^γ + |τ_δ|^γ + |τ_ε′|^γ`
(the Young inequality of `main.tex` 1943–1944, for the `ε′`-terms). -/
theorem crossE4_le {K : ℝ} (hK0 : 0 ≤ K) (uδ uε : SobolevGraph d T g) (s : ℝ)
    (y : UnitAddTorus (Fin d)) (z : Q d) :
    crossE4 D uδ uε s y K z ≤ 2 * ‖dx uδ z‖ ^ gamma α β +
      ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β + K ^ gamma α β + |dt uδ z| ^ gamma α β +
        |dt uε (z.1 + s, z.2 + y)| ^ gamma α β := by
  have hγ := D.gamma_gt_one
  have h1 := reg_young hγ (norm_nonneg (dx uδ z)) (norm_nonneg (dx uε (z.1 + s, z.2 + y)))
  have h2 := reg_young hγ (norm_nonneg (dx uδ z)) hK0
  have h3 := reg_young hγ (abs_nonneg (dt uδ z)) (abs_nonneg (dt uε (z.1 + s, z.2 + y)))
  unfold crossE4
  rw [mul_add]
  linarith

theorem crossE4_nonneg {K : ℝ} (hK0 : 0 ≤ K) (uδ uε : SobolevGraph d T g) (s : ℝ)
    (y : UnitAddTorus (Fin d)) (z : Q d) : 0 ≤ crossE4 D uδ uε s y K z := by
  unfold crossE4
  have := norm_nonneg (dx uε (z.1 + s, z.2 + y))
  positivity

/-- **`crude-estimate.epsi-delta-shifted`** (`main.tex` 1939–1941). -/
theorem crude_estimate_shifted {δ ε : ℝ} {mδ mε : CylinderLp d T b} {uδ uε : SobolevGraph d T g}
    (hδ : Regularized D δ mδ uδ) (hε : Regularized D ε mε uε) (hδ0 : 0 ≤ δ) {s : ℝ}
    (hs : s ∈ Icc 0 T) (y : UnitAddTorus (Fin d)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ z ∂cylinderMeasure d T, ‖dxT D z‖ ≤ K) :
    Integrable (crossE3 D mδ uδ uε s y K) (cylinderMeasure d (T - s)) ∧
    Integrable (crossE4 D uδ uε s y K) (cylinderMeasure d (T - s)) ∧
    (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) / D.C -
        (∫ z, mδ z * Fmaj D mε (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) ≤
      (∫ z, crossE3 D mδ uδ uε s y K z ∂cylinderMeasure d (T - s)) +
      δ * (∫ z, crossE4 D uδ uε s y K z ∂cylinderMeasure d (T - s)) +
      (∫ x, D.m₀ x * max (-(sliceTrace D.hT g hs uε (x + y))) 0 ∂torusMeasure d) +
      ∫ x, D.m₀ x * terminalValue D (x + y) ∂torusMeasure d := by
  have hs0 := hs.1
  obtain ⟨hMH, hCT, hCR, hlow, hup⟩ := basic_equality_shifted D hδ hε hs y
  -- the integrability of the envelopes
  have hMS : MemLp (fun z => mδ z) (ENNReal.ofReal β) (cylinderMeasure d (T - s)) :=
    (memLp_m D mδ).mono_measure (cylinderMeasure_sub_le hs0)
  have hP : Integrable (fun z => mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α)
      (cylinderMeasure d (T - s)) :=
    integrable_mul_bp D hMS (memLp_shifted hs0 y (memLp_norm_dx_pow D uε))
  have hA : Integrable (fun z => mδ z * ‖dx uδ z‖ ^ α) (cylinderMeasure d (T - s)) :=
    integrable_mul_bp D hMS ((memLp_norm_dx_pow D uδ).mono_measure (cylinderMeasure_sub_le hs0))
  have hMβ : Integrable (fun z => (mδ z) ^ β) (cylinderMeasure d (T - s)) :=
    integrable_sub hs0 (integrable_m_ae_nonneg D hδ.1)
  have hVβ : Integrable (fun z => D.V z ^ bp β) (cylinderMeasure d (T - s)) :=
    integrable_sub hs0 (integrable_V_rpow D)
  obtain ⟨c3, hc3, h3⟩ := crossE3_le D hK0 one_pos
  have hM0 : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ mδ z :=
    ae_cylinderMeasure_sub hs0 ((Lp.coeFn_nonneg mδ).2 hδ.1)
  have h3S : ∀ᵐ z ∂cylinderMeasure d (T - s), crossE3 D mδ uδ uε s y K z ≤
      1 * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α) +
        c3 * (mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β + 1) := by
    filter_upwards [ae_cylinderMeasure_sub hs0 (h3 mδ hδ.1 uδ uε s y), hM0] with z hz hz0
    exact hz hz0
  have hS3 : Integrable (fun z => 1 * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α) +
      c3 * (mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β + 1))
      (cylinderMeasure d (T - s)) :=
    (hP.const_mul 1).add (((hA.add hMβ).add hVβ).add (integrable_const 1) |>.const_mul c3)
  -- measurability of `crossE3` and `crossE4`
  have hMm : AEStronglyMeasurable (fun z => mδ z) (cylinderMeasure d (T - s)) :=
    hMS.aestronglyMeasurable
  have ham : AEStronglyMeasurable (fun z => ‖dx uδ z‖) (cylinderMeasure d (T - s)) :=
    ((memLp_dx D uδ).mono_measure (cylinderMeasure_sub_le hs0)).aestronglyMeasurable.norm
  have hPm : AEStronglyMeasurable (fun z : Q d => ‖dx uε (z.1 + s, z.2 + y)‖)
      (cylinderMeasure d (T - s)) :=
    (memLp_shifted (f := dx uε) hs0 y (memLp_dx D uε)).aestronglyMeasurable.norm
  have hVm : AEStronglyMeasurable (fun z => D.V z) (cylinderMeasure d (T - s)) :=
    (D.potential.mono_measure (cylinderMeasure_sub_le hs0)).aestronglyMeasurable
  have hτm : AEStronglyMeasurable (fun z => |dt uδ z|) (cylinderMeasure d (T - s)) :=
    ((memLp_dt D uδ).mono_measure (cylinderMeasure_sub_le hs0)).aestronglyMeasurable.norm
  have hτ'm : AEStronglyMeasurable (fun z : Q d => |dt uε (z.1 + s, z.2 + y)|)
      (cylinderMeasure d (T - s)) :=
    (memLp_shifted (f := dt uε) hs0 y (memLp_dt D uε)).aestronglyMeasurable.norm
  have hE3m : AEStronglyMeasurable (crossE3 D mδ uδ uε s y K) (cylinderMeasure d (T - s)) := by
    unfold crossE3
    exact (hMm.mul (((aesm_rpow ham _).add (aesm_rpow hMm _)).add (aesm_rpow hVm _))).mul
      (hPm.add aestronglyMeasurable_const) |>.const_mul _
  have hE3int : Integrable (crossE3 D mδ uδ uε s y K) (cylinderMeasure d (T - s)) := by
    refine hS3.mono' hE3m ?_
    filter_upwards [h3S, hM0, ae_cylinderMeasure_sub hs0 D.potential_one] with z hz hz0 hV
    have : 0 ≤ crossE3 D mδ uδ uε s y K z := by
      unfold crossE3
      have := D.hC
      have := norm_nonneg (dx uε (z.1 + s, z.2 + y))
      have := Real.rpow_nonneg (norm_nonneg (dx uδ z)) (α - 1)
      have := Real.rpow_nonneg hz0 ((α - 1) / α * (β - 1))
      have := Real.rpow_nonneg (by linarith : 0 ≤ D.V z) ((α - 1) / α)
      positivity
    rwa [Real.norm_of_nonneg this]
  have hE4m : AEStronglyMeasurable (crossE4 D uδ uε s y K) (cylinderMeasure d (T - s)) := by
    unfold crossE4
    exact ((aesm_rpow ham _).mul (hPm.add aestronglyMeasurable_const)).add
      ((aesm_rpow hτm _).mul hτ'm)
  have hGa : Integrable (fun z => ‖dx uδ z‖ ^ gamma α β) (cylinderMeasure d (T - s)) :=
    integrable_sub hs0 (integrable_norm_dx_pow_gamma D uδ)
  have hGb : Integrable (fun z : Q d => ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β)
      (cylinderMeasure d (T - s)) := integrable_shifted hs0 y (integrable_norm_dx_pow_gamma D uε)
  have hTa : Integrable (fun z => |dt uδ z| ^ gamma α β) (cylinderMeasure d (T - s)) :=
    integrable_sub hs0 (integrable_abs_dt_pow_gamma D uδ)
  have hTb : Integrable (fun z : Q d => |dt uε (z.1 + s, z.2 + y)| ^ gamma α β)
      (cylinderMeasure d (T - s)) := integrable_shifted hs0 y (integrable_abs_dt_pow_gamma D uε)
  have hS4 : Integrable (fun z : Q d => 2 * ‖dx uδ z‖ ^ gamma α β +
      ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β + K ^ gamma α β + |dt uδ z| ^ gamma α β +
        |dt uε (z.1 + s, z.2 + y)| ^ gamma α β) (cylinderMeasure d (T - s)) :=
    ((((hGa.const_mul 2).add hGb).add (integrable_const _)).add hTa).add hTb
  have hE4int : Integrable (crossE4 D uδ uε s y K) (cylinderMeasure d (T - s)) := by
    refine hS4.mono' hE4m (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (crossE4_nonneg D hK0 uδ uε s y z)]
    exact crossE4_le D hK0 uδ uε s y z
  -- the pointwise bounds of the `G`-term and the `ε′`-term
  have hKS : ∀ᵐ z ∂cylinderMeasure d (T - s), ‖dxT D (z.1, z.2 + y)‖ ≤ K :=
    (measurePreserving_spaceShift (T - s) y).quasiMeasurePreserving.ae
      (ae_cylinderMeasure_sub hs0 hK)
  have hT_le : ∀ᵐ z ∂cylinderMeasure d (T - s),
      crossTransport D mδ uδ uε s y z ≤ crossE3 D mδ uδ uε s y K z := by
    filter_upwards [hM0, ae_cylinderMeasure_sub hs0 D.growth, hKS] with z hz hg hk
    have hMnn : ((Real.toNNReal (mδ z) : ℝ≥0) : ℝ) = mδ z := Real.coe_toNNReal _ hz
    have hG := (hg (dx uδ z) (Real.toNNReal (mδ z))).2.1
    rw [hMnn] at hG
    have h1 : inner ℝ (D.G z (dx uδ z) (Real.toNNReal (mδ z))) (dxDiff D uε s y z) ≤
        ‖D.G z (dx uδ z) (Real.toNNReal (mδ z))‖ * ‖dxDiff D uε s y z‖ := real_inner_le_norm _ _
    have h2 : ‖dxDiff D uε s y z‖ ≤ ‖dx uε (z.1 + s, z.2 + y)‖ + K := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      exact hk
    have hGn := norm_nonneg (D.G z (dx uδ z) (Real.toNNReal (mδ z)))
    have h3 : ‖D.G z (dx uδ z) (Real.toNNReal (mδ z))‖ * ‖dxDiff D uε s y z‖ ≤
        D.C * (‖dx uδ z‖ ^ (α - 1) + (mδ z) ^ ((α - 1) / α * (β - 1)) +
          D.V z ^ ((α - 1) / α)) * (‖dx uε (z.1 + s, z.2 + y)‖ + K) :=
      mul_le_mul hG h2 (norm_nonneg _) (le_trans hGn hG)
    unfold crossTransport crossE3
    calc mδ z * inner ℝ _ (dxDiff D uε s y z) ≤ mδ z * (‖D.G z (dx uδ z)
          (Real.toNNReal (mδ z))‖ * ‖dxDiff D uε s y z‖) := mul_le_mul_of_nonneg_left h1 hz
      _ ≤ mδ z * (D.C * (‖dx uδ z‖ ^ (α - 1) + (mδ z) ^ ((α - 1) / α * (β - 1)) +
          D.V z ^ ((α - 1) / α)) * (‖dx uε (z.1 + s, z.2 + y)‖ + K)) :=
        mul_le_mul_of_nonneg_left h3 hz
      _ = _ := by ring
  have hR_le : ∀ᵐ z ∂cylinderMeasure d (T - s),
      crossReg D uδ uε s y z ≤ crossE4 D uδ uε s y K z := by
    filter_upwards [hKS] with z hk
    have hγ := D.gamma_gt_one
    have h1 := (le_abs_self _).trans (abs_inner_rpow_le hγ (dx uδ z) (dxDiff D uε s y z))
    have h2 : ‖dxDiff D uε s y z‖ ≤ ‖dx uε (z.1 + s, z.2 + y)‖ + K :=
      (norm_sub_le _ _).trans (add_le_add le_rfl hk)
    have h1' := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (norm_nonneg _) _))
    have h4 := rpow_mul_le_abs hγ (dt uδ z) (dt uε (z.1 + s, z.2 + y))
    unfold crossReg crossE4
    linarith
  have hT := integral_mono_ae hCT hE3int hT_le
  have hR := integral_mono_ae hCR hE4int hR_le
  refine ⟨hE3int, hE4int, ?_⟩
  have hδR := mul_le_mul_of_nonneg_left hR hδ0
  linarith [hlow, hup, hT, hδR]

end Cross

end

end Papers.GomesUcer2026
