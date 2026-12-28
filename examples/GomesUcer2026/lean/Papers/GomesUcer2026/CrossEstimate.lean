/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.CrossCrude

/-!
# The shifted cross estimate (`cross-estimate`)

`shifted_cross_estimate` (`main.tex` 1889–1947, `prop:cross-estimate`): for `0 < δ ≤ ε ≤ 1`,
solutions `(m_δ, u_δ)` and `(m_ε, u_ε)` of the regularized problems, `s ∈ [0,T]` and `y ∈ 𝕋^d`,
`∫_0^{T-s} ∫ m_δ |Du_ε^{[s,y]}|^α ≤ C` with `C` independent of `δ, ε, s, y` and of the solutions.

The proof follows the paper: `basic_equality_shifted` (`CrossEquality.lean`,
`basic-equality.epsi-delta-shifted`), `crude_estimate_shifted` (`CrossCrude.lean`,
`crude-estimate.epsi-delta-shifted`), then Young's inequality in each integral
(`estimate.epsi-delta-shifted`, the integrals of `crossE3_le` and `crossE4_le`, with `θ` chosen to
absorb `∫ m_δ |Du_ε^{[s,y]}|^α` into the left-hand side), and finally the bounds of
`basic_estimates` for `δ` and for `ε` (`mDu-basic`, `m.bound`, `epsi-dependent-bound`),
where `δ ≤ ε` is used for the `ε`-weighted `γ`-terms of `u_ε`.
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

section Cross

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- **`cross-estimate`** (`main.tex` 1889–1947): the constant is independent of `ε, δ`,
the shifts `(s, y)` and the solutions. -/
theorem shifted_cross_estimate (hAB : Alternative D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε δ : ℝ, 0 < δ → δ ≤ ε → ε ≤ 1 →
      ∀ (mδ mε : CylinderLp d T b) (uδ uε : SobolevGraph d T g),
        Regularized D δ mδ uδ → Regularized D ε mε uε →
        ∀ s ∈ Icc 0 T, ∀ y : UnitAddTorus (Fin d),
          Integrable (fun z => mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α)
            (cylinderMeasure d (T - s)) ∧
          (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α
            ∂cylinderMeasure d (T - s)) ≤ C := by
  obtain ⟨C1, hC1, hbas⟩ := basic_estimates D
  obtain ⟨CL, hCL⟩ := lower_L1_uniform D hAB
  obtain ⟨K, hK0, hK⟩ := exists_bound_dxT D
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_uT D
  have hθ : 0 < 1 / (2 * D.C) := by have := D.hC; positivity
  obtain ⟨c3, hc3, h3⟩ := crossE3_le D hK0 hθ
  obtain ⟨cF, hcF, hF⟩ := mul_le_eps_bp D.hβ (θ := 1) one_pos
  set κ : ℝ := (cylinderMeasure d T).real univ with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  have hγ := D.gamma_gt_one
  have hDC := D.hC
  set CL' : ℝ := max CL 0 with hCL'
  have hCL'0 : 0 ≤ CL' := le_max_right _ _
  have hpow0 : 0 ≤ (2 * D.C) ^ bp β := Real.rpow_nonneg (by linarith) _
  have hKγ0 : 0 ≤ K ^ gamma α β := Real.rpow_nonneg hK0 _
  set Rtot : ℝ := (C1 + cF * ((2 * D.C) ^ bp β * (C1 + D.C))) +
    c3 * (C1 + C1 + D.C + κ) + (3 * C1 + K ^ gamma α β * κ) + M₀ * CL' + M₀ * K₀ with hRtot
  have hRtot0 : 0 ≤ Rtot := by positivity
  refine ⟨2 * D.C * Rtot + 1, by positivity,
    fun ε δ hδ0 hδε hε1 mδ mε uδ uε hδ hε s hs y => ?_⟩
  have hs0 := hs.1
  have hε0 : 0 < ε := lt_of_lt_of_le hδ0 hδε
  have hδ1 : δ ≤ 1 := hδε.trans hε1
  obtain ⟨-, hD1, hD2, hD3, -, -⟩ := hbas δ hδ0 hδ1 mδ uδ hδ
  obtain ⟨-, -, hE2, hE3', -, -⟩ := hbas ε hε0 hε1 mε uε hε
  obtain ⟨hE3int, hE4int, hcrude⟩ := crude_estimate_shifted D hδ hε hδ0.le hs y hK0 hK
  -- membership and integrability on the shorter cylinder
  have hMS : MemLp (fun z => mδ z) (ENNReal.ofReal β) (cylinderMeasure d (T - s)) :=
    (memLp_m D mδ).mono_measure (cylinderMeasure_sub_le hs0)
  have hP : Integrable (fun z => mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α)
      (cylinderMeasure d (T - s)) :=
    integrable_mul_bp D hMS (memLp_shifted hs0 y (memLp_norm_dx_pow D uε))
  refine ⟨hP, ?_⟩
  have hA : Integrable (fun z => mδ z * ‖dx uδ z‖ ^ α) (cylinderMeasure d (T - s)) :=
    integrable_mul_bp D hMS ((memLp_norm_dx_pow D uδ).mono_measure (cylinderMeasure_sub_le hs0))
  have hMβ : Integrable (fun z => (mδ z) ^ β) (cylinderMeasure d (T - s)) :=
    integrable_sub hs0 (integrable_m_ae_nonneg D hδ.1)
  have hVβ : Integrable (fun z => D.V z ^ bp β) (cylinderMeasure d (T - s)) :=
    integrable_sub hs0 (integrable_V_rpow D)
  have hM0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ mδ z := (Lp.coeFn_nonneg mδ).2 hδ.1
  have hM0S : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ mδ z := ae_cylinderMeasure_sub hs0 hM0
  have hV1 : ∀ᵐ z ∂cylinderMeasure d T, 1 ≤ D.V z := D.potential_one
  -- the integrals over the shorter cylinder are bounded by those over the cylinder
  have hMβle : (∫ z, (mδ z) ^ β ∂cylinderMeasure d (T - s)) ≤ C1 :=
    (integral_sub_le hs0 (integrable_m_ae_nonneg D hδ.1)
      (by filter_upwards [hM0] with z hz using Real.rpow_nonneg hz _)).trans hD2
  have hAle : (∫ z, mδ z * ‖dx uδ z‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C1 :=
    (integral_sub_le hs0 (integrable_m_mul_norm_dx_pow D mδ uδ)
      (by filter_upwards [hM0] with z hz using
        mul_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _))).trans hD1
  have hVle : (∫ z, D.V z ^ bp β ∂cylinderMeasure d (T - s)) ≤ D.C :=
    (integral_sub_le hs0 (integrable_V_rpow D)
      (by filter_upwards [hV1] with z hz using Real.rpow_nonneg (by linarith) _)).trans
        D.potential_bound
  have h1le : (∫ z : Q d, (1 : ℝ) ∂cylinderMeasure d (T - s)) ≤ κ := by
    have := integral_sub_le (T := T) hs0 (integrable_const (1 : ℝ))
      (Eventually.of_forall fun z : Q d => zero_le_one)
    simpa [hκ] using this
  -- (b1) the first line of the crude estimate
  have hFpt : ∀ᵐ z ∂cylinderMeasure d (T - s), mδ z * Fmaj D mε (z.1 + s, z.2 + y) ≤
      1 * (mδ z) ^ β + cF * Fmaj D mε (z.1 + s, z.2 + y) ^ bp β := by
    filter_upwards [hM0S, ae_shifted D hs0 y (Fmaj_nonneg D hε.1)] with z hz hz'
    exact hF _ _ hz hz'
  have hF1 : Integrable (fun z => mδ z * Fmaj D mε (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) :=
    integrable_mul_bp D hMS (memLp_shifted hs0 y (Fmaj_memLp D hε.1))
  have hFb : Integrable (fun z : Q d => Fmaj D mε (z.1 + s, z.2 + y) ^ bp β)
      (cylinderMeasure d (T - s)) := integrable_shifted hs0 y (integrable_Fmaj_pow D hε.1)
  have hFble : (∫ z : Q d, Fmaj D mε (z.1 + s, z.2 + y) ^ bp β ∂cylinderMeasure d (T - s)) ≤
      (2 * D.C) ^ bp β * (C1 + D.C) := by
    refine (integral_shifted_le hs0 y (integrable_Fmaj_pow D hε.1)
      ((Fmaj_nonneg D hε.1).mono fun z hz => Real.rpow_nonneg hz _)).trans
      ((integral_Fmaj_pow_le D hε.1).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) hpow0
  have hIF : (∫ z, mδ z * Fmaj D mε (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) ≤
      C1 + cF * ((2 * D.C) ^ bp β * (C1 + D.C)) := by
    have i1 : Integrable (fun z => 1 * (mδ z) ^ β) (cylinderMeasure d (T - s)) :=
      hMβ.const_mul 1
    have i2 : Integrable (fun z : Q d => cF * Fmaj D mε (z.1 + s, z.2 + y) ^ bp β)
        (cylinderMeasure d (T - s)) := hFb.const_mul cF
    have h : (∫ z, mδ z * Fmaj D mε (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) ≤
        ∫ z : Q d, (1 * (mδ z) ^ β + cF * Fmaj D mε (z.1 + s, z.2 + y) ^ bp β)
          ∂cylinderMeasure d (T - s) := integral_mono_ae hF1 (i1.add i2) hFpt
    have e : (∫ z : Q d, (1 * (mδ z) ^ β + cF * Fmaj D mε (z.1 + s, z.2 + y) ^ bp β)
        ∂cylinderMeasure d (T - s)) = 1 * (∫ z, (mδ z) ^ β ∂cylinderMeasure d (T - s)) +
          cF * (∫ z : Q d, Fmaj D mε (z.1 + s, z.2 + y) ^ bp β ∂cylinderMeasure d (T - s)) := by
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    have := mul_le_mul_of_nonneg_left hFble hcF.le
    linarith [h, e, this, hMβle]
  -- (b2) the `G`-term, after Young's inequality
  have hpt3 : ∀ᵐ z ∂cylinderMeasure d (T - s), crossE3 D mδ uδ uε s y K z ≤
      1 / (2 * D.C) * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α) +
        c3 * (mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β + 1) := by
    filter_upwards [ae_cylinderMeasure_sub hs0 (h3 mδ hδ.1 uδ uε s y), hM0S] with z hz hz0
    exact hz hz0
  have henv3 : Integrable (fun z => 1 / (2 * D.C) * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α) +
      c3 * (mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β + 1))
      (cylinderMeasure d (T - s)) :=
    (hP.const_mul _).add ((((hA.add hMβ).add hVβ).add (integrable_const 1)).const_mul c3)
  have hI3 : (∫ z, crossE3 D mδ uδ uε s y K z ∂cylinderMeasure d (T - s)) ≤
      1 / (2 * D.C) * (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) +
        c3 * (C1 + C1 + D.C + κ) := by
    have h := integral_mono_ae hE3int henv3 hpt3
    have j1 : Integrable (fun z => 1 / (2 * D.C) * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α))
        (cylinderMeasure d (T - s)) := hP.const_mul _
    have j2 : Integrable (fun z => c3 * (mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β + 1))
        (cylinderMeasure d (T - s)) :=
      (((hA.add hMβ).add hVβ).add (integrable_const 1)).const_mul c3
    have k1 : Integrable (fun z => mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β + 1)
        (cylinderMeasure d (T - s)) := ((hA.add hMβ).add hVβ).add (integrable_const 1)
    have k2 : Integrable (fun z => mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β)
        (cylinderMeasure d (T - s)) := (hA.add hMβ).add hVβ
    have k3 : Integrable (fun z => mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β)
        (cylinderMeasure d (T - s)) := hA.add hMβ
    have e : (∫ z, (1 / (2 * D.C) * (mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α) +
        c3 * (mδ z * ‖dx uδ z‖ ^ α + (mδ z) ^ β + D.V z ^ bp β + 1))
        ∂cylinderMeasure d (T - s)) =
        1 / (2 * D.C) * (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) +
        c3 * ((∫ z, mδ z * ‖dx uδ z‖ ^ α ∂cylinderMeasure d (T - s)) +
          (∫ z, (mδ z) ^ β ∂cylinderMeasure d (T - s)) +
          (∫ z, D.V z ^ bp β ∂cylinderMeasure d (T - s)) +
          (∫ z : Q d, (1 : ℝ) ∂cylinderMeasure d (T - s))) := by
      rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_add k2
        (integrable_const 1), integral_add k3 hVβ, integral_add hA hMβ]
    have h4 := mul_le_mul_of_nonneg_left (show (∫ z, mδ z * ‖dx uδ z‖ ^ α
        ∂cylinderMeasure d (T - s)) + (∫ z, (mδ z) ^ β ∂cylinderMeasure d (T - s)) +
        (∫ z, D.V z ^ bp β ∂cylinderMeasure d (T - s)) +
        (∫ z : Q d, (1 : ℝ) ∂cylinderMeasure d (T - s)) ≤ C1 + C1 + D.C + κ by
      linarith) hc3.le
    linarith
  -- (b3) the `ε′`-terms, after Young's inequality
  have hS4 : Integrable (fun z : Q d => 2 * ‖dx uδ z‖ ^ gamma α β +
      ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β + K ^ gamma α β + |dt uδ z| ^ gamma α β +
        |dt uε (z.1 + s, z.2 + y)| ^ gamma α β) (cylinderMeasure d (T - s)) := by
    have hGa := integrable_sub hs0 (integrable_norm_dx_pow_gamma D uδ)
    have hGb := integrable_shifted hs0 y (integrable_norm_dx_pow_gamma D uε)
    have hTa := integrable_sub hs0 (integrable_abs_dt_pow_gamma D uδ)
    have hTb := integrable_shifted hs0 y (integrable_abs_dt_pow_gamma D uε)
    exact ((((hGa.const_mul 2).add hGb).add (integrable_const _)).add hTa).add hTb
  have hGa := integrable_sub hs0 (integrable_norm_dx_pow_gamma D uδ)
  have hGb := integrable_shifted hs0 y (integrable_norm_dx_pow_gamma D uε)
  have hTa := integrable_sub hs0 (integrable_abs_dt_pow_gamma D uδ)
  have hTb := integrable_shifted hs0 y (integrable_abs_dt_pow_gamma D uε)
  have hK1 : (∫ z : Q d, K ^ gamma α β ∂cylinderMeasure d (T - s)) ≤ K ^ gamma α β * κ := by
    have e : (∫ z : Q d, K ^ gamma α β ∂cylinderMeasure d (T - s)) =
        K ^ gamma α β * ∫ z : Q d, (1 : ℝ) ∂cylinderMeasure d (T - s) := by
      rw [integral_const, integral_const]; simp [mul_comm]
    rw [e]
    exact mul_le_mul_of_nonneg_left h1le hKγ0
  have hI4a : (∫ z, crossE4 D uδ uε s y K z ∂cylinderMeasure d (T - s)) ≤
      2 * (∫ z, ‖dx uδ z‖ ^ gamma α β ∂cylinderMeasure d (T - s)) +
        (∫ z : Q d, ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β ∂cylinderMeasure d (T - s)) +
        (∫ z : Q d, K ^ gamma α β ∂cylinderMeasure d (T - s)) +
        (∫ z, |dt uδ z| ^ gamma α β ∂cylinderMeasure d (T - s)) +
        (∫ z : Q d, |dt uε (z.1 + s, z.2 + y)| ^ gamma α β ∂cylinderMeasure d (T - s)) := by
    have h := integral_mono_ae hE4int hS4 (Eventually.of_forall fun z =>
      crossE4_le D hK0 uδ uε s y z)
    have m1 : Integrable (fun z => 2 * ‖dx uδ z‖ ^ gamma α β) (cylinderMeasure d (T - s)) :=
      hGa.const_mul 2
    have m2 : Integrable (fun z : Q d => 2 * ‖dx uδ z‖ ^ gamma α β +
        ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β) (cylinderMeasure d (T - s)) := m1.add hGb
    have m3 : Integrable (fun z : Q d => 2 * ‖dx uδ z‖ ^ gamma α β +
        ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β + K ^ gamma α β) (cylinderMeasure d (T - s)) :=
      m2.add (integrable_const _)
    have m4 : Integrable (fun z : Q d => 2 * ‖dx uδ z‖ ^ gamma α β +
        ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β + K ^ gamma α β + |dt uδ z| ^ gamma α β)
        (cylinderMeasure d (T - s)) := m3.add hTa
    rw [integral_add m4 hTb, integral_add m3 hTa, integral_add m2 (integrable_const _),
      integral_add m1 hGb, integral_const_mul] at h
    exact h
  -- the sums of the `γ`-integrals over the full cylinder
  have hGaT : (∫ z, ‖dx uδ z‖ ^ gamma α β ∂cylinderMeasure d (T - s)) ≤
      ∫ z, ‖dx uδ z‖ ^ gamma α β ∂cylinderMeasure d T :=
    integral_sub_le hs0 (integrable_norm_dx_pow_gamma D uδ)
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hTaT : (∫ z, |dt uδ z| ^ gamma α β ∂cylinderMeasure d (T - s)) ≤
      ∫ z, |dt uδ z| ^ gamma α β ∂cylinderMeasure d T :=
    integral_sub_le hs0 (integrable_abs_dt_pow_gamma D uδ)
      (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _)
  have hGbT : (∫ z : Q d, ‖dx uε (z.1 + s, z.2 + y)‖ ^ gamma α β ∂cylinderMeasure d (T - s)) ≤
      ∫ z, ‖dx uε z‖ ^ gamma α β ∂cylinderMeasure d T :=
    integral_shifted_le hs0 y (integrable_norm_dx_pow_gamma D uε)
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hTbT : (∫ z : Q d, |dt uε (z.1 + s, z.2 + y)| ^ gamma α β ∂cylinderMeasure d (T - s)) ≤
      ∫ z, |dt uε z| ^ gamma α β ∂cylinderMeasure d T :=
    integral_shifted_le hs0 y (integrable_abs_dt_pow_gamma D uε)
      (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _)
  have hD3' : δ * ((∫ z, ‖dx uδ z‖ ^ gamma α β ∂cylinderMeasure d T) +
      ∫ z, |dt uδ z| ^ gamma α β ∂cylinderMeasure d T) ≤ C1 := by
    rw [← integral_add (integrable_norm_dx_pow_gamma D uδ) (integrable_abs_dt_pow_gamma D uδ)]
    exact hD3
  have hE3'' : ε * ((∫ z, ‖dx uε z‖ ^ gamma α β ∂cylinderMeasure d T) +
      ∫ z, |dt uε z| ^ gamma α β ∂cylinderMeasure d T) ≤ C1 := by
    rw [← integral_add (integrable_norm_dx_pow_gamma D uε) (integrable_abs_dt_pow_gamma D uε)]
    exact hE3'
  have hAa0 : 0 ≤ ∫ z, ‖dx uδ z‖ ^ gamma α β ∂cylinderMeasure d (T - s) :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hTa0 : 0 ≤ ∫ z, |dt uδ z| ^ gamma α β ∂cylinderMeasure d (T - s) :=
    integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hAT0 : 0 ≤ ∫ z, ‖dx uε z‖ ^ gamma α β ∂cylinderMeasure d T :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hTT0 : 0 ≤ ∫ z, |dt uε z| ^ gamma α β ∂cylinderMeasure d T :=
    integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hI4 : δ * (∫ z, crossE4 D uδ uε s y K z ∂cylinderMeasure d (T - s)) ≤
      3 * C1 + K ^ gamma α β * κ := by
    have h1 := mul_le_mul_of_nonneg_left hI4a hδ0.le
    have g1 := mul_le_mul_of_nonneg_left hGaT hδ0.le
    have g2 := mul_le_mul_of_nonneg_left hTaT hδ0.le
    have g3 := mul_le_mul_of_nonneg_left hGbT hδ0.le
    have g4 := mul_le_mul_of_nonneg_left hTbT hδ0.le
    have g5 := mul_le_mul_of_nonneg_right hδε hAT0
    have g6 := mul_le_mul_of_nonneg_right hδε hTT0
    have g7 := mul_le_mul_of_nonneg_left hK1 hδ0.le
    have g8 : δ * (K ^ gamma α β * κ) ≤ K ^ gamma α β * κ :=
      mul_le_of_le_one_left (mul_nonneg hKγ0 hκ0) hδ1
    have g9 := mul_nonneg hδ0.le hTa0
    have g10 := mul_nonneg hδ0.le (integral_nonneg (μ := cylinderMeasure d T)
      fun z => Real.rpow_nonneg (abs_nonneg (dt uδ z)) (gamma α β))
    linarith
  -- (b4) the data terms
  have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
  have hN0 : (∫ x, D.m₀ x * max (-(sliceTrace D.hT g hs uε (x + y))) 0 ∂torusMeasure d) ≤
      M₀ * CL' := by
    have hint : Integrable (fun x => max (-(sliceTrace D.hT g hs uε x)) 0) (torusMeasure d) :=
      (integrable_sliceTrace D hs uε).neg_part
    have hint' : Integrable (fun x => max (-(sliceTrace D.hT g hs uε (x + y))) 0)
        (torusMeasure d) :=
      (measurePreserving_add_right (torusMeasure d) y).integrable_comp_of_integrable hint
    have h1 := integral_mono_ae (integrable_bdd_m₀ D hM₀ hint') (hint'.const_mul M₀)
      (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hM₀ x)) (le_max_right _ _))
    rw [integral_const_mul, integral_add_right_eq_self
      (fun x => max (-(sliceTrace D.hT g hs uε x)) 0) y] at h1
    have h2 := hCL ε hε0 hε1 mε uε hε s hs
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (le_max_left CL 0)) hM₀0
    linarith
  have hB0 : (∫ x, D.m₀ x * terminalValue D (x + y) ∂torusMeasure d) ≤ M₀ * K₀ := by
    have h := integral_mono_ae (integrable_m₀_terminal D y) (integrable_const (M₀ * K₀))
      (Eventually.of_forall fun x => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (hM₀ x) (hK₀ (x + y)) (abs_nonneg _) ((abs_nonneg _).trans (hM₀ x)))
    rw [integral_const, hν1] at h
    simpa using h
  -- absorption
  have hkey : (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) /
      (2 * D.C) ≤ Rtot := by
    have hdiv : (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) /
        D.C = 2 * ((∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α
          ∂cylinderMeasure d (T - s)) / (2 * D.C)) := by
      field_simp
    have hdiv2 : 1 / (2 * D.C) * (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α
        ∂cylinderMeasure d (T - s)) = (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α
          ∂cylinderMeasure d (T - s)) / (2 * D.C) := by
      field_simp
    rw [hdiv] at hcrude
    rw [hdiv2] at hI3
    rw [hRtot]
    linarith [hcrude, hI3, hI4, hN0, hB0, hIF]
  have := (div_le_iff₀ (by positivity : 0 < 2 * D.C)).1 hkey
  linarith

end Cross

end

end Papers.GomesUcer2026
