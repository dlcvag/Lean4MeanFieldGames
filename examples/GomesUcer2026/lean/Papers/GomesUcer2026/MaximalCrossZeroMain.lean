/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalCrossMain
import Papers.GomesUcer2026.MaximalCrossZeroAdmissible

/-!
# The cross estimate `mDu-shift:mfgsolution` for `s = 0` (`main.tex` 3012-3105)

**Conditional on Step 2** (`UpsilonImproved`) only. Theorem `mDu_shift_zero_of_step2`: the
estimate for a spatial translation alone, `∫_0^T ∫ m |Du(t,x+y)|^α ≤ C + C ∫ u⁻(0,x) dx`.

The argument is that of `mDu_shift_of_step2` with the whole cylinder instead of `t < T - s`: the
test value is `υ = u(·,·+y) - 2K` (`admissible_translate`: `translate_space` and `sub_const`, no
seam), so the transport inequality `transport_tested_of_step2` gives
`∫ m₀ (υ(0) - u(0)) ≤ ∫ m (-(υ - u)_t^{ac} + D_pH(Du,m) · D(υ - u))`, and the initial trace of `υ`
is `u(0,x+y) - 2K` itself, so there is no left-trace term. The pointwise bound is the same
(`cross_arith`), with the time cut empty.

Theorem `mDu_shift_Icc_of_step2` combines it with `mDu_shift_of_step2` for `s ∈ [0,T]`
(`s = T` is trivial: the cylinder of height `0` is null).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **Cross estimate `mDu-shift:mfgsolution`** (`main.tex` 3012-3105), for `s = 0`,
**conditional on Step 2** (`UpsilonImproved`) only: there is a constant `C`, depending on the data
and on `m` but not on `u`, `y`, with `∫_0^T ∫ m |Du(t,x+y)|^α ≤ C + C ∫ u⁻(0,x) dx`. -/
theorem mDu_shift_zero_of_step2 (hR : RemedyBound D)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      FourBounds T α β m gr τ → FifthBound T β D.H gr τ → UpsilonImproved D m gr τ a →
      ∀ y : UnitAddTorus (Fin d),
        (∫ z, m z * ‖gr (z.1 + 0, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - 0)) ≤
          C + C * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  have hβ := D.hβ
  have hα := D.hα
  have hC := D.hC
  obtain ⟨Ku, hKu0, hKu⟩ := exists_bound_uT D
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  obtain ⟨C₂, c₀, hC₂, hc₀, hen⟩ := energy_pointwise_le D (K := (0 : ℝ)) le_rfl
  obtain ⟨c, hc, hY⟩ := young_G_pointwise D
  obtain ⟨cF, hcF, hF⟩ := mul_le_eps_bp hβ (θ := (1 : ℝ)) one_pos
  obtain ⟨C₃, hC₃⟩ := uminus_initial_and_mDu_bound D hm
  obtain ⟨Cp, hCp⟩ := integral_posPart_initial_le_const D hm hKu0 hKu
  set μ := cylinderMeasure d T with hμ
  set W₀ : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hW₀
  have hbp : 0 < bp β := bp_pos hβ
  have hW₀mem : MemLp W₀ (ENNReal.ofReal (bp β)) μ :=
    ((memLp_pow_of_memLp hβ hm).add D.potential).const_mul D.C
  have hW₀0 : ∀ᵐ z ∂μ, 0 ≤ W₀ z := (weight_facts D hm).2
  have hW₀β : Integrable (fun z => W₀ z ^ (β / (β - 1))) μ := by
    have := hW₀mem.integrable_norm_rpow'
    rw [ENNReal.toReal_ofReal hbp.le] at this
    refine this.congr ?_
    filter_upwards [hW₀0] with z hz
    rw [Real.norm_of_nonneg hz]; rfl
  have hmβ' : Integrable (fun z => ‖m z‖ ^ β) μ := by
    have := hm.integrable_norm_rpow'
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  set Bm : ℝ := ∫ z, ‖m z‖ ^ β ∂μ with hBm
  set BW : ℝ := ∫ z, W₀ z ^ (β / (β - 1)) ∂μ with hBW
  have hBm0 : 0 ≤ Bm := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hBW0 : 0 ≤ BW := integral_nonneg_of_ae (by
    filter_upwards [hW₀0] with z hz; exact Real.rpow_nonneg hz _)
  set Bc : ℝ := (1 + (c + C₂) / D.C) * (Bm + cF * BW) + c * C₃ with hBc
  set C₁ : ℝ := 2 * D.C * (Bc + 2 * Ku * M₀ + M₀ * Cp) with hC₁
  refine ⟨|C₁| + 2 * D.C * M₀, by positivity, ?_⟩
  intro u gr τ a bT hsol h4 h5 hup y
  simp only [add_zero, sub_zero]
  have hm0 := hsol.density_nonneg
  have hvi := strong_is_weak_cyl D hsol h4
  have hυ := admissible_translate D hsol h4 h5 hR hKu y
  obtain ⟨hFint, hFle⟩ := transport_tested_of_step2 D hup hvi h4 h5 hυ
  set τυ : SignedMeasure (Q d) := τ.map (fun z : Q d => (z.1, z.2 + -y)) with hτυ
  set gυ : Q d → E d := fun z => gr (z.1, z.2 + y) with hgυ
  have hn := translate_rnDeriv (τ := τ) (T := T) y
  have hmp := measurePreserving_spaceShift (d := d) T y
  have hemb : MeasurableEmbedding (fun z : Q d => (z.1, z.2 + y)) :=
    (spaceShiftEquiv d y).measurableEmbedding
  have hmβ : Integrable (fun z => m z ^ β) μ := by
    refine hmβ'.congr ?_
    filter_upwards [hm0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hBmeq : ∫ z, m z ^ β ∂μ = Bm := by
    refine integral_congr_ae ?_
    filter_upwards [hm0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hmβ0 : ∀ᵐ z ∂μ, 0 ≤ m z ^ β := by
    filter_upwards [hm0] with z hz; exact Real.rpow_nonneg hz _
  obtain ⟨Cs, hCs0, hCs⟩ := h4.2.2.2
  have hP1 : Integrable (fun z : Q d => m z * ‖gr (z.1, z.2 + y)‖ ^ α) μ := by
    have := (hCs 0 ⟨le_rfl, D.hT.le⟩ y).1
    simpa using this
  have hW₀s : MemLp (fun z : Q d => W₀ (z.1, z.2 + y)) (ENNReal.ofReal (bp β)) μ :=
    hW₀mem.comp_measurePreserving hmp
  have hP23 : Integrable (fun z : Q d => m z * W₀ (z.1, z.2 + y)) μ :=
    integrable_mul_bp D hm hW₀s
  have hP23le : (∫ z, m z * W₀ (z.1, z.2 + y) ∂μ) ≤ Bm + cF * BW := by
    have hfi : Integrable (fun z : Q d => W₀ (z.1, z.2 + y) ^ (β / (β - 1))) μ :=
      hmp.integrable_comp_of_integrable hW₀β
    have hf0 : ∀ᵐ z ∂μ, 0 ≤ W₀ (z.1, z.2 + y) := hmp.quasiMeasurePreserving.ae hW₀0
    have h1 := integral_mul_le_young (ν := μ) (M := m)
      (f := fun z : Q d => W₀ (z.1, z.2 + y)) hF hmβ hfi hP23 hm0 hf0
    have h3 : (∫ z, W₀ (z.1, z.2 + y) ^ (β / (β - 1)) ∂μ) = BW :=
      hmp.integral_comp hemb (fun z => W₀ z ^ (β / (β - 1)))
    rw [hBmeq, h3] at h1
    exact h1
  have hMW : Integrable (fun z => m z * W₀ z) μ := integrable_mul_bp D hm hW₀mem
  have hMWle : (∫ z, m z * W₀ z ∂μ) ≤ Bm + cF * BW := by
    have h1 := integral_mul_le_young (ν := μ) (M := m) (f := W₀) hF hmβ hW₀β hMW hm0 hW₀0
    rw [hBmeq] at h1; exact h1
  have hGr : Integrable (fun z => m z * ‖gr z‖ ^ α) μ := by
    have := (hCs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hGrle := (hC₃ u gr τ a bT hsol hGr).2
  -- the pointwise inequality
  set ρ₁ : Q d → ℝ := fun z => -(1 / (2 * D.C)) * (m z * ‖gr (z.1, z.2 + y)‖ ^ α) +
    m z * W₀ (z.1, z.2 + y) with hρ₁
  set ρ₂ : Q d → ℝ := fun z => c * (m z * ‖gr z‖ ^ α) + (c + C₂) / D.C * (m z * W₀ z) with hρ₂
  have hwfacts : ∀ᵐ w ∂μ, 0 ≤ m w ∧
      (-(τ.rnDeriv μ w) + D.H w (gr w) (Real.toNNReal (m w)) ≤ 0) ∧
      ∀ (p : E d) (mm : ℝ≥0), ‖p‖ ^ α / D.C - D.C * ((mm : ℝ) ^ (β - 1) + D.V w) ≤
        D.H w p mm := by
    filter_upwards [hm0, hsol.hj_le, D.growth] with w h1 h2 h3
    exact ⟨h1, h2, fun p mm => (h3 p mm).2.2⟩
  have hwcut : ∀ᵐ z ∂μ, 0 ≤ m (z.1, z.2 + y) ∧
      (-(τ.rnDeriv μ (z.1, z.2 + y)) + D.H (z.1, z.2 + y) (gr (z.1, z.2 + y))
        (Real.toNNReal (m (z.1, z.2 + y))) ≤ 0) ∧
      ∀ (p : E d) (mm : ℝ≥0), ‖p‖ ^ α / D.C - D.C * ((mm : ℝ) ^ (β - 1) +
        D.V (z.1, z.2 + y)) ≤ D.H (z.1, z.2 + y) p mm :=
    hmp.quasiMeasurePreserving.ae hwfacts
  have hpt : ∀ᵐ z ∂μ, transportIntegrand (T := T) D m gr τ gυ τυ gr z ≤ ρ₁ z + ρ₂ z := by
    filter_upwards [hn, hm0, hsol.hj_eq, hY, hen, D.potential_one, hW₀0, hwcut]
      with z hnz hmz hhj hYz henz hV1 hW0z hwz
    have hV0 : 0 ≤ D.V z := by linarith
    have hX : 0 ≤ ‖gr z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hMrp : 0 ≤ m z ^ (β - 1) := Real.rpow_nonneg hmz _
    have h4z : W₀ z = D.C * (m z ^ (β - 1) + D.V z) := by
      simp only [hW₀, Real.norm_of_nonneg hmz]
    have h2z : m z * (τ.rnDeriv μ z - inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gr z)) ≤
        C₂ * (m z * D.V z) := by
      have hE := henz (m z) (τ.rnDeriv μ z) (gr z) 0 hmz
        (fun hpos => by have := hhj hpos; linarith) (by simp)
      simp only [inner_zero_right, add_zero, zero_mul] at hE
      have : 0 ≤ 1 / (2 * C₂) * (m z * ‖gr z‖ ^ α) :=
        mul_nonneg (by positivity) (mul_nonneg hmz hX)
      linarith
    have hn' : τυ.rnDeriv μ z = τ.rnDeriv μ (z.1, z.2 + y) := hnz
    obtain ⟨hmw, hjw, hgw⟩ := hwz
    have hgw' := hgw (gr (z.1, z.2 + y)) (Real.toNNReal (m (z.1, z.2 + y)))
    rw [Real.coe_toNNReal _ hmw] at hgw'
    have h1 : -(τ.rnDeriv μ (z.1, z.2 + y)) ≤
        -(‖gr (z.1, z.2 + y)‖ ^ α) / D.C + W₀ (z.1, z.2 + y) := by
      have e : -(‖gr (z.1, z.2 + y)‖ ^ α) / D.C = -(‖gr (z.1, z.2 + y)‖ ^ α / D.C) :=
        neg_div _ _
      simp only [hW₀, Real.norm_of_nonneg hmw]
      rw [e]
      linarith
    have hFe : transportIntegrand (T := T) D m gr τ gυ τυ gr z =
        m z * (-(τυ.rnDeriv μ z - τ.rnDeriv μ z) +
          inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gυ z - gr z)) := rfl
    rw [hFe, hn']
    have := cross_arith (C := D.C) (C₂ := C₂) (c := c) hC hmz hV0 hMrp hc.le hC₂.le h1
      h2z (hYz (m z) (gr z) (gr (z.1, z.2 + y)) hmz) h4z
    rw [show gυ z = gr (z.1, z.2 + y) from rfl, inner_sub_right]
    simp only [hρ₁, hρ₂]
    linarith [this]
  -- integrals
  have hρ₁i : Integrable ρ₁ μ := (hP1.const_mul (-(1 / (2 * D.C)))).add hP23
  have hρ₂i : Integrable ρ₂ μ := (hGr.const_mul c).add (hMW.const_mul _)
  have hFI : (∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂μ) ≤
      ∫ z, (ρ₁ z + ρ₂ z) ∂μ := integral_mono_ae hFint (hρ₁i.add hρ₂i) hpt
  have hρ₁val : (∫ z, ρ₁ z ∂μ) =
      -(1 / (2 * D.C)) * (∫ z, m z * ‖gr (z.1, z.2 + y)‖ ^ α ∂μ) +
        ∫ z, m z * W₀ (z.1, z.2 + y) ∂μ := by
    simp only [hρ₁]
    rw [integral_add (hP1.const_mul _) hP23, integral_const_mul]
  have hρ₂val : (∫ z, ρ₂ z ∂μ) = c * (∫ z, m z * ‖gr z‖ ^ α ∂μ) +
      (c + C₂) / D.C * ∫ z, m z * W₀ z ∂μ := by
    simp only [hρ₂]
    rw [integral_add (hGr.const_mul c) (hMW.const_mul _), integral_const_mul, integral_const_mul]
  set L : ℝ := ∫ z, m z * ‖gr (z.1, z.2 + y)‖ ^ α ∂μ with hL
  have hFtot : (∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂μ) ≤
      -(1 / (2 * D.C)) * L + Bc := by
    have hc1 : 0 ≤ (c + C₂) / D.C := by positivity
    have e1 := mul_le_mul_of_nonneg_left hMWle hc1
    have e2 := mul_le_mul_of_nonneg_left hGrle hc.le
    rw [hBc]
    have hadd : (∫ z, (ρ₁ z + ρ₂ z) ∂μ) = (∫ z, ρ₁ z ∂μ) + ∫ z, ρ₂ z ∂μ := integral_add hρ₁i hρ₂i
    linarith [hFI, hadd, hρ₁val, hρ₂val, hP23le, e1, e2]
  -- the data terms
  have hmpa := measurePreserving_add_right (torusMeasure d) y
  have hm₀m : AEStronglyMeasurable D.m₀ (torusMeasure d) := D.m₀_continuous.aestronglyMeasurable
  have hm₀b : ∀ᵐ x ∂torusMeasure d, ‖D.m₀ x‖ ≤ M₀ :=
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM₀ x
  have hai : Integrable a (torusMeasure d) := hsol.traces.2.2.1
  have hRy : Integrable (fun x => a (x + y)) (torusMeasure d) :=
    hmpa.integrable_comp_of_integrable hai
  have hυa : Integrable (fun x => a (x + y) - 2 * Ku - a x) (torusMeasure d) :=
    (hRy.sub (integrable_const _)).sub hai
  have hLi : Integrable (fun x => D.m₀ x * (a (x + y) - 2 * Ku - a x)) (torusMeasure d) :=
    hυa.bdd_mul hm₀m hm₀b
  have hΘi : Integrable (fun x => -(M₀ * max (-(a (x + y))) 0) - 2 * Ku * M₀ -
      M₀ * max (a x) 0) (torusMeasure d) :=
    (((hRy.neg_part).const_mul M₀).neg.sub (integrable_const _)).sub
      ((hai.pos_part).const_mul M₀)
  have hΘle : (∫ x, (-(M₀ * max (-(a (x + y))) 0) - 2 * Ku * M₀ - M₀ * max (a x) 0)
      ∂torusMeasure d) ≤ ∫ x, D.m₀ x * (a (x + y) - 2 * Ku - a x) ∂torusMeasure d := by
    refine integral_mono hΘi hLi fun x => ?_
    have h1 := hM₀ x
    rw [abs_of_nonneg (D.m₀_nonnegative x)] at h1
    exact data_arith (D.m₀_nonnegative x) h1 hKu0
  have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
  have hΘval : (∫ x, (-(M₀ * max (-(a (x + y))) 0) - 2 * Ku * M₀ - M₀ * max (a x) 0)
      ∂torusMeasure d) = -(M₀ * ∫ x, max (-(a x)) 0 ∂torusMeasure d) - 2 * Ku * M₀ -
        M₀ * ∫ x, max (a x) 0 ∂torusMeasure d := by
    have j1 : Integrable (fun x => M₀ * max (-(a (x + y))) 0) (torusMeasure d) :=
      hRy.neg_part.const_mul M₀
    have j2 : Integrable (fun x => -(M₀ * max (-(a (x + y))) 0)) (torusMeasure d) := j1.neg
    have j3 : Integrable (fun x => -(M₀ * max (-(a (x + y))) 0) - 2 * Ku * M₀)
        (torusMeasure d) := j2.sub (integrable_const _)
    have j4 : Integrable (fun x => M₀ * max (a x) 0) (torusMeasure d) :=
      hai.pos_part.const_mul M₀
    rw [integral_sub j3 j4, integral_sub j2 (integrable_const _), integral_neg,
      integral_const_mul, integral_const_mul, integral_const, hν1]
    have : (∫ x, max (-(a (x + y))) 0 ∂torusMeasure d) = ∫ x, max (-(a x)) 0 ∂torusMeasure d :=
      integral_add_right_eq_self (fun x => max (-(a x)) 0) y
    rw [this]
    simp [integral_const_mul]
  have hpos := hCp u gr τ a bT hsol
  have hA0 : 0 ≤ ∫ x, max (-(a x)) 0 ∂torusMeasure d :=
    integral_nonneg fun x => le_max_right _ _
  have hsum := hFle
  have hP1' := mul_le_mul_of_nonneg_left hpos hM₀0
  have hmain : (1 / (2 * D.C)) * L ≤ Bc + M₀ * ∫ x, max (-(a x)) 0 ∂torusMeasure d +
      2 * Ku * M₀ + M₀ * Cp := by
    linarith [hΘle, hΘval, hsum, hFtot, hP1']
  have hL2 : L ≤ C₁ + 2 * D.C * M₀ * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
    have h := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2 * D.C)
    have e : 2 * D.C * (1 / (2 * D.C) * L) = L := by field_simp
    rw [e] at h
    have e2 : 2 * D.C * (Bc + M₀ * ∫ x, max (-(a x)) 0 ∂torusMeasure d +
        2 * Ku * M₀ + M₀ * Cp) = C₁ + 2 * D.C * M₀ * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
      rw [hC₁]; ring
    linarith
  have habs := le_abs_self C₁
  have hnn : 0 ≤ 2 * D.C * M₀ := by positivity
  nlinarith [mul_nonneg hnn hA0, mul_nonneg (abs_nonneg C₁) hA0]

end Main

end

end Papers.GomesUcer2026
