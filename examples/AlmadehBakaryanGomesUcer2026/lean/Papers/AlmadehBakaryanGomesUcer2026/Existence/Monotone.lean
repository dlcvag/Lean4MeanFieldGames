/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.RectangleRegularizer
import AnalysisBase.Sobolev.RectangleZero
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.OperatorBounds

/-!
# Monotonicity of the regularized operator `A_ε` on `M₀⁺`

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Proposition 3.14
(`Monotonicity theorem`, lines 1119-1153): `A_ε` is monotone on `M₀⁺`, part by part.

* `perspPart_monotone`: the perspective part, on `M₀⁺`. Agreed deviation from the paper (owner,
  19 November 2026, design question 10): instead of the Gâteaux derivative of the convex functional
  `J`, the pointwise inequality `perspective_monotone_nonneg_paper` (Assumption 1) is integrated.
* `rankPart_monotone`: `⟨𝒜_g w₁ - 𝒜_g w₂, w₁ - w₂⟩ = ∫ (w₁ - w₂)(w₁ - w₂)_x = 0`
  (`RectW1p0.integral_derivSnd_mul_value_eq_zero`), on all of `W`.
* `regPart_monotone`: from `RectW1p0.isMonotoneOperator_regularizer`, on all of `W`.
* `regOperator_isMonotone`: `IsMonotoneOperator M₀⁺ A_ε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.Monotone
open scoped ENNReal

namespace RankingMFPChallenge.Existence

section Monotone

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- The three coordinate maps are linear, so on `w₁ - w₂` they are a.e. the differences. -/
theorem Wt_sub_ae (hT : 0 < T) (w₁ w₂ : W hT (ENNReal.ofReal q)) :
    ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      Wt hT q (w₁ - w₂) z = Wt hT q w₁ z - Wt hT q w₂ z := by
  have h := Lp.coeFn_sub
    (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w₁)
    (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w₂)
  rw [← map_sub] at h
  filter_upwards [h] with z hz
  exact hz

/-- See `Wt_sub_ae`. -/
theorem Wx_sub_ae (hT : 0 < T) (w₁ w₂ : W hT (ENNReal.ofReal q)) :
    ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      Wx hT q (w₁ - w₂) z = Wx hT q w₁ z - Wx hT q w₂ z := by
  have h := Lp.coeFn_sub
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w₁)
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w₂)
  rw [← map_sub] at h
  filter_upwards [h] with z hz
  exact hz

/-- See `Wt_sub_ae`. -/
theorem Wv_sub_ae (hT : 0 < T) (w₁ w₂ : W hT (ENNReal.ofReal q)) :
    ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      Wv hT q (w₁ - w₂) z = Wv hT q w₁ z - Wv hT q w₂ z := by
  have h := Lp.coeFn_sub
    (RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w₁)
    (RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w₂)
  rw [← map_sub] at h
  filter_upwards [h] with z hz
  exact hz

/-- The value of the perspective part: `⟨𝒜_F̃ w, ζ⟩ = ∫ G_j ζ_t + ∫ G_m ζ_x`. -/
theorem perspPart_apply (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    (w ζ : W hT (ENNReal.ofReal q)) :
    perspPart H hT m₀ mT (one_lt_of_growth hg hq) ε w ζ =
      (∫ z, Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wt hT q ζ z
          ∂(rectMeasure 0 T 0 1)) +
        ∫ z, Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wx hT q ζ z
          ∂(rectMeasure 0 T 0 1) := by
  have hq1 := one_lt_of_growth hg hq
  have h1 := lpDualOr_of_memLp (rectMeasure 0 T 0 1) hq1 (memLp_Gj hH hdata hg hT hq hε w)
    (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)
  have h2 := lpDualOr_of_memLp (rectMeasure 0 T 0 1) hq1 (memLp_Gm hH hdata hg hT hq hε w)
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)
  simp only [perspPart, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  rw [h1, h2]

/-- The value of the ranking part: `⟨𝒜_g w, ζ⟩ = ∫ (w + φ⁰) ζ_x`. -/
theorem rankPart_apply (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H)
    (hT : 0 < T) (hq : hg.l + 1 ≤ q) (w ζ : W hT (ENNReal.ofReal q)) :
    rankPart hT m₀ mT (one_lt_of_growth hg hq) w ζ =
      ∫ z, (Wv hT q w z + phi0 T m₀ mT z) * Wx hT q ζ z ∂(rectMeasure 0 T 0 1) := by
  have h3 := lpDualOr_of_memLp (rectMeasure 0 T 0 1) (one_lt_of_growth hg hq)
    (memLp_rank hdata hg hT hq w)
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)
  simp only [rankPart, ContinuousLinearMap.comp_apply]
  rw [h3]

/-- **Perspective part** (Proposition 3.14, lines 1119-1134), on `M₀⁺`: for `w₁, w₂ ∈ M₀⁺`,
`⟨𝒜_F̃ w₁ - 𝒜_F̃ w₂, w₁ - w₂⟩ ≥ 0`. The pointwise inequality
`perspective_monotone_nonneg_paper` is integrated over `Ω` (agreed deviation from the paper). -/
theorem perspPart_monotone (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    {w₁ w₂ : W hT (ENNReal.ofReal q)}
    (hw₁ : w₁ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    (hw₂ : w₂ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :
    0 ≤ (perspPart H hT m₀ mT (one_lt_of_growth hg hq) ε w₁ -
      perspPart H hT m₀ mT (one_lt_of_growth hg hq) ε w₂) (w₁ - w₂) := by
  rw [ContinuousLinearMap.sub_apply, perspPart_apply hH hdata hg hT hq hε,
    perspPart_apply hH hdata hg hT hq hε]
  set d := w₁ - w₂ with hd
  have i1 := integrable_Gj_mul hH hdata hg hT hq hε w₁ d
  have i2 := integrable_Gm_mul hH hdata hg hT hq hε w₁ d
  have i3 := integrable_Gj_mul hH hdata hg hT hq hε w₂ d
  have i4 := integrable_Gm_mul hH hdata hg hT hq hε w₂ d
  have key : (∫ z, ((Gj H T m₀ mT ε z (Wt hT q w₁ z) (Wx hT q w₁ z) -
        Gj H T m₀ mT ε z (Wt hT q w₂ z) (Wx hT q w₂ z)) * Wt hT q d z +
      (Gm H T m₀ mT ε z (Wt hT q w₁ z) (Wx hT q w₁ z) -
        Gm H T m₀ mT ε z (Wt hT q w₂ z) (Wx hT q w₂ z)) * Wx hT q d z)
        ∂(rectMeasure 0 T 0 1)) =
      ((∫ z, Gj H T m₀ mT ε z (Wt hT q w₁ z) (Wx hT q w₁ z) * Wt hT q d z
          ∂(rectMeasure 0 T 0 1)) +
        ∫ z, Gm H T m₀ mT ε z (Wt hT q w₁ z) (Wx hT q w₁ z) * Wx hT q d z
          ∂(rectMeasure 0 T 0 1)) -
      ((∫ z, Gj H T m₀ mT ε z (Wt hT q w₂ z) (Wx hT q w₂ z) * Wt hT q d z
          ∂(rectMeasure 0 T 0 1)) +
        ∫ z, Gm H T m₀ mT ε z (Wt hT q w₂ z) (Wx hT q w₂ z) * Wx hT q d z
          ∂(rectMeasure 0 T 0 1)) := by
    simp only [sub_mul]
    have j1 : Integrable (fun z => Gj H T m₀ mT ε z (Wt hT q w₁ z) (Wx hT q w₁ z) * Wt hT q d z -
        Gj H T m₀ mT ε z (Wt hT q w₂ z) (Wx hT q w₂ z) * Wt hT q d z) (rectMeasure 0 T 0 1) :=
      i1.sub i3
    have j2 : Integrable (fun z => Gm H T m₀ mT ε z (Wt hT q w₁ z) (Wx hT q w₁ z) * Wx hT q d z -
        Gm H T m₀ mT ε z (Wt hT q w₂ z) (Wx hT q w₂ z) * Wx hT q d z) (rectMeasure 0 T 0 1) :=
      i2.sub i4
    rw [integral_add j1 j2, integral_sub i1 i3, integral_sub i2 i4]
    ring
  rw [← key]
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem hopen, hw₁, hw₂, Wt_sub_ae hT w₁ w₂, Wx_sub_ae hT w₁ w₂]
    with z hz h1 h2 ht hx
  show (0 : ℝ) ≤ _
  have h1' : 0 ≤ Wx hT q w₁ z + partialX T (phi0 T m₀ mT) z := h1
  have h2' : 0 ≤ Wx hT q w₂ z + partialX T (phi0 T m₀ mT) z := h2
  have ht' : Wt hT q d z = Wt hT q w₁ z - Wt hT q w₂ z := ht
  have hx' : Wx hT q d z = Wx hT q w₁ z - Wx hT q w₂ z := hx
  rw [ht', hx', Gj_eq, Gj_eq, Gm_eq, Gm_eq, max_eq_left h1', max_eq_left h2']
  have hm₁ : 0 < Wx hT q w₁ z + partialX T (phi0 T m₀ mT) z + ε := by linarith
  have hm₂ : 0 < Wx hT q w₂ z + partialX T (phi0 T m₀ mT) z + ε := by linarith
  have h := perspective_monotone_nonneg_paper hH (x := z.2) (Ioo_subset_Icc_self hz.2)
    (j₁ := -Wt hT q w₁ z - partialT T (phi0 T m₀ mT) z)
    (j₂ := -Wt hT q w₂ z - partialT T (phi0 T m₀ mT) z) hm₁ hm₂
  linarith

/-- **Ranking part** (Proposition 3.14, lines 1136-1142): for all `w₁, w₂ ∈ W`,
`⟨𝒜_g w₁ - 𝒜_g w₂, w₁ - w₂⟩ = ∫ (w₁ - w₂)(w₁ - w₂)_x = 0`. -/
theorem rankPart_apply_sub_self (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H)
    (hT : 0 < T) (hq : hg.l + 1 ≤ q) (w₁ w₂ : W hT (ENNReal.ofReal q)) :
    (rankPart hT m₀ mT (one_lt_of_growth hg hq) w₁ -
      rankPart hT m₀ mT (one_lt_of_growth hg hq) w₂) (w₁ - w₂) = 0 := by
  rw [ContinuousLinearMap.sub_apply, rankPart_apply hdata hg hT hq,
    rankPart_apply hdata hg hT hq]
  set d := w₁ - w₂ with hd
  rw [← integral_sub (integrable_rank_mul hdata hg hT hq w₁ d)
    (integrable_rank_mul hdata hg hT hq w₂ d)]
  have h2q : 2 ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal (two_le_of_growth hg hq)
  have hz : ∫ z, Wx hT q d z * Wv hT q d z ∂(rectMeasure 0 T 0 1) = 0 :=
    (RectW1p0.integral_derivSnd_mul_value_eq_zero (hab := hT)
      (hcd := (zero_lt_one : (0 : ℝ) < 1)) (q := ENNReal.ofReal q) h2q d).2
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [Wv_sub_ae hT w₁ w₂] with z hv
  have hv' : Wv hT q d z = Wv hT q w₁ z - Wv hT q w₂ z := hv
  rw [hv']
  ring

/-- Ranking part, as the inequality `≥ 0`. -/
theorem rankPart_monotone (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H)
    (hT : 0 < T) (hq : hg.l + 1 ≤ q) (w₁ w₂ : W hT (ENNReal.ofReal q)) :
    0 ≤ (rankPart hT m₀ mT (one_lt_of_growth hg hq) w₁ -
      rankPart hT m₀ mT (one_lt_of_growth hg hq) w₂) (w₁ - w₂) :=
  (rankPart_apply_sub_self hdata hg hT hq w₁ w₂).ge

/-- **Regularizing part** (Proposition 3.14, lines 1143-1151): `ε 𝒜_reg` is monotone for `ε ≥ 0`. -/
theorem regPart_monotone (hT : 0 < T) (hq : 1 < q) (hε : 0 ≤ ε)
    (w₁ w₂ : W hT (ENNReal.ofReal q)) :
    0 ≤ (regPart hT hq ε w₁ - regPart hT hq ε w₂) (w₁ - w₂) := by
  have h := RectW1p0.isMonotoneOperator_regularizer (hab := hT)
    (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq (Set.univ) (Set.mem_univ w₁) (Set.mem_univ w₂)
  simp only [regPart, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  rw [← mul_sub]
  exact mul_nonneg hε h

/-- **Proposition 3.14** (`Monotonicity theorem`, lines 1119-1153): `A_ε` is monotone on `M₀⁺`. -/
theorem regOperator_isMonotone (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    IsMonotoneOperator (admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
      (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε) := by
  intro w₁ hw₁ w₂ hw₂
  have e : regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε w₁ -
      regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε w₂ =
      (perspPart H hT m₀ mT (one_lt_of_growth hg hq) ε w₁ -
        perspPart H hT m₀ mT (one_lt_of_growth hg hq) ε w₂) +
      (rankPart hT m₀ mT (one_lt_of_growth hg hq) w₁ -
        rankPart hT m₀ mT (one_lt_of_growth hg hq) w₂) +
      (regPart hT (one_lt_of_growth hg hq) ε w₁ - regPart hT (one_lt_of_growth hg hq) ε w₂) := by
    simp only [regOperator_eq]
    abel
  rw [e, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply]
  exact add_nonneg (add_nonneg (perspPart_monotone hH hdata hg hT hq hε hw₁ hw₂)
    (rankPart_monotone hdata hg hT hq w₁ w₂)) (regPart_monotone hT _ hε.le w₁ w₂)

end Monotone

end RankingMFPChallenge.Existence
end
