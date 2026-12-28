/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.CoerciveCriteria
import AnalysisBase.Sobolev.TorusRegularizer
import AnalysisBase.Sobolev.TorusRegularizerIsotropic
import MFG.Systems.PowerGrowthBoundary
import MFG.Weak.PowerGrowthSpace
import MFG.Weak.PowerGrowthHemicontinuous
import MFG.Spec.Weak.PowerGrowthOperator

/-!
# Value-function regularization under power growth

The density-weighted Legendre expression supplies the density coercivity; the
Sobolev regularizer is needed only for the value function. The pointwise lower
bound includes zero density and absorbs all base-point terms uniformly.

* `MFG.Weak.PowerGrowth.valueRegularizer`: the isotropic torus regularizer
  `AnalysisBase.Sobolev.Torus.regularizerIso` of the value component, pulled back to `X`.
* `MFG.Weak.PowerGrowth.coordinateValueRegularizer`: the coordinatewise torus regularizer
  `AnalysisBase.Sobolev.Torus.regularizer` of the value component, pulled back to `X`.
* `MFG.Weak.PowerGrowth.regularizedOperator`: `A + ε J`, where `J = valueRegularizer`.

`valueRegularizer` and `regularizedOperator` are defined in `MFG.Spec.Weak.PowerGrowthOperator`.
* `MFG.Weak.PowerGrowth.exists_regularized_vi_of_regularizer`: existence for `A + ε J` with any
  monotone, hemicontinuous `J` that ignores densities and controls the value energy.
* `MFG.Weak.PowerGrowth.isMonotoneOperator_regularized`, `isHemicontinuousOperator_regularized`,
  `isCoerciveOperator_regularized`: its monotonicity, hemicontinuity and (for `ε > 0`) coercivity.
* `MFG.Weak.PowerGrowth.exists_regularized_vi`: existence of a solution of the regularized
  variational inequality for each `ε > 0`.
-/

open MeasureTheory Filter Set
open MFG.Systems.PowerGrowth AnalysisBase.Monotone

namespace MFG.Weak.PowerGrowth

/-- The density-weighted Legendre expression controls the density power, including at zero. -/
theorem lagrangian_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (hpow.β + 1) / hpow.C - hpow.C * m ≤
        dotProduct (simpleFlux DpH x p m) p - m * Hfin H x p m := by
  filter_upwards [hamiltonian_supporting hmon, zero_momentum_coercivity hpow]
    with x hs hz
  intro p m hm
  rcases hm.eq_or_lt with rfl | hm
  · simp [simpleFlux, Real.zero_rpow (show hpow.β + 1 ≠ 0 by linarith [hpow.hβ])]
  · have hs' := hs p 0 m hm
    simp only [zero_sub, dotProduct_neg] at hs'
    have hs'' := mul_le_mul_of_nonneg_left hs' hm.le
    have hz' := hz m hm
    simp only [simpleFlux, hm, ite_true, smul_dotProduct, smul_eq_mul, Hfin_of_pos H x p hm]
    nlinarith

/-- Uniform absorption of the base-point terms leaves a positive density power. -/
theorem coercivity_integrand_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (hpow.β + 1) / C₁ - C₁ ≤
        (dotProduct (simpleFlux DpH x p m) p - m * Hfin H x p m) +
          Hfin H x p m + m * H x 0 1 - H x 0 1 - dotProduct (DpH x 0 1) p := by
  have hC := hpow.hC
  let B : ℝ := 2 * ((3 * (d : ℝ) + 1) * hpow.C)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨D₁, hD₁, hlin⟩ := absorb_lower_power (p := 1) (q := hpow.β + 1)
    (a := 1 / (4 * hpow.C)) (C := hpow.C + B) (by norm_num)
    (by linarith [hpow.hβ]) (by positivity) (by positivity)
  obtain ⟨D₂, hD₂, hden⟩ := absorb_lower_power (p := hpow.β) (q := hpow.β + 1)
    (a := 1 / (4 * hpow.C)) (C := hpow.C) hpow.hβ.le
    (by linarith) (by positivity) hpow.hC.le
  obtain ⟨D₃, hD₃, hmom⟩ := absorb_lower_power (p := 1) (q := hpow.α)
    (a := 1 / hpow.C) (C := 2 * (d : ℝ) * hpow.C) (by norm_num)
    hpow.hα (by positivity) (by positivity)
  let C₁ := max (2 * hpow.C) (D₁ + D₂ + D₃ + hpow.C + B)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [lagrangian_lower hmon hpow, hamiltonian_fin_lower hmon hpow,
    hamiltonian_abs hmon.toRegularityH hpow, hpow.DpH_upper] with x hlag hlow hH hDp
  intro p m hm
  have hbase : |H x 0 1| ≤ B := by
    simpa [B, Real.zero_rpow (show hpow.α ≠ 0 by linarith [hpow.hα]),
      norm_zero, Real.one_rpow, one_add_one_eq_two, mul_comm] using hH 0 1 zero_lt_one
  have hbaseD : ‖DpH x 0 1‖ ≤ 2 * hpow.C := by
    simpa [Real.zero_rpow (show hpow.α - 1 ≠ 0 by linarith [hpow.hα]),
      norm_zero, Real.one_rpow, one_add_one_eq_two, mul_comm] using hDp 0 1 zero_lt_one
  have hdot : |dotProduct (DpH x 0 1) p| ≤ 2 * (d : ℝ) * hpow.C * ‖p‖ :=
    (abs_dotProduct_le _ _).trans (by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbaseD (Nat.cast_nonneg d)) (norm_nonneg p)
      nlinarith)
  have hlin' := hlin m hm
  have hmom' := hmom ‖p‖ (norm_nonneg p)
  rw [Real.rpow_one] at hlin' hmom'
  have hden' := hden m hm
  have hmult := mul_le_mul_of_nonneg_left (abs_le.mp hbase).1 hm
  have hlag' := hlag p m hm
  have hlow' := hlow p m hm
  have hcoeff : m ^ (hpow.β + 1) / C₁ ≤ m ^ (hpow.β + 1) / (2 * hpow.C) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hm _) (by positivity) (le_max_left _ _)
  have hconstant : D₁ + D₂ + D₃ + hpow.C + B ≤ C₁ := le_max_right _ _
  have hsplit : m ^ (hpow.β + 1) / (2 * hpow.C) =
      m ^ (hpow.β + 1) / hpow.C -
        2 * (1 / (4 * hpow.C) * m ^ (hpow.β + 1)) := by ring
  have hmompow : 1 / hpow.C * ‖p‖ ^ hpow.α = ‖p‖ ^ hpow.α / hpow.C := by ring
  nlinarith [(abs_le.mp hbase).2, (abs_le.mp hdot).2]

section ValueRegularizer
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d}

/-- Only the value components enter the regularizer pairing. -/
theorem valueRegularizer_apply (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRegularizer hpow w z =
      AnalysisBase.Sobolev.Torus.regularizerIso (gammaBar_gt_one hpow.hα hpow.hβ) w.2 z.2 := rfl

/-- The value-function regularizer is monotone on the admissible product set. -/
theorem isMonotoneOperator_valueRegularizer (hpow : HypothesisPowerGrowth H DpH) :
    IsMonotoneOperator (K hpow) (valueRegularizer hpow) := by
  let T : X hpow →L[ℝ]
      AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hpow.α hpow.β)) :=
    ContinuousLinearMap.snd ℝ _ _
  have h := (AnalysisBase.Sobolev.Torus.isMonotoneOperator_regularizerIso
    (gammaBar_gt_one hpow.hα hpow.hβ) univ).pullback T
  exact h.mono (show K hpow ⊆ T ⁻¹' univ from by simp)

/-- The value-function regularizer is hemicontinuous on the admissible product set. -/
theorem isHemicontinuousOperator_valueRegularizer (hpow : HypothesisPowerGrowth H DpH) :
    IsHemicontinuousOperator (K hpow) (valueRegularizer hpow) := by
  let T : X hpow →L[ℝ]
      AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hpow.α hpow.β)) :=
    ContinuousLinearMap.snd ℝ _ _
  have h := (AnalysisBase.Sobolev.Torus.isHemicontinuousOperator_regularizerIso
    (gammaBar_gt_one hpow.hα hpow.hβ) univ).pullback T
  exact h.mono (show K hpow ⊆ T ⁻¹' univ from by simp)

/-- The regularizer energy controls the full value-function Sobolev norm. -/
theorem norm_snd_rpow_le_valueRegularizer_self (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) :
    ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ valueRegularizer hpow w w :=
  AnalysisBase.Sobolev.Torus.norm_rpow_le_regularizerIso_self
    (gammaBar_gt_one hpow.hα hpow.hβ) w.2

/-- A zero value function gives the zero regularizer, regardless of its density. -/
theorem valueRegularizer_eq_zero_of_snd_eq_zero (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w.2 = 0) : valueRegularizer hpow w = 0 := by
  simp [valueRegularizer, hw,
    AnalysisBase.Sobolev.Torus.regularizerIso_zero (gammaBar_gt_one hpow.hα hpow.hβ)]

/-- Subtraction of a base point with zero value function leaves the full regularizer energy. -/
theorem valueRegularizer_sub_base (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) {w₀ : X hpow} (hw₀ : w₀.2 = 0) :
    (valueRegularizer hpow w - valueRegularizer hpow w₀) (w - w₀) =
      valueRegularizer hpow w w := by
  simp only [valueRegularizer_eq_zero_of_snd_eq_zero hpow hw₀, sub_zero]
  simp [valueRegularizer_apply, hw₀]

/-- The value-function regularizer annihilates every pure density direction. -/
theorem valueRegularizer_apply_density (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d)) :
    valueRegularizer hpow w (η, 0) = 0 := by
  simp [valueRegularizer_apply]

/-- The value-function regularizer is nonnegative on the diagonal. -/
theorem valueRegularizer_self_nonneg (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    0 ≤ valueRegularizer hpow w w :=
  (Real.rpow_nonneg (norm_nonneg _) _).trans (norm_snd_rpow_le_valueRegularizer_self hpow w)

end ValueRegularizer

section CoordinateValueRegularizer
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d}

/-- The coordinatewise torus regularizer vanishes at the origin. -/
private theorem torus_regularizer_zero {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    AnalysisBase.Sobolev.Torus.regularizer (d := d) hp
      (0 : AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal p)) = 0 := by
  ext v
  rw [AnalysisBase.Sobolev.Torus.regularizer_apply]
  have hv : ∀ᵐ x ∂AnalysisBase.Domains.torusMeasure d,
      AnalysisBase.Sobolev.Torus.value
        (0 : AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal p)) x = 0 := by
    rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have h1 : (∫ x, |AnalysisBase.Sobolev.Torus.value
      (0 : AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal p)) x| ^ (p - 2) *
      AnalysisBase.Sobolev.Torus.value
        (0 : AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal p)) x *
      AnalysisBase.Sobolev.Torus.value v x ∂AnalysisBase.Domains.torusMeasure d) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv] with x hx
    simp
  rw [h1]
  simp

/-- The coordinatewise torus regularizer pulled back by the value-function projection. -/
noncomputable def coordinateValueRegularizer (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) : StrongDual ℝ (X hpow) :=
  (AnalysisBase.Sobolev.Torus.regularizer (gammaBar_gt_one hpow.hα hpow.hβ) w.2).comp
    (ContinuousLinearMap.snd ℝ _ _)

/-- Only the value components enter the coordinatewise regularizer pairing. -/
theorem coordinateValueRegularizer_apply (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    coordinateValueRegularizer hpow w z =
      AnalysisBase.Sobolev.Torus.regularizer (gammaBar_gt_one hpow.hα hpow.hβ) w.2 z.2 := rfl

/-- The coordinatewise value-function regularizer is monotone on the admissible set. -/
theorem isMonotoneOperator_coordinateValueRegularizer (hpow : HypothesisPowerGrowth H DpH) :
    IsMonotoneOperator (K hpow) (coordinateValueRegularizer hpow) := by
  let T : X hpow →L[ℝ]
      AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hpow.α hpow.β)) :=
    ContinuousLinearMap.snd ℝ _ _
  have h := (AnalysisBase.Sobolev.Torus.isMonotoneOperator_regularizer
    (gammaBar_gt_one hpow.hα hpow.hβ) univ).pullback T
  exact h.mono (show K hpow ⊆ T ⁻¹' univ from by simp)

/-- The coordinatewise value-function regularizer is hemicontinuous on the admissible set. -/
theorem isHemicontinuousOperator_coordinateValueRegularizer
    (hpow : HypothesisPowerGrowth H DpH) :
    IsHemicontinuousOperator (K hpow) (coordinateValueRegularizer hpow) := by
  let T : X hpow →L[ℝ]
      AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hpow.α hpow.β)) :=
    ContinuousLinearMap.snd ℝ _ _
  have h := (AnalysisBase.Sobolev.Torus.isHemicontinuousOperator_regularizer
    (gammaBar_gt_one hpow.hα hpow.hβ) univ).pullback T
  exact h.mono (show K hpow ⊆ T ⁻¹' univ from by simp)

/-- The coordinatewise regularizer energy controls the full value-function Sobolev norm. -/
theorem norm_snd_rpow_le_coordinateValueRegularizer_self (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) :
    ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ coordinateValueRegularizer hpow w w :=
  AnalysisBase.Sobolev.Torus.norm_rpow_le_regularizer_self
    (gammaBar_gt_one hpow.hα hpow.hβ) w.2

/-- The coordinatewise regularizer annihilates every pure density direction. -/
theorem coordinateValueRegularizer_apply_density (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow)
    (η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d)) :
    coordinateValueRegularizer hpow w (η, 0) = 0 := by
  simp [coordinateValueRegularizer_apply]

/-- The coordinatewise regularizer is nonnegative on the diagonal. -/
theorem coordinateValueRegularizer_self_nonneg (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) : 0 ≤ coordinateValueRegularizer hpow w w :=
  (Real.rpow_nonneg (norm_nonneg _) _).trans
    (norm_snd_rpow_le_coordinateValueRegularizer_self hpow w)

/-- A zero value function gives the zero coordinatewise regularizer, whatever its density. -/
theorem coordinateValueRegularizer_eq_zero_of_snd_eq_zero (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w.2 = 0) : coordinateValueRegularizer hpow w = 0 := by
  simp [coordinateValueRegularizer, hw, torus_regularizer_zero]

end CoordinateValueRegularizer

section RegularizedOperator
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

/-- The unregularized difference pairing controls the density norm at the reference pair. -/
theorem A_sub_base_lower (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    let w₀ : X hpow :=
      (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w ∈ K hpow,
      ‖w.1‖ ^ betaBar hpow.β / C₁ - C₁ ≤
        (A hmon hpow hV w - A hmon hpow hV w₀) (w - w₀) := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  obtain ⟨C₁, hC₁, hpoint⟩ := coercivity_integrand_lower hmon hpow
  refine ⟨C₁, hC₁, ?_⟩
  intro w hw
  obtain ⟨hf, heq⟩ := A_sub_base hmon hpow hV hw
  rw [heq]
  have hlow : Integrable (fun x => densityRep hpow w x ^ betaBar hpow.β / C₁ - C₁)
      (cubeMeasure d) :=
    ((integrable_densityRep_rpow hpow hw).div_const C₁).sub (integrable_const C₁)
  calc
    ‖w.1‖ ^ betaBar hpow.β / C₁ - C₁ =
        ∫ x, densityRep hpow w x ^ betaBar hpow.β / C₁ - C₁ ∂cubeMeasure d := by
      rw [integral_sub ((integrable_densityRep_rpow hpow hw).div_const C₁)
        (integrable_const C₁), integral_div, integral_densityRep_rpow hpow hw]
      rw [integral_const, Measure.real, cubeMeasure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ _ := integral_mono_ae hlow hf (by
      filter_upwards [hpoint, densityRep_nonneg hpow hw] with x hx hmx
      exact hx (gradientRep hpow w x) (densityRep hpow w x) hmx)

/-- Nonnegative value-function regularization preserves monotonicity. -/
theorem isMonotoneOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMonotoneOperator (K hpow) (regularizedOperator hmon hpow hV ε) :=
  (isMonotoneOperator_A hmon hpow hV).add
    ((isMonotoneOperator_valueRegularizer hpow).smul hε)

/-- Value-function regularization preserves hemicontinuity for every real parameter. -/
theorem isHemicontinuousOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) (ε : ℝ) :
    IsHemicontinuousOperator (K hpow) (regularizedOperator hmon hpow hV ε) :=
  (isHemicontinuousOperator_A hmon hpow hV).add
    ((isHemicontinuousOperator_valueRegularizer hpow).smul ε)

/-- The difference pairing of `A + ε J` controls both component energies, for any `J` that
ignores densities, vanishes at density-only base points and controls the value energy. -/
theorem regularizedOperator_lower_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)}
    (hJ0 : ∀ (w : X hpow)
      (η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d)),
      J w (η, 0) = 0)
    (hJbase : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β))
      (AnalysisBase.Domains.torusMeasure d), J (η, 0) = 0)
    (hJcoer : ∀ w ∈ K hpow, ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ J w w) :
    let w₀ : X hpow :=
      (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
      ‖w.1‖ ^ betaBar hpow.β / C₁ + ε * ‖w.2‖ ^ gammaBar hpow.α hpow.β - C₁ ≤
        ((A hmon hpow hV + ε • J) w - (A hmon hpow hV + ε • J) w₀) (w - w₀) := by
  let w₀ : X hpow :=
    (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d) 1, 0)
  obtain ⟨C₁, hC₁, hbound⟩ := A_sub_base_lower hmon hpow hV
  refine ⟨C₁, hC₁, ?_⟩
  intro ε hε w hw
  have hreg := mul_le_mul_of_nonneg_left (hJcoer w hw) hε
  have h0 : J w w₀ = 0 := hJ0 w _
  have hb : J w₀ = 0 := hJbase _
  have h1 : J w (w - w₀) = J w w := by rw [map_sub, h0, sub_zero]
  have hpair :
      ((A hmon hpow hV + ε • J) w - (A hmon hpow hV + ε • J) w₀) (w - w₀) =
      (A hmon hpow hV w - A hmon hpow hV w₀) (w - w₀) + ε * J w w := by
    change (A hmon hpow hV w (w - w₀) + ε * J w (w - w₀)) -
      (A hmon hpow hV w₀ (w - w₀) + ε * J w₀ (w - w₀)) =
      (A hmon hpow hV w (w - w₀) - A hmon hpow hV w₀ (w - w₀)) + ε * J w w
    rw [hb, h1]
    simp only [zero_apply]
    ring
  rw [hpair]
  linarith [hbound w hw]

/-- The regularized difference pairing controls both component energies.
The constant is independent of the nonnegative regularization parameter. -/
theorem regularizedOperator_lower (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    let w₀ : X hpow :=
      (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
      ‖w.1‖ ^ betaBar hpow.β / C₁ + ε * ‖w.2‖ ^ gammaBar hpow.α hpow.β - C₁ ≤
        (regularizedOperator hmon hpow hV ε w -
          regularizedOperator hmon hpow hV ε w₀) (w - w₀) := by
  intro w₀
  exact regularizedOperator_lower_of_regularizer hmon hpow hV
    (J := valueRegularizer hpow) (valueRegularizer_apply_density hpow)
    (fun η => valueRegularizer_eq_zero_of_snd_eq_zero hpow (w := (η, 0)) rfl)
    (fun w _ => norm_snd_rpow_le_valueRegularizer_self hpow w)

/-- Existence for `A + ε J` with a general monotone hemicontinuous regularizer `J` that ignores
densities and controls the value energy. -/
theorem exists_regularized_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)}
    (hJmono : IsMonotoneOperator (K hpow) J)
    (hJhemi : IsHemicontinuousOperator (K hpow) J)
    (hJ0 : ∀ (w : X hpow)
      (η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d)),
      J w (η, 0) = 0)
    (hJbase : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β))
      (AnalysisBase.Domains.torusMeasure d), J (η, 0) = 0)
    (hJcoer : ∀ w ∈ K hpow, ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ J w w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ K hpow, ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w) := by
  obtain ⟨C₁, hC₁, hbound⟩ :=
    regularizedOperator_lower_of_regularizer hmon hpow hV hJ0 hJbase hJcoer
  have hcoer : IsCoerciveOperator (K hpow) (A hmon hpow hV + ε • J) := by
    apply isCoerciveOperator_of_product_power_lower_bound (C := C₁)
      (basePoint_mem_K hpow) (betaBar_gt_one hpow.hβ)
      (gammaBar_gt_one hpow.hα hpow.hβ) (one_div_pos.mpr hC₁) hε
    intro w hw
    simpa only [one_div_mul_eq_div] using hbound ε hε.le w hw
  exact exists_strong_vi (reflexive_X hpow) (convex_K hpow) (isClosed_K hpow)
    ((isMonotoneOperator_A hmon hpow hV).add (hJmono.smul hε.le)) hcoer
    ((isHemicontinuousOperator_A hmon hpow hV).add (hJhemi.smul ε))

/-- Reciprocal positive integers give a sequence of solutions for a general regularizer `J`. -/
theorem exists_regularized_vi_sequence_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)}
    (hJmono : IsMonotoneOperator (K hpow) J)
    (hJhemi : IsHemicontinuousOperator (K hpow) J)
    (hJ0 : ∀ (w : X hpow)
      (η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d)),
      J w (η, 0) = 0)
    (hJbase : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β))
      (AnalysisBase.Domains.torusMeasure d), J (η, 0) = 0)
    (hJcoer : ∀ w ∈ K hpow, ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ J w w) :
    ∃ w : ℕ → X hpow, ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
      0 ≤ (A hmon hpow hV + (1 / ((n : ℝ) + 1)) • J) (w n) (v - w n) := by
  have hex (n : ℕ) := exists_regularized_vi_of_regularizer hmon hpow hV hJmono hJhemi hJ0
    hJbase hJcoer (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose w hw hvi using hex
  exact ⟨w, fun n => ⟨hw n, hvi n⟩⟩

/-- The coordinatewise regularized variational inequality has a solution for every positive
parameter. -/
theorem exists_coordinate_regularized_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ K hpow, ∀ v ∈ K hpow,
      0 ≤ (A hmon hpow hV + ε • coordinateValueRegularizer hpow) w (v - w) :=
  exists_regularized_vi_of_regularizer hmon hpow hV
    (isMonotoneOperator_coordinateValueRegularizer hpow)
    (isHemicontinuousOperator_coordinateValueRegularizer hpow)
    (coordinateValueRegularizer_apply_density hpow)
    (fun _ => coordinateValueRegularizer_eq_zero_of_snd_eq_zero hpow rfl)
    (fun w _ => norm_snd_rpow_le_coordinateValueRegularizer_self hpow w) hε

/-- Every positive value-function regularization is coercive on the admissible set. -/
theorem isCoerciveOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 < ε) :
    IsCoerciveOperator (K hpow) (regularizedOperator hmon hpow hV ε) := by
  obtain ⟨C₁, hC₁, hbound⟩ := regularizedOperator_lower hmon hpow hV
  apply isCoerciveOperator_of_product_power_lower_bound (C := C₁)
    (basePoint_mem_K hpow) (betaBar_gt_one hpow.hβ)
    (gammaBar_gt_one hpow.hα hpow.hβ) (one_div_pos.mpr hC₁) hε
  intro w hw
  simpa only [one_div_mul_eq_div] using hbound ε hε.le w hw

/-- The paper's value-only regularized variational inequality has a solution for every
positive parameter. -/
theorem exists_regularized_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ K hpow, ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV ε w (v - w) := by
  exact exists_regularized_vi_of_regularizer hmon hpow hV
    (isMonotoneOperator_valueRegularizer hpow) (isHemicontinuousOperator_valueRegularizer hpow)
    (valueRegularizer_apply_density hpow)
    (fun _ => valueRegularizer_eq_zero_of_snd_eq_zero hpow rfl)
    (fun w _ => norm_snd_rpow_le_valueRegularizer_self hpow w) hε

/-- Choosing a solution at each reciprocal positive integer gives the sequence used in
the vanishing-regularization argument. -/
theorem exists_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w : ℕ → X hpow, ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n) := by
  have hex (n : ℕ) := exists_regularized_vi hmon hpow hV
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose w hw hvi using hex
  exact ⟨w, fun n => ⟨hw n, hvi n⟩⟩

end RegularizedOperator

end MFG.Weak.PowerGrowth
