/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.Weak.PowerGrowthOperator

/-!
# The mean-field game operator under power growth

The operator `MFG.Weak.PowerGrowth.A`, defined in `MFG.Spec.Weak.PowerGrowthOperator` from the
continuous pairings of `MFG.Weak.PowerGrowthPairing`, is a genuine continuous linear functional at
each point. Its value outside the nonnegative cone is zero.

* `MFG.Weak.PowerGrowth.A_apply`: on `K`, `A w z` is the single cube integral
  `∫ (-u - Hfin(x, Du, m) + V) η + simpleFlux(x, Du, m) ⬝ Dζ + (m - 1) ζ`, where `(m, u, Du)` are
  the representatives of `w` and `(η, ζ, Dζ)` those of `z`.
* `MFG.Weak.PowerGrowth.isMonotoneOperator_A`: `A` is monotone on `K`; the two value-density cross
  terms cancel pointwise, and the rest is the closed-half-space Lasry–Lions inequality.
-/

open MeasureTheory Filter Set
open scoped BigOperators ENNReal
open MFG.Systems.PowerGrowth AnalysisBase.Domains

namespace MFG.Weak.PowerGrowth

noncomputable section

private instance cubeMeasure_finite_operator (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- On the admissible set the operator is the prescribed single cube integral. -/
theorem A_apply {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    A hmon hpow hV w z = ∫ x, (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x +
      dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x) +
      (densityRep hpow w x - 1) * valueRep hpow z x ∂cubeMeasure d := by
  simp only [A, dite_eq_left hw]
  exact (exists_operator_functional hmon hpow hV hw).choose_spec z

/-- Off the nonnegative cone the total operator is zero. -/
theorem A_of_not_mem {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∉ K hpow) : A hmon hpow hV w = 0 := by
  simp [A, hw]

/-- At density one and zero value function, the difference pairing cancels `u` and `V`.
The resulting coercivity integrand is integrable. -/
theorem A_sub_base {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    let w₀ : X hpow := (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
    let f : Field d := fun x =>
      (dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow w x) -
        densityRep hpow w x * Hfin H x (gradientRep hpow w x) (densityRep hpow w x)) +
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) +
        densityRep hpow w x * H x 0 1 - H x 0 1 -
        dotProduct (DpH x 0 1) (gradientRep hpow w x)
    Integrable f (cubeMeasure d) ∧
      (A hmon hpow hV w - A hmon hpow hV w₀) (w - w₀) =
        ∫ x, f x ∂cubeMeasure d := by
  let w₀ : X hpow := (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
  let f : Field d := fun x =>
    (dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow w x) -
      densityRep hpow w x * Hfin H x (gradientRep hpow w x) (densityRep hpow w x)) +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) +
      densityRep hpow w x * H x 0 1 - H x 0 1 -
      dotProduct (DpH x 0 1) (gradientRep hpow w x)
  let g : X hpow → Field d := fun v x =>
    (-valueRep hpow v x - Hfin H x (gradientRep hpow v x) (densityRep hpow v x) + V x) *
      densityRep hpow (w - w₀) x +
    dotProduct (simpleFlux DpH x (gradientRep hpow v x) (densityRep hpow v x))
      (gradientRep hpow (w - w₀) x) +
    (densityRep hpow v x - 1) * valueRep hpow (w - w₀) x
  have hw₀ : w₀ ∈ K hpow := basePoint_mem_K hpow
  have hg := (integrable_operator_integrand hmon hpow hV hw (w - w₀)).sub
    (integrable_operator_integrand hmon hpow hV hw₀ (w - w₀))
  have heq : (fun x => g w x - g w₀ x) =ᵐ[cubeMeasure d] f := by
    filter_upwards [densityRep_sub hpow w w₀, valueRep_sub hpow w w₀,
      gradientRep_sub hpow w w₀, densityRep_basePoint hpow,
      valueRep_basePoint hpow, gradientRep_basePoint hpow] with x hm hu hp hm₀ hu₀ hp₀
    change densityRep hpow w₀ x = 1 at hm₀
    change valueRep hpow w₀ x = 0 at hu₀
    change gradientRep hpow w₀ x = 0 at hp₀
    dsimp only [g, f]
    rw [hm, hu, hp, hm₀, hu₀, hp₀]
    simp only [sub_zero, Hfin_of_pos H x 0 zero_lt_one, simpleFlux, zero_lt_one,
      ite_true, one_smul, sub_self, zero_mul, add_zero, neg_zero, zero_sub]
    ring
  refine ⟨hg.congr heq, ?_⟩
  change A hmon hpow hV w (w - w₀) - A hmon hpow hV w₀ (w - w₀) = _
  rw [A_apply hmon hpow hV hw, A_apply hmon hpow hV hw₀,
    ← integral_sub (integrable_operator_integrand hmon hpow hV hw (w - w₀))
      (integrable_operator_integrand hmon hpow hV hw₀ (w - w₀))]
  exact integral_congr_ae heq

end

/-- The operator's difference pairing is nonnegative at almost every spatial point. -/
theorem operator_integrand_difference_nonneg {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (m₁ m₂ u₁ u₂ V : ℝ) (p₁ p₂ : Point d),
      0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ ((-u₁ - Hfin H x p₁ m₁ + V) * (m₁ - m₂) +
        dotProduct (simpleFlux DpH x p₁ m₁) (p₁ - p₂) + (m₁ - 1) * (u₁ - u₂)) -
        ((-u₂ - Hfin H x p₂ m₂ + V) * (m₁ - m₂) +
        dotProduct (simpleFlux DpH x p₂ m₂) (p₁ - p₂) + (m₂ - 1) * (u₁ - u₂)) := by
  filter_upwards [monotone_boundary hmon hpow] with x hx
  intro m₁ m₂ u₁ u₂ V p₁ p₂ hm₁ hm₂
  have h := hx p₁ m₁ p₂ m₂ hm₁ hm₂
  rw [sub_dotProduct] at h
  nlinarith

/-- The mean-field game operator is monotone on nonnegative densities. -/
theorem isMonotoneOperator_A {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    AnalysisBase.Monotone.IsMonotoneOperator (K hpow) (A hmon hpow hV) := by
  intro w₁ hw₁ w₂ hw₂
  change 0 ≤ A hmon hpow hV w₁ (w₁ - w₂) - A hmon hpow hV w₂ (w₁ - w₂)
  rw [A_apply hmon hpow hV hw₁, A_apply hmon hpow hV hw₂,
    ← integral_sub (integrable_operator_integrand hmon hpow hV hw₁ (w₁ - w₂))
      (integrable_operator_integrand hmon hpow hV hw₂ (w₁ - w₂))]
  apply integral_nonneg_of_ae
  filter_upwards [operator_integrand_difference_nonneg hmon hpow,
    densityRep_nonneg hpow hw₁, densityRep_nonneg hpow hw₂,
    densityRep_sub hpow w₁ w₂, valueRep_sub hpow w₁ w₂,
    gradientRep_sub hpow w₁ w₂] with x hx hm₁ hm₂ hdm hdu hdp
  simpa only [hdm, hdu, hdp, Pi.zero_apply] using hx
    (densityRep hpow w₁ x) (densityRep hpow w₂ x)
    (valueRep hpow w₁ x) (valueRep hpow w₂ x) (V x)
    (gradientRep hpow w₁ x) (gradientRep hpow w₂ x) hm₁ hm₂

end MFG.Weak.PowerGrowth
