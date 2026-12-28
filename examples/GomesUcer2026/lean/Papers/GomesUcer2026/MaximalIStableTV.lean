/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStableBounds
import Papers.GomesUcer2026.MaximalIValue2
import AnalysisBase.BoundedVariation.SignedDomination

/-!
# Total variation of the time measure of a member of `𝒮(m)`

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3080-3084): the total variation norm of
`((u_n)_t, Du_n)` is bounded uniformly in `n`. The bound on the time measure is the one the paper
cites as `ut.minus-Lbeta':mfgsolution` and `ut.plus-bound:mfgsolution`:

* `neg_le_withDensityᵥ_of_sing`: if the singular part of `τ` (with respect to `μ`) is nonnegative
  and `-τ^ac ≤ W`, then `-τ ≤ W dμ` as signed measures;
* `variation_le_of_solution`: for `(u, gr, τ)` in `𝒮(m)` the total variation of `τ` is at most
  `K |𝕋ᵈ| + ∫ u(0)⁻ + 2 ∫ C (m^{β-1} + V)`. Indeed `|τ|(Q) = τ(Q) + 2 τ⁻(Q)`, `τ(Q) = ∫ u(T) - ∫
  u(0)` (Green's formula with the test `1`), `u(T) ≤ K`, and `τ⁻ ≤ W dz`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Domination

variable {d : ℕ} {T : ℝ}

/-- A signed measure whose singular part is nonnegative and whose absolutely continuous density is
at least `-W` satisfies `-τ ≤ W dμ`. -/
theorem neg_le_withDensityᵥ_of_sing {μ : Measure (Q d)} [IsFiniteMeasure μ]
    (τ : SignedMeasure (Q d)) {W : Q d → ℝ} (hW : Integrable W μ)
    (hsing : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart μ A)
    (hac : ∀ᵐ z ∂μ, -(τ.rnDeriv μ z) ≤ W z) : -τ ≤ μ.withDensityᵥ W := by
  have hrn : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have hdec : τ.singularPart μ + μ.withDensityᵥ (τ.rnDeriv μ) = τ :=
    SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ)
  rw [VectorMeasure.le_iff]
  intro A hA
  have e : τ A = τ.singularPart μ A + ∫ z in A, τ.rnDeriv μ z ∂μ := by
    conv_lhs => rw [← hdec]
    rw [VectorMeasure.add_apply, withDensityᵥ_apply hrn hA]
  have h1 : (∫ z in A, -(τ.rnDeriv μ z) ∂μ) ≤ ∫ z in A, W z ∂μ :=
    setIntegral_mono_ae hrn.neg.integrableOn hW.integrableOn hac
  rw [integral_neg] at h1
  rw [VectorMeasure.neg_apply, withDensityᵥ_apply hW hA, e]
  have := hsing A hA
  linarith

end Domination

section Variation

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

include D

/-- The majorant `W = C (m^{β-1} + V)` of the negative part of the time derivative is
nonnegative almost everywhere and integrable. -/
theorem majorant_integrable (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) :
    Integrable (fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z)) (cylinderMeasure d T) ∧
      ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ D.C * (‖m z‖ ^ (β - 1) + D.V z) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le
  refine ⟨(((memLp_pow_of_memLp D.hβ hm).add D.potential).const_mul D.C).integrable hq1, ?_⟩
  filter_upwards [hm0, D.potential_one] with z h1 h2
  have := D.hC
  have := Real.rpow_nonneg (norm_nonneg (m z)) (β - 1)
  positivity

/-- **The total variation bound of the time measure** (`ut.minus-Lbeta':mfgsolution`,
`ut.plus-bound:mfgsolution`). -/
theorem variation_le_of_solution (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {K : ℝ} (hK : ∀ x, terminalValue D x ≤ K)
    (hBV : HasAnisotropicBV T u gr τ) (htr : HasTimeTraces T u a bT)
    (hsing : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)
    (hj : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0)
    (hterm : ∀ᵐ x ∂torusMeasure d, bT x ≤ terminalValue D x) :
    ((τ.variation univ).toReal) ≤ K * (torusMeasure d).real univ +
      (∫ x, max (-(a x)) 0 ∂torusMeasure d) +
      2 * ∫ z, D.C * (‖m z‖ ^ (β - 1) + D.V z) ∂cylinderMeasure d T := by
  set μ := cylinderMeasure d T with hμ
  set W : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hWdef
  obtain ⟨hWi, hW0⟩ := majorant_integrable D hm hm0
  have hdom : -τ ≤ μ.withDensityᵥ W := by
    refine neg_le_withDensityᵥ_of_sing τ hWi hsing ?_
    filter_upwards [neg_rnDeriv_le D hm0 hj, hm0] with z h1 h2
    have h6 : ‖m z‖ = m z := by rw [Real.norm_eq_abs, abs_of_nonneg h2]
    simp only [hWdef, h6]
    exact h1
  -- the negative Jordan part
  have hnegdef : τ.toJordanDecomposition.negPart = (-τ).toJordanDecomposition.posPart := by
    rw [SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart]
  have hnegle : τ.toJordanDecomposition.negPart univ ≤ ENNReal.ofReal (∫ z, W z ∂μ) := by
    rw [hnegdef]
    refine (posPart_le_of_le_withDensityᵥ hWi hW0 hdom univ MeasurableSet.univ).trans ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hWi hW0]
  have hnegle' : τ.toJordanDecomposition.negPart.real univ ≤ ∫ z, W z ∂μ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnegle
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hW0)] at this
  -- the total mass
  obtain ⟨a', b', htr', -, hgreen⟩ := bv_time_trace_green u gr τ hBV
  obtain ⟨hae, hbe⟩ := hasTimeTraces_unique htr htr'
  obtain ⟨-, -, hbi, hai, hg⟩ := hgreen (oneTest d)
  have hone : (∫ z, u z * (oneTest d).timeDeriv z ∂μ) = 0 := by
    simp [oneTest_timeDeriv]
  rw [hone, zero_add] at hg
  simp only [oneTest_toCylinder, mul_one] at hg
  have hai' : Integrable a' (torusMeasure d) := by simpa [oneTest_toCylinder] using hai
  have hbi' : Integrable b' (torusMeasure d) := by simpa [oneTest_toCylinder] using hbi
  have hbK : (∫ x, b' x ∂torusMeasure d) ≤ ∫ x, K ∂torusMeasure d := by
    refine integral_mono_ae hbi' (integrable_const K) ?_
    filter_upwards [hbe, hterm] with x h1 h2
    rw [← h1]; exact h2.trans (hK x)
  have haK : (-(∫ x, a' x ∂torusMeasure d)) ≤ ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
    rw [← integral_neg]
    refine integral_mono_ae hai'.neg (htr.2.2.1.neg.pos_part) ?_
    filter_upwards [hae] with x hx
    rw [← hx]; exact le_max_left _ _
  rw [integral_const] at hbK
  simp only [smul_eq_mul] at hbK
  have htot : (∫ᵛ z, (1 : ℝ) ∂•τ) = τ univ := by
    simp [VectorMeasure.integral_const]
  have hτuniv : τ univ = τ.toJordanDecomposition.posPart.real univ -
      τ.toJordanDecomposition.negPart.real univ :=
    SignedMeasure.apply_eq_posPart_real_sub_negPart_real τ MeasurableSet.univ
  have hvar : (τ.variation univ).toReal = τ.toJordanDecomposition.posPart.real univ +
      τ.toJordanDecomposition.negPart.real univ := by
    rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
      ← measureReal_def, measureReal_add_apply]
  rw [hvar]
  linarith

end Variation

end

end Papers.GomesUcer2026
