/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Time
import Papers.GomesUcer2026.StrongConvex
import Papers.GomesUcer2026.StrongBridge
import AnalysisBase.BoundedVariation.HalfMollifierLimsup

/-!
# Step 2: the function `h` of Proposition `lem:hjb-limsup`

Gomes and Üçer, proof of `lem:hjb-limsup` (`main.tex` 2405-2455): `h = -υ_t^{ac} + H(·, Dυ + ℓ, μ)`
on `(0,T) × 𝕋ᵈ` (and `0` after), with `ℓ` from `upsilon-HJB-upper`. The hypotheses of
`limsup_integral_mul_halfMollify` (`mh-limsup`) for `h`:

* `memLp_negPart_hjbH`: `h⁻ ∈ L¹` (`τυ.rnDeriv ∈ L¹` and the lower growth bound of `H`);
* `memLp_posPart_hjbH`: `h⁺ ∈ L^{β'}` (`H(z,p,·)` is nonincreasing and `upsilon-HJB-upper`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section HJB

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- `h = -υ_t^{ac} + H(z, Dυ + ℓ, μ)` (`main.tex` 2405-2412). -/
def hjbH (τυ : SignedMeasure (Q d)) (ℓ gυ : Q d → E d) (μt : Q d → ℝ) (z : Q d) : ℝ :=
  -(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z + ℓ z) (Real.toNNReal (μt z))

theorem aesm_hjbH (τυ : SignedMeasure (Q d)) {ℓ gυ : Q d → E d} {μt : Q d → ℝ}
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T))
    (hℓ : AEStronglyMeasurable ℓ (cylinderMeasure d T)) (hμt : Measurable μt) :
    AEStronglyMeasurable (hjbH D τυ ℓ gυ μt) (cylinderMeasure d T) := by
  have hnn : AEStronglyMeasurable (fun z => Real.toNNReal (μt z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable hμt.aestronglyMeasurable
  exact ((SignedMeasure.measurable_rnDeriv τυ _).neg.aestronglyMeasurable).add
    (aesm_H_comp D (hg.add hℓ) hnn)

/-- **`h⁻ ∈ L¹`** (`main.tex` 2447): `h⁻ ≤ |υ_t^{ac}| + C(‖μ‖_∞^{β-1} + V)`. -/
theorem memLp_negPart_hjbH (τυ : SignedMeasure (Q d)) {ℓ gυ : Q d → E d} {μt : Q d → ℝ}
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T))
    (hℓ : AEStronglyMeasurable ℓ (cylinderMeasure d T)) (hμt : Measurable μt) {M : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) :
    MemLp (fun z => max (-(hjbH D τυ ℓ gυ μt z)) 0) 1 (cylinderMeasure d T) := by
  have hβ := D.hβ
  have hV : Integrable D.V (cylinderMeasure d T) :=
    D.potential.integrable (one_le_ofReal_bp hβ)
  have hM0 : 0 ≤ M := (hμM (0, 0)).1.trans (hμM (0, 0)).2
  set Bd : Q d → ℝ := fun z => |τυ.rnDeriv (cylinderMeasure d T) z| +
    D.C * (M ^ (β - 1) + D.V z) with hBd
  have hBdi : Integrable Bd (cylinderMeasure d T) :=
    ((τυ.integrable_rnDeriv _).abs).add (((integrable_const _).add hV).const_mul _)
  refine memLp_one_iff_integrable.2 (hBdi.mono' ?_ ?_)
  · exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aesm_hjbH D τυ hg hℓ hμt).neg
  · filter_upwards [D.growth, D.potential_one] with z hgr hV1
    have h3 := (hgr (gυ z + ℓ z) (Real.toNNReal (μt z))).2.2
    have hm : ((Real.toNNReal (μt z) : ℝ≥0) : ℝ) = μt z := Real.coe_toNNReal _ (hμM z).1
    rw [hm] at h3
    have hpow : μt z ^ (β - 1) ≤ M ^ (β - 1) :=
      Real.rpow_le_rpow (hμM z).1 (hμM z).2 (by linarith)
    have hα : 0 ≤ ‖gυ z + ℓ z‖ ^ α / D.C :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) D.hC.le
    have hCm : D.C * (μt z ^ (β - 1) + D.V z) ≤ D.C * (M ^ (β - 1) + D.V z) :=
      mul_le_mul_of_nonneg_left (by linarith) D.hC.le
    have hBd0 : 0 ≤ Bd z := by
      have h1 : 0 ≤ M ^ (β - 1) := Real.rpow_nonneg hM0 _
      have h2 : 0 ≤ D.V z := by linarith
      simp only [hBd]
      exact add_nonneg (abs_nonneg _) (mul_nonneg D.hC.le (add_nonneg h1 h2))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ hBd0
    simp only [hjbH, hBd]
    have := le_abs_self (τυ.rnDeriv (cylinderMeasure d T) z)
    linarith

/-- **`h⁺ ∈ L^{β'}`** (`main.tex` 2437): `h ≤ -υ_t^{ac} + H(Dυ + ℓ, 0)` since `H(z,p,·)` is
nonincreasing, and the latter has its positive part in `L^{β'}` by `upsilon-HJB-upper`. -/
theorem memLp_posPart_hjbH (τυ : SignedMeasure (Q d)) {ℓ gυ : Q d → E d} {μt : Q d → ℝ}
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T))
    (hℓ : AEStronglyMeasurable ℓ (cylinderMeasure d T)) (hμt : Measurable μt)
    (hμ0 : ∀ z, 0 ≤ μt z)
    (hup : MemLp (fun z => max (-(τυ.rnDeriv (cylinderMeasure d T) z) +
      D.H z (gυ z + ℓ z) 0) 0) (ENNReal.ofReal (bp β)) (cylinderMeasure d T)) :
    MemLp (fun z => max (hjbH D τυ ℓ gυ μt z) 0) (ENNReal.ofReal (bp β))
      (cylinderMeasure d T) := by
  refine hup.mono ?_ ?_
  · exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aesm_hjbH D τυ hg hℓ hμt)
  · filter_upwards [H_antitone_density D] with z hz
    have h1 := hz (gυ z + ℓ z) (Real.toNNReal (μt z)) 0 zero_le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (le_max_right _ _)]
    refine max_le_max ?_ le_rfl
    simp only [hjbH]
    linarith

end HJB

end

end Papers.GomesUcer2026
