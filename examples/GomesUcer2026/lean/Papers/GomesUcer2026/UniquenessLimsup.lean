/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessPointwise
import Papers.GomesUcer2026.StrongStep2HJB
import Papers.GomesUcer2026.StrongFull

/-!
# The `h`-part of `prop:hjb-limsup-no-shift` (`mh-limsup-new`, `main.tex` 3578-3604)

For `h = -υ_t^{ac} + H(·, Dυ, m) + f(m)` with a continuous `f`, `|f m| ≤ c (m^{β-1} + 1)`,
`m ∈ L^β`, `m ≥ 0`, and `υ` a `StrictTest`:

* `memLp_posPart_hInner`: `h⁺ ∈ L^{β'}` (from `upsilon-HJB-upper:stricter`, monotonicity of `H` in
  `m` and the growth of `f`);
* `memLp_negPart_hInner`: `h⁻ ∈ L¹` (BV regularity, growth of `H` and of `f`);
* `limsup_mh_no_shift`: `limsup ∫ m (K_n * h) ≤ ∫ m h`, with the integrability form of
  `limsup_integral_mul_halfMollify`.

Difference from Step 2 (`StrongStep2HJB`): `μt = m` is unbounded, so `M^{β-1}` is replaced by
`m^{β-1} ∈ L^{β'}`, and `f` is added.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Limsup

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) (f : ℝ≥0 → ℝ) (m : Q d → ℝ)

/-- `h = -υ_t^{ac} + H(·, Dυ, m) + f(m)` on `Q`. -/
def hInner (τυ : SignedMeasure (Q d)) (gυ : Q d → E d) (z : Q d) : ℝ :=
  -(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z) (Real.toNNReal (m z)) +
    f (Real.toNNReal (m z))

variable {D f m} {τυ : SignedMeasure (Q d)} {gυ : Q d → E d}

theorem aesm_hInner (hf : Continuous f) (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T)) :
    AEStronglyMeasurable (hInner D f m τυ gυ) (cylinderMeasure d T) := by
  have hnn : AEStronglyMeasurable (fun z => Real.toNNReal (m z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable hm
  exact (((SignedMeasure.measurable_rnDeriv τυ _).neg.aestronglyMeasurable).add
    (aesm_H_comp D hg hnn)).add (hf.comp_aestronglyMeasurable hnn)

/-- `|f(m)| ≤ c (m^{β-1} + 1)` a.e., in the form with `‖m‖`. -/
theorem abs_f_le_ae {c : ℝ} (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) :
    ∀ᵐ z ∂cylinderMeasure d T, |f (Real.toNNReal (m z))| ≤ c * (‖m z‖ ^ (β - 1) + 1) := by
  filter_upwards [hm0] with z hz
  have := hfc (Real.toNNReal (m z))
  rw [Real.coe_toNNReal _ hz] at this
  rwa [Real.norm_eq_abs, abs_of_nonneg hz]

/-- **`h⁺ ∈ L^{β'}`** (`main.tex` 3580). -/
theorem memLp_posPart_hInner (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1))
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {υ : Q d → ℝ}
    {aυ bυ : UnitAddTorus (Fin d) → ℝ} (hυ : StrictTest D υ gυ τυ aυ bυ) :
    MemLp (fun z => max (hInner D f m τυ gυ z) 0) (ENNReal.ofReal (bp β))
      (cylinderMeasure d T) := by
  have hG : MemLp (fun z => max (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z) 0) 0 +
      c * (‖m z‖ ^ (β - 1) + 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    hυ.hjb_upper0.add (((memLp_pow_of_memLp D.hβ hm).add (memLp_const 1)).const_mul c)
  refine hG.mono ?_ ?_
  · exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aesm_hInner hf hm.aestronglyMeasurable hυ.grad_memLp.aestronglyMeasurable)
  · filter_upwards [H_antitone_density D, abs_f_le_ae hfc hm0, hm0] with z hz hfz hz0
    have h1 := hz (gυ z) (Real.toNNReal (m z)) 0 zero_le
    have hn : 0 ≤ ‖m z‖ ^ (β - 1) := Real.rpow_nonneg (norm_nonneg _) _
    have hcm : 0 ≤ c * (‖m z‖ ^ (β - 1) + 1) := mul_nonneg hc (by linarith)
    have hmx : 0 ≤ max (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z) 0) 0 :=
      le_max_right _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (add_nonneg hmx hcm)]
    refine max_le ?_ (add_nonneg hmx hcm)
    have h2 := le_abs_self (f (Real.toNNReal (m z)))
    have h3 := le_max_left (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z) 0) 0
    simp only [hInner]
    linarith

/-- **`h⁻ ∈ L¹`** (`main.tex` 3586): `h⁻ ≤ |υ_t^{ac}| + C (m^{β-1} + V) + c (m^{β-1} + 1)`. -/
theorem memLp_negPart_hInner (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1))
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {υ : Q d → ℝ}
    {aυ bυ : UnitAddTorus (Fin d) → ℝ} (hυ : StrictTest D υ gυ τυ aυ bυ) :
    MemLp (fun z => max (-(hInner D f m τυ gυ z)) 0) 1 (cylinderMeasure d T) := by
  have hβ := D.hβ
  have hV : Integrable D.V (cylinderMeasure d T) :=
    D.potential.integrable (one_le_ofReal_bp hβ)
  have hmp : Integrable (fun z => ‖m z‖ ^ (β - 1)) (cylinderMeasure d T) :=
    (memLp_pow_of_memLp hβ hm).integrable (one_le_ofReal_bp hβ)
  set Bd : Q d → ℝ := fun z => |τυ.rnDeriv (cylinderMeasure d T) z| +
    D.C * (‖m z‖ ^ (β - 1) + D.V z) + c * (‖m z‖ ^ (β - 1) + 1) with hBd
  have hBdi : Integrable Bd (cylinderMeasure d T) :=
    (((τυ.integrable_rnDeriv _).abs).add ((hmp.add hV).const_mul _)).add
      ((hmp.add (integrable_const _)).const_mul _)
  refine memLp_one_iff_integrable.2 (hBdi.mono' ?_ ?_)
  · exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aesm_hInner hf hm.aestronglyMeasurable hυ.grad_memLp.aestronglyMeasurable).neg
  · filter_upwards [D.growth, D.potential_one, abs_f_le_ae hfc hm0, hm0] with z hgr hV1 hfz hz0
    have h3 := (hgr (gυ z) (Real.toNNReal (m z))).2.2
    have hmm : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) = ‖m z‖ := by
      rw [Real.coe_toNNReal _ hz0, Real.norm_eq_abs, abs_of_nonneg hz0]
    rw [hmm] at h3
    have hα : 0 ≤ ‖gυ z‖ ^ α / D.C := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) D.hC.le
    have hn : 0 ≤ ‖m z‖ ^ (β - 1) := Real.rpow_nonneg (norm_nonneg _) _
    have hV0 : 0 ≤ D.V z := by linarith
    have hBd0 : 0 ≤ Bd z := by
      simp only [hBd]
      have hc1 : 0 ≤ c * (‖m z‖ ^ (β - 1) + 1) := mul_nonneg hc (by linarith)
      have hc2 : 0 ≤ D.C * (‖m z‖ ^ (β - 1) + D.V z) :=
        mul_nonneg D.hC.le (by linarith)
      linarith [abs_nonneg (τυ.rnDeriv (cylinderMeasure d T) z)]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ hBd0
    simp only [hInner, hBd]
    have h4 := le_abs_self (τυ.rnDeriv (cylinderMeasure d T) z)
    have h5 := neg_abs_le (f (Real.toNNReal (m z)))
    linarith

end Limsup

end

end Papers.GomesUcer2026
