/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessTerminal
import Papers.GomesUcer2026.StrongStep2Jensen

/-!
# Uniqueness of the density: Jensen's inequality for the new sequence `υ_n`

Gomes and Üçer, `main.tex` 3405-3412 and 3448-3452 (`Dupsilon_n.formula-new`,
`hjb-upsilon_n.cxty.upper-bound-new`). For `υ_n = υ_{ξ_n,τ_n} - δ_n` (`constTest`) the gradient is
exactly the half mollification of `Dυ*` (there is no correction term `Du_T(x) - Du_T(x + v₂)`, in
contrast with `jensenPt` of Step 2), so Jensen's inequality for the convex `H(z,·,μ(z))` reads

`H(z, Dυ_n(z), μ(z)) ≤ ∫ H(z, Dυ*(z + v), μ(z)) K_n(v) dv`.

* `testGradient_constTest_eq_integral`: `Dυ_n(z) = ∫ Dυ*(z + v) K_n(v) dv` for `t > 0`;
* `hamiltonian_jensen_const`: the Jensen inequality, for any function `μ` (no boundedness: in the
  application `μ = m ∈ L^β`).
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

section Jensen

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}

theorem aesm_plainPt (hT : 0 < T) (hg : AEStronglyMeasurable gυ (cylinderMeasure d T))
    (z : Q d) :
    AEStronglyMeasurable (fun v : ℝ × E d => gradExtV D gυ (shiftPt d z v))
      (volume : Measure (ℝ × E d)) :=
  aesm_euclid fun i =>
    (aemeasurable_comp_shiftPt (aesm_gradExt D hT hg i).aemeasurable z).aestronglyMeasurable

/-- The coordinates of `K • Dυ*(z + ·)` are integrable. -/
theorem integrable_Kn_mul_plainPt (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) {K : ℝ × E d → ℝ}
    (hK : IsHalfKernel T K) (z : Q d) (i : Fin d) :
    Integrable (fun v => K v * gradExtV D gυ (shiftPt d z v) i) (volume : Measure (ℝ × E d)) := by
  have h1 := integrable_halfMollify_integrand hK.continuous hK.compact
    (locallyIntegrable_gradExt D hT hg i) (cylinderSection d z)
  refine h1.congr (Eventually.of_forall fun v => ?_)
  simp only [gradExtV, periodicLift, shiftPt, cylinderSection, Prod.fst_add, Prod.snd_add]
  ring

theorem integrable_Kn_smul_plainPt (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) {K : ℝ × E d → ℝ}
    (hK : IsHalfKernel T K) (z : Q d) :
    Integrable (fun v => K v • gradExtV D gυ (shiftPt d z v)) (volume : Measure (ℝ × E d)) :=
  integrable_euclid (fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact hK.continuous.aestronglyMeasurable.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        (aesm_plainPt D hT hg.aestronglyMeasurable z)))
    (fun i => by simpa [smul_eq_mul] using integrable_Kn_mul_plainPt D hT hg hK z i)

/-- **`Dupsilon_n.formula-new` as a vector identity** (`main.tex` 3405-3408): for `t > 0`,
`Dυ_n(z) = ∫ Dυ*(z + v) K_n(v) dv`. -/
theorem testGradient_constTest_eq_integral (M : Mollifiers d) (P : Step2Params d T τυ)
    (hT : 0 < T) (hbv : HasAnisotropicBV T υ gυ τυ)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (n : ℕ) (q : Q d) (hq : 0 < q.1) :
    testGradient (constTest D M P hT hbv.2.1 n) q =
      ∫ v, Kn M P n v • gradExtV D gυ (shiftPt d q v) := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  ext i
  rw [testGradient_constTest_apply D M P hT hbv n i q hq]
  have hint := integrable_Kn_smul_plainPt D hT hg hK q
  have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint
  have hi : (∫ v, Kn M P n v • gradExtV D gυ (shiftPt d q v)) i =
      ∫ v, Kn M P n v * gradExtV D gυ (shiftPt d q v) i := by
    have := hproj.symm
    simpa [smul_eq_mul] using this
  rw [hi]
  unfold halfMollify
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Kn, gradExtV, periodicLift, shiftPt, cylinderSection, Prod.fst_add, Prod.snd_add]
  ring

/-- **Jensen's inequality for `H`** (`hjb-upsilon_n.cxty.upper-bound-new`, `main.tex` 3448-3452):
for a.e. `z ∈ Q` and any `μ`,
`H(z, Dυ_n(z), μ(z)) ≤ ∫ H(z, Dυ*(z+v), μ(z)) K_n(v) dv`, the right-hand integrand being
integrable. -/
theorem hamiltonian_jensen_const (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hbv : HasAnisotropicBV T υ gυ τυ) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T))
    (n : ℕ) (μt : Q d → ℝ) :
    ∀ᵐ z ∂cylinderMeasure d T,
      Integrable (fun v => Kn M P n v *
        D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (μt z)))
        (volume : Measure (ℝ × E d)) ∧
      D.H z (testGradient (constTest D M P hT hbv.2.1 n) z) (Real.toNNReal (μt z)) ≤
        ∫ v, Kn M P n v * D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (μt z)) := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht, D.continuous_HG, H_convexOn D, hC'] with z hz hcont hconv hbd
  set mm : ℝ≥0 := Real.toNNReal (μt z) with hmm
  have hΦc : Continuous (fun p : E d => D.H z p mm) :=
    hcont.1.comp (continuous_id.prodMk continuous_const)
  have hgm := aesm_plainPt D hT hg.aestronglyMeasurable z
  have hgi := integrable_Kn_smul_plainPt D hT hg hK z
  have hdom : Integrable (fun v : ℝ × E d => Kn M P n v * (C' * (‖gradExtV D gυ (shiftPt d z v)‖ ^ α
      + (mm : ℝ) ^ (β - 1) + D.V z))) (volume : Measure (ℝ × E d)) := by
    have h1 := integrable_halfMollify_integrand hK.continuous hK.compact
      (locallyIntegrable_norm_rpow_gradExtV D hT hg) (cylinderSection d z)
    have h2 : Integrable (fun v : ℝ × E d => Kn M P n v * (C' * ((mm : ℝ) ^ (β - 1) + D.V z)))
        volume := hK.integrable.mul_const _
    have h3 := (h1.const_mul C').add h2
    refine h3.congr (Eventually.of_forall fun v => ?_)
    simp only [periodicLift, shiftPt, cylinderSection, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  have hΦi : Integrable (fun v => Kn M P n v * D.H z (gradExtV D gυ (shiftPt d z v)) mm)
      (volume : Measure (ℝ × E d)) := by
    refine hdom.mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact hK.continuous.aestronglyMeasurable.mul (hΦc.comp_aestronglyMeasurable hgm)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg v)]
      exact mul_le_mul_of_nonneg_left (hbd _ mm) (hK.nonneg v)
  have := jensen_weighted (hconv mm) hΦc hK.nonneg hK.continuous.measurable hK.integral_one
    hK.integrable hgm hgi hΦi
  exact ⟨hΦi, by rwa [← testGradient_constTest_eq_integral D M P hT hbv hg n z hz.1] at this⟩

end Jensen

end

end Papers.GomesUcer2026
