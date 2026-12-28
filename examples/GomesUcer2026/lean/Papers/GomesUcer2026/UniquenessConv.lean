/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessLimsup
import Papers.GomesUcer2026.StrongStep2Conv

/-!
# `I_n → 0` almost everywhere (`hc2-converges-ae`, `main.tex` 3640-3665)

* `tendsto_jensen_plain_ae`: `∫ H(z, Dυ*(z+v), μ(z)) K_n(v) dv → H(z, Dυ(z), μ(z))` for a.e. `z`
  (`tendsto_jensen_ae` of Step 2 without the correction `Du_T(x) - Du_T(x + v₂)`);
* `IconvF_eq`: `I_n(z) = ∫ K_n H(z, Dυ*(z+·), m(z)) + f(m(z)) - (K_n * E)(z)`;
* `tendsto_IconvF_ae`: `I_n → 0` a.e., the limit of `K_n * E` being `E = H(·, Dυ, m) + f(m)`.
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

section Conv

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- `∫ H(z, Dυ*(z+v), μ(z)) K_n(v) dv → H(z, Dυ(z), μ(z))` a.e. (`main.tex` 3650-3660). -/
theorem tendsto_jensen_plain_ae (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (μt : Q d → ℝ) :
    ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n =>
      ∫ v, Kn M P n v * D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (μt z))) atTop
      (𝓝 (D.H z (gυ z) (Real.toNNReal (μt z)))) := by
  have hα := D.hα
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  obtain ⟨Mt, hMt⟩ := M.exists_bound_t
  obtain ⟨Mx, hMx⟩ := M.bdd_x
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := ENNReal.one_le_ofReal.2 hα.le
  have hθL : MemLp (gradExtV D gυ) (ENNReal.ofReal α)
      ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d)) :=
    memLp_euclid hp1 fun i => memLp_gradExt D hT hg i
  have hleb := lebesgue_point_cylinder P.ξ_anti P.τ_anti P.ξ_pos P.τ_pos P.ξ_tendsto P.τ_tendsto
    (σ := α) hα.le hθL
  have hθae : AEStronglyMeasurable (gradExtV D gυ) (volume.prod (torusMeasure d)) :=
    aesm_euclid fun i => aesm_gradExt D hT hg.aestronglyMeasurable i
  have hθm : AEStronglyMeasurable (fun p : ℝ × E d => gradExtV D gυ (p.1, torusQuotient d p.2))
      volume := (aemeasurable_liftMap hθae.aemeasurable).aestronglyMeasurable
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hleb, ht, hC', D.continuous_HG, D.potential_one] with z hz hz1 hbd hcont hV1
  set mm : ℝ≥0 := Real.toNNReal (μt z) with hmm
  set G : E d → ℝ := fun s => D.H z s mm with hG
  have hGc : Continuous G := hcont.1.comp (continuous_id.prodMk continuous_const)
  set A : ℝ := C' * (1 + ((mm : ℝ) ^ (β - 1) + D.V z)) with hA
  have hmβ : (0 : ℝ) ≤ (mm : ℝ) ^ (β - 1) := Real.rpow_nonneg mm.2 _
  have hVz : 0 ≤ D.V z := by linarith
  have hA0 : 0 ≤ A := mul_nonneg hC'0.le (by linarith)
  have hGA : ∀ s, |G s| ≤ A * (1 + ‖s‖ ^ α) := by
    intro s
    have h1 := hbd s mm
    have hxα : 0 ≤ ‖s‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have h3 : ‖s‖ ^ α + (mm : ℝ) ^ (β - 1) + D.V z ≤
        (1 + ((mm : ℝ) ^ (β - 1) + D.V z)) * (1 + ‖s‖ ^ α) := by
      nlinarith [mul_nonneg hxα (add_nonneg hmβ hVz)]
    calc |G s| ≤ C' * (‖s‖ ^ α + (mm : ℝ) ^ (β - 1) + D.V z) := h1
      _ ≤ C' * ((1 + ((mm : ℝ) ^ (β - 1) + D.V z)) * (1 + ‖s‖ ^ α)) :=
          mul_le_mul_of_nonneg_left h3 hC'0.le
      _ = A * (1 + ‖s‖ ^ α) := by rw [hA]; ring
  have hlift : gradExtV D gυ ((cylinderSection d z).1, torusQuotient d (cylinderSection d z).2) =
      gradExtV D gυ z := by
    simp only [cylinderSection]
    rw [show torusQuotient d (torusSection d z.2) = z.2 from
      AnalysisBase.Domains.PeriodicYoung.quotient_section d z.2]
  have key := tendsto_halfMollify_halfKernel_comp P.ξ_pos P.τ_pos (σ := α) (by linarith) hθm hGc
    hA0 hGA M.supp_t M.supp_x M.nonneg_t M.nonneg_x hMt hMx M.smooth_t.continuous
    M.smooth_x.continuous M.int_t M.int_x (cylinderSection d z) (by simpa only [hlift] using hz)
  rw [hlift] at key
  have e1 : G (gradExtV D gυ z) = D.H z (gυ z) mm := by
    have : gradExtV D gυ z = gυ z := by
      ext i
      simp [gradExtV, gradExt, extendTerminal_of_mem hz1.1 hz1.2]
    simp only [hG, this]
  have e2 : ∀ n, halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
      (fun q => G (gradExtV D gυ q)) (cylinderSection d z) =
      ∫ v, Kn M P n v * D.H z (gradExtV D gυ (shiftPt d z v)) mm := by
    intro n
    unfold halfMollify
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change G (gradExtV D gυ (shiftPt d z v)) * Kn M P n v = _
    rw [mul_comm]
  rw [e1] at key
  exact key.congr e2

variable (f : ℝ≥0 → ℝ) (m : Q d → ℝ)

/-- `I_n(z) = ∫ K_n H(z, Dυ*(z+·), m(z)) + f(m(z)) - (K_n * E)(z)`, a.e. -/
theorem IconvF_eq (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hbv : HasAnisotropicBV T υ gυ τυ) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T))
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) (n : ℕ) :
    ∀ᵐ z ∂cylinderMeasure d T, IconvF D f m M P n gυ z =
      (∫ v, Kn M P n v * D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (m z))) +
        f (Real.toNNReal (m z)) -
      halfMollify (Kn M P n) (EFun D f m gυ) (cylinderSection d z) := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  have hKi : Integrable (Kn M P n) volume := hK.integrable
  filter_upwards [hamiltonian_jensen_const D M P hT hbv hg n m] with z hz
  obtain ⟨hJi, -⟩ := hz
  have hlocE : LocallyIntegrable (periodicLift (EFun D f m gυ)) volume :=
    locallyIntegrable_extendTerminal hT hA (integrable_zero _ _ _)
  have hE := integrable_halfMollify_integrand hK.continuous hK.compact hlocE (cylinderSection d z)
  have hid : ∀ v : ℝ × E d, Kn M P n v * hcFunF D f m gυ z (shiftPt d z v) =
      (Kn M P n v * D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (m z)) +
        f (Real.toNNReal (m z)) * Kn M P n v) -
      periodicLift (EFun D f m gυ) (cylinderSection d z + v) * Kn M P n v := by
    intro v
    have e1 : periodicLift (EFun D f m gυ) (cylinderSection d z + v) =
        EFun D f m gυ (shiftPt d z v) := rfl
    rw [e1]; unfold hcFunF; ring
  have hAJ : Integrable (fun v => Kn M P n v *
      D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (m z)) +
        f (Real.toNNReal (m z)) * Kn M P n v) (volume : Measure (ℝ × E d)) :=
    hJi.add (hKi.const_mul (f (Real.toNNReal (m z))))
  unfold IconvF
  simp_rw [hid]
  rw [integral_sub hAJ hE, integral_add hJi (hKi.const_mul _), integral_const_mul,
    hK.integral_one, mul_one]
  rfl

/-- **`I_n → 0` a.e.** (`hc2-converges-ae`). -/
theorem tendsto_IconvF_ae (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hbv : HasAnisotropicBV T υ gυ τυ) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T))
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) :
    ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n => IconvF D f m M P n gυ z) atTop (𝓝 0) := by
  obtain ⟨Mt, hMt⟩ := M.exists_bound_t
  obtain ⟨Mx, hMx⟩ := M.bdd_x
  have hall : ∀ᵐ z ∂cylinderMeasure d T, ∀ n, IconvF D f m M P n gυ z =
      (∫ v, Kn M P n v * D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (m z))) +
        f (Real.toNNReal (m z)) -
      halfMollify (Kn M P n) (EFun D f m gυ) (cylinderSection d z) :=
    ae_all_iff.2 fun n => IconvF_eq D f m M P hT hbv hg hA n
  have hE := tendsto_halfMollify_extend_ae hT P.ξ_anti P.τ_anti P.ξ_pos P.τ_pos P.ξ_tendsto
    P.τ_tendsto M.smooth_t M.smooth_x M.supp_t M.supp_x M.nonneg_t M.nonneg_x hMt hMx
    M.int_t M.int_x hA
  filter_upwards [hall, tendsto_jensen_plain_ae D M P hT hg m, hE] with z h1 h2 h3
  have := (h2.add_const (f (Real.toNNReal (m z)))).sub h3
  have e : D.H z (gυ z) (Real.toNNReal (m z)) + f (Real.toNNReal (m z)) -
      (D.H z (gυ z) (Real.toNNReal (m z)) + f (Real.toNNReal (m z))) = 0 := by ring
  rw [e] at this
  exact this.congr fun n => (h1 n).symm

end Conv

end

end Papers.GomesUcer2026
