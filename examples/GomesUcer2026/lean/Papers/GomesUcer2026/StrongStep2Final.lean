/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Conv2
import Papers.GomesUcer2026.StrongStep2Assembly
import Papers.GomesUcer2026.RegExistWeak

/-!
# Step 2: the `hjb` field of `Step2Approx` (Proposition `lem:hjb-limsup`)

Gomes and Üçer, proof of `lem:hjb-limsup` (`main.tex` 2393-2570): the pieces of the proof assemble
to `limsup ∫ m(-(υ_n)_t + H(Dυ_n, μ)) ≤ ∫ m(-υ_t^{ac} + H(Dυ, μ))`, in the form of the field
`Step2Approx.hjb`.

* `exists_bounded_ell`: `ℓ` of `upsilon-HJB-upper`, replaced by a bounded Borel representative;
* `integrable_m_mul_IconvB`, `integrable_m_mul_Iconv`, `integrable_m_mul_halfMollify_hExt`: the
  integrability bookkeeping of the two sides of `upsilon_n.hjb.bounded.by.two-terms`;
* `integral_stepA_le`: `∫ m(-(υ_n)_t + H(Dυ_n, μ)) ≤ ∫ m (K_n * h) + ∫ m I_n`.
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

section Final

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

variable {m : Q d → ℝ} {υ : Q d → ℝ} {gυ ℓ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ} {μt : Q d → ℝ}

/-- **`ℓ` of `upsilon-HJB-upper`, bounded everywhere**: the `ℓ ∈ L^∞` of the definition of
`AdmissibleBV` is replaced by an everywhere bounded a.e. strongly measurable representative
(this changes `h` only on a null set). -/
theorem exists_bounded_ell (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    ∃ (ℓ : Q d → E d) (L : ℝ), AEStronglyMeasurable ℓ (cylinderMeasure d T) ∧ 0 ≤ L ∧
      (∀ z, ‖ℓ z‖ ≤ L) ∧
      MemLp (fun z => max (-(τυ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gυ z + ℓ z) 0) 0) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  obtain ⟨ℓ₀, hℓ₀, hup⟩ := hυ.hjb_upper
  obtain ⟨L₀, hL₀'⟩ := exists_ae_bound_of_memLp_top hℓ₀.norm
  have hL₀ : ∀ᵐ z ∂cylinderMeasure d T, ‖ℓ₀ z‖ ≤ L₀ := by
    filter_upwards [hL₀'] with z hz using by simpa using hz
  set L : ℝ := max L₀ 0 with hL
  set ℓt : Q d → E d := hℓ₀.aestronglyMeasurable.mk ℓ₀ with hℓt
  set ℓ : Q d → E d := fun z => if ‖ℓt z‖ ≤ L then ℓt z else 0 with hℓ
  have hae : ℓ =ᵐ[cylinderMeasure d T] ℓ₀ := by
    filter_upwards [hℓ₀.aestronglyMeasurable.ae_eq_mk, hL₀] with z h1 h2
    have e : ℓt z = ℓ₀ z := h1.symm
    have : ‖ℓt z‖ ≤ L := by rw [e]; exact h2.trans (le_max_left _ _)
    simp only [hℓ, this, if_true]
    exact h1.symm
  refine ⟨ℓ, L, ?_, le_max_right _ _, fun z => ?_, ?_⟩
  · exact hℓ₀.aestronglyMeasurable.congr hae.symm
  · by_cases h : ‖ℓt z‖ ≤ L
    · show ‖(if ‖ℓt z‖ ≤ L then ℓt z else 0)‖ ≤ L
      rw [if_pos h]; exact h
    · show ‖(if ‖ℓt z‖ ≤ L then ℓt z else 0)‖ ≤ L
      rw [if_neg h, norm_zero]
      exact le_max_right _ _
  · refine hup.ae_eq ?_
    filter_upwards [hae] with z hz
    simp only [hz]

/-- The weight `m V` is integrable. -/
theorem integrable_m_mul_V (X : HJBContext D m gυ ℓ μt) :
    Integrable (fun z => m z * D.V z) (cylinderMeasure d T) := by
  have hmae := (integrable_m D X).aestronglyMeasurable
  refine ⟨hmae.mul D.potential.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 (ne_top_of_le_ne_top
    (youngConst_ne_top D X.hm) (lintegral_m_mul_V_le D X)))
  refine lintegral_mono_ae ?_
  filter_upwards [X.hm0, D.potential_one] with z hz hV
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hz, abs_of_nonneg (by linarith : 0 ≤ D.V z),
    ENNReal.ofReal_mul hz]

/-- The tail `I_n^B` is bounded by `C₁ + C₂ V` (`hc-leftover-converges-L1m`, `main.tex` 2500). -/
theorem abs_IconvB_le (M : Mollifiers d) (P : Step2Params d T τυ) (X : HJBContext D m gυ ℓ μt) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ n, ∀ᵐ z ∂cylinderMeasure d T,
      |IconvB D M P n μt z| ≤ C₁ + C₂ * D.V z := by
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  refine ⟨C' * (B ^ α + (max X.Mμ 0) ^ (β - 1)), C', ?_, hC'0.le, fun n => ?_⟩
  · exact mul_nonneg hC'0.le (add_nonneg (Real.rpow_nonneg hB0 _)
      (Real.rpow_nonneg (le_max_right _ _) _))
  filter_upwards [hC'] with z hz
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  have hHd : |D.H z (duTV D z.2) (Real.toNNReal (μt z))| ≤
      C' * (B ^ α + (max X.Mμ 0) ^ (β - 1)) + C' * D.V z := by
    have h1 : ‖duTV D z.2‖ ^ α ≤ B ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) (hB z.2) (by linarith [D.hα])
    have h2 : (((Real.toNNReal (μt z) : ℝ≥0) : ℝ)) ^ (β - 1) ≤ (max X.Mμ 0) ^ (β - 1) := by
      refine Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (by linarith [D.hβ])
      rw [Real.coe_toNNReal']
      exact max_le_max (X.hμM z).2 le_rfl
    calc _ ≤ C' * (‖duTV D z.2‖ ^ α + (((Real.toNNReal (μt z) : ℝ≥0) : ℝ)) ^ (β - 1) + D.V z) :=
          hz _ _
      _ ≤ _ := by nlinarith [hC'0]
  have hw0 : 0 ≤ C' * (B ^ α + (max X.Mμ 0) ^ (β - 1)) + C' * D.V z := (abs_nonneg _).trans hHd
  unfold IconvB
  calc |∫ v, Kn M P n v * hcB D μt z (shiftPt d z v)| =
      ‖∫ v, Kn M P n v * hcB D μt z (shiftPt d z v)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ v, Kn M P n v * (C' * (B ^ α + (max X.Mμ 0) ^ (β - 1)) + C' * D.V z) := by
      refine norm_integral_le_of_norm_le (hK.integrable.mul_const _) ?_
      refine Eventually.of_forall fun v => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg v)]
      refine mul_le_mul_of_nonneg_left ?_ (hK.nonneg v)
      by_cases hlt : (shiftPt d z v).1 < T
      · simp [hcB, hlt, hw0]
      · simp only [hcB, hlt, if_false]; exact hHd
    _ = _ := by rw [integral_mul_const, hK.integral_one, one_mul]

/-- `m I_n^B` is integrable. -/
theorem integrable_m_mul_IconvB (M : Mollifiers d) (P : Step2Params d T τυ)
    (X : HJBContext D m gυ ℓ μt) (n : ℕ) :
    Integrable (fun z => m z * IconvB D M P n μt z) (cylinderMeasure d T) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := abs_IconvB_le D M P X
  have hdom : Integrable (fun z => C₁ * m z + C₂ * (m z * D.V z)) (cylinderMeasure d T) :=
    ((integrable_m D X).const_mul _).add ((integrable_m_mul_V D X).const_mul _)
  refine hdom.mono' ((integrable_m D X).aestronglyMeasurable.mul
    (aesm_IconvB' D X (isHalfKernel_Kn M P n))) ?_
  filter_upwards [hb n, X.hm0] with z hz hm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm]
  calc m z * |IconvB D M P n μt z| ≤ m z * (C₁ + C₂ * D.V z) :=
        mul_le_mul_of_nonneg_left hz hm
    _ = _ := by ring

/-- `m (K_n * h)` is integrable (`K_n * h` is smooth, hence bounded on the cylinder). -/
theorem integrable_m_mul_halfMollify_hExt (M : Mollifiers d) (P : Step2Params d T τυ)
    (X : HJBContext D m gυ ℓ μt) (hh : Integrable (hjbH D τυ ℓ gυ μt) (cylinderMeasure d T))
    (n : ℕ) :
    Integrable (fun z => m z * halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt) (cylinderSection d z))
      (cylinderMeasure d T) := by
  have hloc : LocallyIntegrable (periodicLift (hExt D τυ ℓ gυ μt)) volume :=
    locallyIntegrable_extendTerminal D.hT hh (integrable_zero _ _ _)
  have hcont : Continuous (halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt)) :=
    (contDiff_halfMollify (contDiff_halfKernel M.smooth_t M.smooth_x)
      (hasCompactSupport_halfKernel M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n)) hloc).continuous
  have hbd := continuous_comp_cylinderSection_memLp_top (d := d) (T := T) hcont
  obtain ⟨C, hC⟩ := exists_ae_bound_of_memLp_top hbd
  exact (integrable_m D X).mul_bdd hbd.aestronglyMeasurable hC

theorem Iconv_eq_add (M : Mollifiers d) (P : Step2Params d T τυ)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (X : HJBContext D m gυ ℓ μt)
    (hh : Integrable (hjbH D τυ ℓ gυ μt) (cylinderMeasure d T)) (n : ℕ) :
    ∀ᵐ z ∂cylinderMeasure d T, Iconv D M P n ℓ gυ μt z =
      IconvA D M P n ℓ gυ μt z + IconvB D M P n μt z := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  filter_upwards [pointwise_hjb_bound D M P D.hT hυ n ℓ μt hh] with z hz
  obtain ⟨hint, -⟩ := hz
  have hB : Integrable (fun v => Kn M P n v * hcB D μt z (shiftPt d z v))
      (volume : Measure (ℝ × E d)) := by
    set c : ℝ := D.H z (duTV D z.2) (Real.toNNReal (μt z)) with hc
    have e : ∀ v : ℝ × E d, Kn M P n v * hcB D μt z (shiftPt d z v) =
        Kn M P n v * (fun v : ℝ × E d => if z.1 + v.1 < T then (0 : ℝ) else c) v := by
      intro v
      rfl
    simp_rw [e]
    have hind : Measurable (fun v : ℝ × E d => if z.1 + v.1 < T then (0 : ℝ) else c) :=
      Measurable.ite (measurableSet_lt (measurable_const.add measurable_fst) measurable_const)
        measurable_const measurable_const
    refine (hK.integrable.mul_const |c|).mono' (hK.continuous.aestronglyMeasurable.mul
      hind.aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg v)]
    refine mul_le_mul_of_nonneg_left ?_ (hK.nonneg v)
    by_cases hlt : z.1 + v.1 < T
    · simp [hlt]
    · simp [hlt]
  have hA : Integrable (fun v => Kn M P n v * hcA D ℓ gυ μt z (shiftPt d z v))
      (volume : Measure (ℝ × E d)) := by
    have := hint.sub hB
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply]
    rw [hcFun_eq, mul_add]
    ring
  unfold Iconv IconvA IconvB
  rw [← integral_add hA hB]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [hcFun_eq, mul_add]

theorem integrable_stepA_seq (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hμt : Measurable μt) {Mμ : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ Mμ) (φ : C1PeriodicTest d) :
    Integrable (stepA D m μt (testGradient φ) φ.timeDeriv) (cylinderMeasure d T) := by
  obtain ⟨K, hK⟩ := exists_ae_bound_of_memLp_top
    (memLp_top_testGradient (d := d) (T := T) φ).norm
  simp only [norm_norm] at hK
  have hmP := integrable_m_mul_norm_rpow_of_bdd (α := α) hm D.hβ hK
    (aesm_testGradient (d := d) (T := T) φ) (by linarith [D.hα])
  have hm1 : Integrable m (cylinderMeasure d T) :=
    hm.integrable (by simpa using ENNReal.one_le_ofReal.2 D.hβ.le)
  obtain ⟨Kt, hKt⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
  have hmτ : Integrable (fun z => m z * φ.timeDeriv z) (cylinderMeasure d T) :=
    hm1.mul_bdd (φ.timeDeriv_memLp_top T).aestronglyMeasurable hKt
  exact integrable_stepA (D := D) hm hm0 hμt hμM (aesm_testGradient (d := d) (T := T) φ) hmP hmτ

/-- **`∫ m(-(υ_n)_t + H(Dυ_n, μ)) ≤ ∫ m (K_n * h) + ∫ m I_n`** (`main.tex` 2430-2436). -/
theorem integral_stepA_le (hR : HighestOrderFree D) (M : Mollifiers d) (P : Step2Params d T τυ)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (X : HJBContext D m gυ ℓ μt)
    (hh : Integrable (hjbH D τυ ℓ gυ μt) (cylinderMeasure d T)) (n : ℕ) :
    (∫ z, stepA D m μt (testGradient (upsilonTest D M P D.hT hυ.bv.2.1 n))
        (upsilonTest D M P D.hT hυ.bv.2.1 n).timeDeriv z ∂cylinderMeasure d T) ≤
      (∫ z, m z * halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt) (cylinderSection d z)
        ∂cylinderMeasure d T) +
      (∫ z, m z * IconvA D M P n ℓ gυ μt z ∂cylinderMeasure d T) +
      ∫ z, m z * IconvB D M P n μt z ∂cylinderMeasure d T := by
  have hI1 := integrable_m_mul_halfMollify_hExt D M P X hh n
  have hI2 : Integrable (fun z => m z * IconvA D M P n ℓ gυ μt z) (cylinderMeasure d T) :=
    integrable_m_mul_IconvA D hR X (isHalfKernel_Kn (T := T) (τυ := τυ) M P n)
  have hI3 := integrable_m_mul_IconvB D M P X n
  have hA := integrable_stepA_seq D X.hm X.hm0 X.hμt X.hμM (upsilonTest D M P D.hT hυ.bv.2.1 n)
  have h12 : Integrable (fun z => m z * halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt)
      (cylinderSection d z) + m z * IconvA D M P n ℓ gυ μt z) (cylinderMeasure d T) :=
    hI1.add hI2
  have h123 : Integrable (fun z => (m z * halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt)
      (cylinderSection d z) + m z * IconvA D M P n ℓ gυ μt z) +
        m z * IconvB D M P n μt z) (cylinderMeasure d T) := h12.add hI3
  rw [← integral_add hI1 hI2, ← integral_add h12 hI3]
  refine integral_mono_ae hA h123 ?_
  filter_upwards [pointwise_hjb_bound D M P D.hT hυ n ℓ μt hh, Iconv_eq_add D M P hυ X hh n,
    X.hm0] with z hz hsplit hm0
  obtain ⟨-, hle⟩ := hz
  simp only [stepA, Pi.add_apply]
  calc m z * (-(upsilonTest D M P D.hT hυ.bv.2.1 n).timeDeriv z +
        D.H z (testGradient (upsilonTest D M P D.hT hυ.bv.2.1 n) z) (Real.toNNReal (μt z)))
      ≤ m z * (halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt) (cylinderSection d z) +
        Iconv D M P n ℓ gυ μt z) := mul_le_mul_of_nonneg_left hle hm0
    _ = _ := by rw [hsplit]; ring

/-- `‖∫ f‖ ≤ ∫ ofReal ‖f‖` for the weighted integrand. -/
theorem norm_integral_m_mul_le (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {I : Q d → ℝ}
    (hf : Integrable (fun z => m z * I z) (cylinderMeasure d T)) :
    ‖∫ z, m z * I z ∂cylinderMeasure d T‖ ≤
      (∫⁻ z, ENNReal.ofReal (m z) * ENNReal.ofReal |I z| ∂cylinderMeasure d T).toReal := by
  refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hm0] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz, ENNReal.ofReal_mul hz]

theorem integrable_m_mul_of_lintegral_lt_top (hm : Integrable m (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {I : Q d → ℝ}
    (hI : AEStronglyMeasurable I (cylinderMeasure d T))
    (h : ∫⁻ z, ENNReal.ofReal (m z) * ENNReal.ofReal |I z| ∂cylinderMeasure d T < ⊤) :
    Integrable (fun z => m z * I z) (cylinderMeasure d T) := by
  refine ⟨hm.aestronglyMeasurable.mul hI, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq ?_) h
  refine lintegral_congr_ae ?_
  filter_upwards [hm0] with z hz
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hz, ENNReal.ofReal_mul hz]

/-- `m (H(Dυ, μ) - H(Dυ + ℓ, μ))` is integrable (`main.tex` 2457, by Vitali). -/
theorem integrable_m_mul_fInf (hR : HighestOrderFree D) (M : Mollifiers d)
    (P : Step2Params d T τυ) (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (X : HJBContext D m gυ ℓ μt) :
    Integrable (fun z => m z * fInf D ℓ gυ μt z) (cylinderMeasure d T) := by
  have hlim := tendsto_IconvA_L1 D hR M P hυ X
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have hdiff : Integrable (fun z => m z * (IconvA D M P n ℓ gυ μt z - fInf D ℓ gυ μt z))
      (cylinderMeasure d T) :=
    integrable_m_mul_of_lintegral_lt_top (integrable_m D X) X.hm0
      ((aesm_IconvA' D X (isHalfKernel_Kn M P n)).sub (aesm_fInf D X))
      (lt_of_lt_of_le hn (by simp))
  have hI2 : Integrable (fun z => m z * IconvA D M P n ℓ gυ μt z) (cylinderMeasure d T) :=
    integrable_m_mul_IconvA D hR X (isHalfKernel_Kn (T := T) (τυ := τυ) M P n)
  refine (hI2.sub hdiff).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply]
  ring

theorem tendsto_integral_m_mul_IconvA (hR : HighestOrderFree D) (M : Mollifiers d)
    (P : Step2Params d T τυ) (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (X : HJBContext D m gυ ℓ μt) :
    Tendsto (fun n => ∫ z, m z * IconvA D M P n ℓ gυ μt z ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, m z * fInf D ℓ gυ μt z ∂cylinderMeasure d T)) := by
  have hf := integrable_m_mul_fInf D hR M P hυ X
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hlim := tendsto_IconvA_L1 D hR M P hυ X
  have h2 := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hlim
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa [Function.comp_def] using h2)
  have hI2 : Integrable (fun z => m z * IconvA D M P n ℓ gυ μt z) (cylinderMeasure d T) :=
    integrable_m_mul_IconvA D hR X (isHalfKernel_Kn (T := T) (τυ := τυ) M P n)
  have e : (∫ z, m z * IconvA D M P n ℓ gυ μt z ∂cylinderMeasure d T) -
      ∫ z, m z * fInf D ℓ gυ μt z ∂cylinderMeasure d T =
      ∫ z, m z * (IconvA D M P n ℓ gυ μt z - fInf D ℓ gυ μt z) ∂cylinderMeasure d T := by
    rw [← integral_sub hI2 hf]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e]
  have hd : Integrable (fun z => m z * (IconvA D M P n ℓ gυ μt z - fInf D ℓ gυ μt z))
      (cylinderMeasure d T) :=
    (hI2.sub hf).congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
  exact norm_integral_m_mul_le X.hm0 hd

theorem tendsto_integral_m_mul_IconvB (M : Mollifiers d) (P : Step2Params d T τυ)
    (X : HJBContext D m gυ ℓ μt) :
    Tendsto (fun n => ∫ z, m z * IconvB D M P n μt z ∂cylinderMeasure d T) atTop (𝓝 0) := by
  have hlim := tendsto_IconvB_L1 D M P X
  have h2 := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hlim
  refine squeeze_zero_norm (fun n => ?_) (by simpa [Function.comp_def] using h2)
  exact norm_integral_m_mul_le X.hm0 (integrable_m_mul_IconvB D M P X n)

/-- **The `hjb` field of `Step2Approx`** (Proposition `lem:hjb-limsup`, `main.tex` 2393-2570). -/
theorem hjb_of_admissible (hR : HighestOrderFree D)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (M : Mollifiers d) (P : Step2Params d T τυ) :
    ∀ (μt : Q d → ℝ), Measurable μt → ∀ Mμ : ℝ, (∀ z, 0 ≤ μt z ∧ μt z ≤ Mμ) →
    Integrable (fun z => max (m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
      D.H z (gυ z) (Real.toNNReal (μt z)))) 0) (cylinderMeasure d T) ∧
    ((∃ c : ℝ, ∀ᶠ n in atTop,
        c ≤ ∫ z, stepA D m μt (testGradient (upsilonTest D M P D.hT hυ.bv.2.1 n))
          (upsilonTest D M P D.hT hυ.bv.2.1 n).timeDeriv z ∂cylinderMeasure d T) →
      Integrable (fun z => m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gυ z) (Real.toNNReal (μt z)))) (cylinderMeasure d T) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (∫ z, stepA D m μt (testGradient (upsilonTest D M P D.hT hυ.bv.2.1 n))
          (upsilonTest D M P D.hT hυ.bv.2.1 n).timeDeriv z ∂cylinderMeasure d T) ≤
          (∫ z, m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
            D.H z (gυ z) (Real.toNNReal (μt z))) ∂cylinderMeasure d T) + ε) := by
  intro μt hμt Mμ hμM
  have hT := D.hT
  obtain ⟨ℓ, L, hℓ, hL, hℓb, hup⟩ := exists_bounded_ell D hυ
  obtain ⟨Cs, hCs, hsh⟩ := hυ.shift
  have hg := hυ.grad_memLp
  let X : HJBContext D m gυ ℓ μt := ⟨hm, hm0, hg, Cs, hsh, hℓ, L, hL, hℓb, hμt, Mμ, hμM⟩
  set J : Q d → ℝ := fun z => m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
    D.H z (gυ z) (Real.toNNReal (μt z))) with hJdef
  have hpos := memLp_posPart_hjbH D τυ hg.aestronglyMeasurable hℓ hμt (fun z => (hμM z).1) hup
  have hneg := memLp_negPart_hjbH D τυ hg.aestronglyMeasurable hℓ hμt hμM
  have hhint : Integrable (hjbH D τυ ℓ gυ μt) (cylinderMeasure d T) :=
    ((hpos.integrable (one_le_ofReal_bp D.hβ)).sub (memLp_one_iff_integrable.1 hneg)).congr
      (Eventually.of_forall fun z => max_zero_sub_max_neg_zero_eq_self _)
  have hmf := integrable_m_mul_fInf D hR M P hυ X
  have hJ : ∀ z, J z = m z * hjbH D τυ ℓ gυ μt z + m z * fInf D ℓ gυ μt z := fun z => by
    simp only [hJdef, hjbH, fInf]; ring
  haveI := holder_bp D.hβ
  have hmhpos : Integrable (fun z => m z * max (hjbH D τυ ℓ gυ μt z) 0) (cylinderMeasure d T) :=
    hm.integrable_mul hpos
  have hmhae : AEStronglyMeasurable (fun z => m z * hjbH D τυ ℓ gυ μt z) (cylinderMeasure d T) :=
    hm.aestronglyMeasurable.mul (aesm_hjbH D τυ hg.aestronglyMeasurable hℓ hμt)
  have hJae : AEStronglyMeasurable J (cylinderMeasure d T) := by
    have : J = fun z => m z * hjbH D τυ ℓ gυ μt z + m z * fInf D ℓ gυ μt z := funext hJ
    rw [this]
    exact hmhae.add hmf.aestronglyMeasurable
  refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
  · refine (hmhpos.add hmf.norm).mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hJae) ?_
    filter_upwards [hm0] with z hz
    have h1 : m z * hjbH D τυ ℓ gυ μt z ≤ m z * max (hjbH D τυ ℓ gυ μt z) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hz
    have h2 : m z * fInf D ℓ gυ μt z ≤ ‖m z * fInf D ℓ gυ μt z‖ := by
      rw [Real.norm_eq_abs]; exact le_abs_self _
    have h3 : 0 ≤ m z * max (hjbH D τυ ℓ gυ μt z) 0 :=
      mul_nonneg hz (le_max_right _ _)
    have h4 := norm_nonneg (m z * fInf D ℓ gυ μt z)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Pi.add_apply]
    refine max_le ?_ (by linarith)
    have e := hJ z
    simp only [hJdef] at e
    rw [e]
    linarith
  · -- the lower bound for `∫ m (K_n * h)`
    obtain ⟨Mt, hMt⟩ := M.exists_bound_t
    obtain ⟨Mx, hMx⟩ := M.bdd_x
    set Lf : ℝ := ∫ z, m z * fInf D ℓ gυ μt z ∂cylinderMeasure d T with hLf
    have he : Tendsto (fun n => (∫ z, m z * IconvA D M P n ℓ gυ μt z ∂cylinderMeasure d T) +
        ∫ z, m z * IconvB D M P n μt z ∂cylinderMeasure d T) atTop (𝓝 (Lf + 0)) :=
      (tendsto_integral_m_mul_IconvA D hR M P hυ X).add (tendsto_integral_m_mul_IconvB D M P X)
    have hSle := integral_stepA_le D hR M P hυ X hhint
    have hlow : ∃ c' : ℝ, ∀ᶠ n in atTop, c' ≤ ∫ z, m z * halfMollify (halfKernel M.ζt M.ζx
        (P.τ n) (P.ξ n)) (extendTerminal T (hjbH D τυ ℓ gυ μt) (fun _ => 0))
        (cylinderSection d z) ∂cylinderMeasure d T := by
      refine ⟨c - Lf - 1, ?_⟩
      filter_upwards [hc, he.eventually (Iio_mem_nhds (by linarith : Lf + 0 < Lf + 0 + 1))]
        with n h1 h2
      have := hSle n
      change _ ≤ (∫ z, m z * halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt) (cylinderSection d z)
        ∂cylinderMeasure d T) + _ + _ at this
      change c - Lf - 1 ≤ ∫ z, m z * halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt)
        (cylinderSection d z) ∂cylinderMeasure d T
      simp only [add_zero] at h2
      linarith
    obtain ⟨hmh, hlimsup⟩ := limsup_integral_mul_halfMollify hT P.ξ_anti P.τ_anti P.ξ_pos P.τ_pos
      P.ξ_tendsto P.τ_tendsto M.smooth_t M.smooth_x M.supp_t M.supp_x M.nonneg_t M.nonneg_x hMt hMx
      M.int_t M.int_x (p := ENNReal.ofReal β) (q := ENNReal.ofReal (bp β))
      (ENNReal.one_le_ofReal.2 D.hβ.le) (one_le_ofReal_bp D.hβ) ENNReal.ofReal_ne_top hm hm0
      hpos hneg hlow
    have hJint : Integrable J (cylinderMeasure d T) := by
      have : J = fun z => m z * hjbH D τυ ℓ gυ μt z + m z * fInf D ℓ gυ μt z := funext hJ
      rw [this]
      exact hmh.add hmf
    have hJval : (∫ z, J z ∂cylinderMeasure d T) =
        (∫ z, m z * hjbH D τυ ℓ gυ μt z ∂cylinderMeasure d T) + Lf := by
      rw [hLf, ← integral_add hmh hmf]
      exact integral_congr_ae (Eventually.of_forall hJ)
    refine ⟨hJint, fun ε hε => ?_⟩
    filter_upwards [hlimsup (ε / 2) (by linarith),
      he.eventually (Iio_mem_nhds (by linarith : Lf + 0 < Lf + 0 + ε / 2))] with n h1 h2
    have := hSle n
    change _ ≤ (∫ z, m z * halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt) (cylinderSection d z)
      ∂cylinderMeasure d T) + _ + _ at this
    change (∫ z, m z * halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (extendTerminal T
      (hjbH D τυ ℓ gυ μt) (fun _ => 0)) (cylinderSection d z) ∂cylinderMeasure d T) ≤ _ at h1
    change (∫ z, m z * halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt) (cylinderSection d z)
      ∂cylinderMeasure d T) ≤ _ at h1
    simp only [add_zero] at h2
    linarith

/-- **The approximation `υ_n` of an admissible test value**: all four fields of `Step2Approx`
(`main.tex` 2260-2570). Under Assumption 5 (`HighestOrderFree`), for `m ∈ L^β`, `m ≥ 0`. -/
noncomputable def step2Approx_of_admissible (hR : HighestOrderFree D)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Step2Approx D m gυ τυ aυ :=
  let M := (exists_mollifiers d).some
  let P := (Step2Params.nonempty D.hT τυ).some
  { seq := fun n => upsilonTest D M P D.hT hυ.bv.2.1 n
    terminal := fun n x => upsilonTest_terminal D M P D.hT hυ.bv.2.1 n x
    grad := tendsto_grad_upsilonTest D M P D.hT hυ
    trace := tendsto_trace_upsilonTest D M P D.hT hυ
    hjb := hjb_of_admissible D hR hm hm0 hυ M P }

/-- **Lemma `lem:upsilon-improved`** (`main.tex` 2238-2585), under Assumption 5. -/
theorem upsilon_improved {u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ} (hR : HighestOrderFree D)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) : UpsilonImproved D m gr τ a :=
  upsilon_improved_of_approx D hvi h4 fun _ _ _ _ _ hυ =>
    step2Approx_of_admissible D hR h4.1 hvi.2.1 hυ

/-- **Theorem `weak.is.strong`** (`main.tex` 2810-2860), unconditionally: a VI-solution with the
integrability bounds of Theorem `weak.exists` is an MFG-solution (Assumption 5). -/
theorem weak_is_strong {u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ} (hR : HighestOrderFree D)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) :
    IsMFGSolutionCyl D m u gr τ a bT :=
  weak_is_strong_of_approx D hvi h4 h5 fun _ _ _ _ _ hυ =>
    step2Approx_of_admissible D hR h4.1 hvi.2.1 hυ

/-- **Existence of an MFG-solution**: Theorems `weak.exists` and `weak.is.strong` together. -/
theorem weak_exists_strong (hR : HighestOrderFree D) (hAB : Alternative D)
    (hdev : DensityDeviation D) :
    ∃ (m u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT := by
  obtain ⟨m, u, gr, τ, a, bT, hvi, h4, h5⟩ := weak_exists D hAB
  exact ⟨m, u, gr, τ, a, bT, weak_is_strong D hR hvi h4 (h5 hdev)⟩

end Final

end

end Papers.GomesUcer2026
