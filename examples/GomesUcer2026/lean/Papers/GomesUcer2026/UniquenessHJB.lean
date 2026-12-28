/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessConv2
import Papers.GomesUcer2026.StrongStep2Final

/-!
# Proposition `prop:hjb-limsup-no-shift` (`main.tex` 3465-3730)

`hjb_no_shift`: for `m ∈ L^β`, `m ≥ 0`, `f` as in `lem:highest-order-m.separated`
(`SeparatedDeviation`), and `υ` a `StrictTest`, with `υ_n = constTest`:
`limsup ∫ m(-(υ_n)_t + H(Dυ_n, m)) ≤ ∫ m(-υ_t^{ac} + H(Dυ, m))`, in the integrability form of
`hjb_of_admissible` (positive part integrable; if the integrals are bounded below, then the
integrand is integrable and the `limsup` bound holds).

The proof is the paper's: `υ_n` gives the pointwise bound (`pointwise_hjb_bound_F`), the `h`-part is
`limsup_integral_mul_halfMollify` (`mh-limsup-new`), and the error term is
`I_n → 0` in `L^{β'}` (`tendsto_lintegral_IconvF`) with Hölder against `m ∈ L^β`
(`mhc-lim-new`).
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

section Assembly

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {f : ℝ≥0 → ℝ} {m : Q d → ℝ} {gυ : Q d → E d}
  {τυ : SignedMeasure (Q d)} {υ : Q d → ℝ} {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- `hcFunF` on the product, as a function of `(z, v)`. -/
theorem aesm_hcFunFm (hf : Continuous f) (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun w : Q d × (ℝ × E d) => hcFunF D f m gυ w.1 (shiftPt d w.1 w.2))
      ((cylinderMeasure d T).prod (volume : Measure (ℝ × E d))) := by
  have hT := D.hT
  have hsp := quasiMeasurePreserving_shiftPt_prod (d := d) T
  have hfst : QuasiMeasurePreserving (fun w : Q d × (ℝ × E d) => w.1)
      ((cylinderMeasure d T).prod volume) (cylinderMeasure d T) :=
    Measure.quasiMeasurePreserving_fst
  have hnn : AEStronglyMeasurable (fun z => Real.toNNReal (m z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable hm
  have hext : AEStronglyMeasurable (gradExtV D gυ) (volume.prod (torusMeasure d)) :=
    aesm_euclid fun i => aesm_gradExt D hT hg i
  have hA' : AEStronglyMeasurable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) +
      f (Real.toNNReal (m w))) (cylinderMeasure d T) :=
    (aesm_H_comp D hg hnn).add (hf.comp_aestronglyMeasurable hnn)
  have hEext : AEStronglyMeasurable (EFun D f m gυ) (volume.prod (torusMeasure d)) :=
    aestronglyMeasurable_extendTerminal hT hA'
      (measurable_const : Measurable (fun _ : UnitAddTorus (Fin d) => (0 : ℝ)))
  have hHm : AEStronglyMeasurable (fun w : Q d × (ℝ × E d) =>
      D.H w.1 (gradExtV D gυ (shiftPt d w.1 w.2)) (Real.toNNReal (m w.1)))
      ((cylinderMeasure d T).prod volume) :=
    aesm_H_comp_of_qmp D hfst (hext.comp_quasiMeasurePreserving hsp)
      (hnn.comp_quasiMeasurePreserving hfst)
  have hfm : AEStronglyMeasurable (fun w : Q d × (ℝ × E d) => f (Real.toNNReal (m w.1)))
      ((cylinderMeasure d T).prod volume) :=
    (hf.comp_aestronglyMeasurable hnn).comp_quasiMeasurePreserving hfst
  have hB : AEStronglyMeasurable (fun w : Q d × (ℝ × E d) => EFun D f m gυ (shiftPt d w.1 w.2))
      ((cylinderMeasure d T).prod volume) := hEext.comp_quasiMeasurePreserving hsp
  exact (hHm.add hfm).sub hB

/-- `I_n` is a.e. strongly measurable. -/
theorem aesm_IconvF (hf : Continuous f) (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T)) (M : Mollifiers d)
    (P : Step2Params d T τυ) (n : ℕ) :
    AEStronglyMeasurable (fun z => IconvF D f m M P n gυ z) (cylinderMeasure d T) := by
  have hF := aesm_hcFunFm D hf hm hg
  have hG : AEStronglyMeasurable (fun p : Q d × (ℝ × E d) =>
      Kn M P n p.2 * hcFunF D f m gυ p.1 (shiftPt d p.1 p.2))
      ((cylinderMeasure d T).prod volume) :=
    ((isHalfKernel_Kn (T := T) (τυ := τυ) M P n).continuous.measurable.comp
      measurable_snd).aestronglyMeasurable.mul hF
  exact hG.integral_prod_right' (f := fun p : Q d × (ℝ × E d) =>
    Kn M P n p.2 * hcFunF D f m gυ p.1 (shiftPt d p.1 p.2))

include D in
/-- `m I ∈ L¹` when `m ∈ L^β` and `∫ |I|^{β'} < ∞` (Hölder). -/
theorem integrable_mul_of_lintegral_bp (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    {I : Q d → ℝ} (hI : AEStronglyMeasurable I (cylinderMeasure d T))
    (h : ∫⁻ z, ENNReal.ofReal (|I z| ^ bp β) ∂cylinderMeasure d T < ⊤) :
    Integrable (fun z => m z * I z) (cylinderMeasure d T) := by
  have hβ := D.hβ
  have hbp0 : 0 < bp β := by linarith [bp_gt_one hβ]
  have hIm : MemLp I (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.2 hbp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hbp0.le]
    refine lt_of_le_of_lt (le_of_eq ?_) h
    refine lintegral_congr fun z => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hbp0.le]
    exact hI
  have := holder_bp hβ
  exact hm.integrable_mul hIm

include D in
/-- `m f(m) ∈ L¹`. -/
theorem integrable_m_mul_f {c : ℝ} (hc : 0 ≤ c) (hf : Continuous f)
    (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1))
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) :
    Integrable (fun z => m z * f (Real.toNNReal (m z))) (cylinderMeasure d T) := by
  have hβ := D.hβ
  have hβ0 : 0 < β := by linarith
  have hm1 : Integrable m (cylinderMeasure d T) :=
    hm.integrable (by simpa using ENNReal.one_le_ofReal.2 hβ.le)
  have hmβ : Integrable (fun z => ‖m z‖ ^ β) (cylinderMeasure d T) := by
    have := hm.integrable_norm_rpow (ENNReal.ofReal_pos.2 hβ0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hβ0.le] using this
  have hnn : AEStronglyMeasurable (fun z => Real.toNNReal (m z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable hm.aestronglyMeasurable
  refine ((hmβ.add hm1.norm).const_mul c).mono'
    (hm.aestronglyMeasurable.mul (hf.comp_aestronglyMeasurable hnn)) ?_
  filter_upwards [hm0] with z hz
  have h1 := hfc (Real.toNNReal (m z))
  rw [Real.coe_toNNReal _ hz] at h1
  have hn : ‖m z‖ = m z := by rw [Real.norm_eq_abs, abs_of_nonneg hz]
  have e : ‖m z‖ ^ β = m z * m z ^ (β - 1) := by
    rw [hn, ← Real.rpow_one_add' hz (by linarith)]
    congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz]
  calc m z * |f (Real.toNNReal (m z))| ≤ m z * (c * (m z ^ (β - 1) + 1)) :=
        mul_le_mul_of_nonneg_left h1 hz
    _ = c * (‖m z‖ ^ β + ‖m z‖) := by rw [e, hn]; ring
    _ ≤ _ := le_rfl

/-- `m (K_n * h)` is integrable (`K_n * h` is smooth, hence bounded on the cylinder). -/
theorem integrable_m_mul_halfMollify_hFun (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (M : Mollifiers d) (P : Step2Params d T τυ)
    (hh : Integrable (hInner D f m τυ gυ) (cylinderMeasure d T)) (n : ℕ) :
    Integrable (fun z => m z * halfMollify (Kn M P n) (hFun D f m τυ gυ) (cylinderSection d z))
      (cylinderMeasure d T) := by
  have hloc : LocallyIntegrable (periodicLift (hFun D f m τυ gυ)) volume :=
    locallyIntegrable_extendTerminal D.hT hh (integrable_zero _ _ _)
  have hcont : Continuous (halfMollify (Kn M P n) (hFun D f m τυ gυ)) :=
    (contDiff_halfMollify (contDiff_halfKernel M.smooth_t M.smooth_x)
      (hasCompactSupport_halfKernel M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n)) hloc).continuous
  have hbd := continuous_comp_cylinderSection_memLp_top (d := d) (T := T) hcont
  obtain ⟨C, hC⟩ := exists_ae_bound_of_memLp_top hbd
  have hm1 : Integrable m (cylinderMeasure d T) :=
    hm.integrable (by simpa using ENNReal.one_le_ofReal.2 D.hβ.le)
  exact hm1.mul_bdd hbd.aestronglyMeasurable hC

/-- `stepA` of a `C¹` test value is integrable when the density is `m` itself. -/
theorem integrable_stepA_seq_m (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (φ : C1PeriodicTest d) :
    Integrable (stepA D m m (testGradient φ) φ.timeDeriv) (cylinderMeasure d T) := by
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
  have h2 := integrable_m_mul_H D hm hm0 (aesm_testGradient (d := d) (T := T) φ) hm hm0 hmP
  refine (h2.sub hmτ).congr (Eventually.of_forall fun z => ?_)
  simp only [stepA, Pi.sub_apply]
  ring

/-- **`∫ m(-(υ_n)_t + H(Dυ_n, m)) ≤ ∫ m (K_n * h) + ∫ m I_n - ∫ m f(m)`** (`main.tex` 3562-3575),
for those `n` with `m I_n ∈ L¹`. -/
theorem integral_stepA_le_F (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hυ : StrictTest D υ gυ τυ aυ bυ)
    (M : Mollifiers d) (P : Step2Params d T τυ)
    (hh : Integrable (hInner D f m τυ gυ) (cylinderMeasure d T))
    (hfm : Integrable (fun z => m z * f (Real.toNNReal (m z))) (cylinderMeasure d T)) (n : ℕ)
    (hI : Integrable (fun z => m z * IconvF D f m M P n gυ z) (cylinderMeasure d T)) :
    (∫ z, stepA D m m (testGradient (constTest D M P D.hT hυ.bv.2.1 n))
        (constTest D M P D.hT hυ.bv.2.1 n).timeDeriv z ∂cylinderMeasure d T) ≤
      (∫ z, m z * halfMollify (Kn M P n) (hFun D f m τυ gυ) (cylinderSection d z)
        ∂cylinderMeasure d T) +
      (∫ z, m z * IconvF D f m M P n gυ z ∂cylinderMeasure d T) -
      ∫ z, m z * f (Real.toNNReal (m z)) ∂cylinderMeasure d T := by
  have hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T) :=
    (hh.add (τυ.integrable_rnDeriv _)).congr (Eventually.of_forall fun z => by
      simp only [hInner, Pi.add_apply]; ring)
  have hI1 := integrable_m_mul_halfMollify_hFun D hm M P hh n
  have hS := integrable_stepA_seq_m D hm hm0 (constTest D M P D.hT hυ.bv.2.1 n)
  have h12 : Integrable (fun z => m z * halfMollify (Kn M P n) (hFun D f m τυ gυ)
      (cylinderSection d z) + m z * IconvF D f m M P n gυ z) (cylinderMeasure d T) := hI1.add hI
  rw [← integral_add hI1 hI, ← integral_sub h12 hfm]
  refine integral_mono_ae hS (h12.sub hfm) ?_
  filter_upwards [pointwise_hjb_bound_F D f m M P D.hT hυ n hA, hm0] with z hz hm0z
  obtain ⟨-, hle⟩ := hz
  simp only [stepA, Pi.add_apply, Pi.sub_apply]
  calc m z * (-(constTest D M P D.hT hυ.bv.2.1 n).timeDeriv z +
        D.H z (testGradient (constTest D M P D.hT hυ.bv.2.1 n) z) (Real.toNNReal (m z)))
      ≤ m z * (halfMollify (Kn M P n) (hFun D f m τυ gυ) (cylinderSection d z) +
        IconvF D f m M P n gυ z - f (Real.toNNReal (m z))) :=
        mul_le_mul_of_nonneg_left hle hm0z
    _ = _ := by ring

/-- **`mhc-lim-new`** (`main.tex` 3626-3640): `∫ m I_n → 0`, by Hölder. -/
theorem tendsto_integral_m_mul_IconvF {c : ℝ} (hsep : SeparatedDeviation D f c)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (M : Mollifiers d)
    (P : Step2Params d T τυ) (hbv : HasAnisotropicBV T υ gυ τυ)
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) :
    Tendsto (fun n => ∫ z, m z * IconvF D f m M P n gυ z ∂cylinderMeasure d T) atTop (𝓝 0) := by
  have hβ := D.hβ
  have hbp := bp_gt_one hβ
  have hbp0 : 0 < bp β := by linarith
  have hβ0 : 0 < β := by linarith
  have hbc : β.HolderConjugate (bp β) := Real.HolderConjugate.conjExponent hβ
  have hlim := tendsto_lintegral_IconvF D hsep hm hg M P hbv D.hT hA
  have hmβ : Integrable (fun z => |m z| ^ β) (cylinderMeasure d T) := by
    have := hm.integrable_norm_rpow (ENNReal.ofReal_pos.2 hβ0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hβ0.le] using this
  set A : ℝ≥0∞ := (∫⁻ z, ENNReal.ofReal |m z| ^ β ∂cylinderMeasure d T) ^ (1 / β) with hAdef
  have hAne : A ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hβ0.le) ?_
    have : ∫⁻ z, ENNReal.ofReal |m z| ^ β ∂cylinderMeasure d T =
        ∫⁻ z, ENNReal.ofReal (|m z| ^ β) ∂cylinderMeasure d T :=
      lintegral_congr fun z => ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ0.le
    rw [this]
    exact hmβ.lintegral_lt_top.ne
  set G : ℕ → ℝ≥0∞ := fun n =>
    (∫⁻ z, ENNReal.ofReal (|IconvF D f m M P n gυ z| ^ bp β) ∂cylinderMeasure d T) ^ (1 / bp β)
    with hG
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / bp β)).tendsto 0 |>.comp hlim
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hbp0)] at this
    exact this
  have hub : Tendsto (fun n => (A * G n).toReal) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hGlim (Or.inr hAne : _ ∨ A ≠ ⊤)
    rw [mul_zero] at this
    have h2 := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp this
    simpa [Function.comp_def] using h2
  have hGfin : ∀ᶠ n in atTop, G n < ⊤ := hGlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  refine squeeze_zero_norm' (hGfin.mono fun n hn => ?_) hub
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hAEI := aesm_IconvF D hsep.2.1 hm.aestronglyMeasurable hg.aestronglyMeasurable M P n
  have hHold := ENNReal.lintegral_mul_le_Lp_mul_Lq (cylinderMeasure d T) hbc
    (f := fun z => ENNReal.ofReal |m z|) (g := fun z => ENNReal.ofReal |IconvF D f m M P n gυ z|)
    (ENNReal.measurable_ofReal.comp_aemeasurable hm.aestronglyMeasurable.norm.aemeasurable)
    (ENNReal.measurable_ofReal.comp_aemeasurable hAEI.norm.aemeasurable)
  have e1 : ∫⁻ z, ENNReal.ofReal ‖m z * IconvF D f m M P n gυ z‖ ∂cylinderMeasure d T =
      ∫⁻ z, (fun z => ENNReal.ofReal |m z|) z * (fun z => ENNReal.ofReal
        |IconvF D f m M P n gυ z|) z ∂cylinderMeasure d T := by
    refine lintegral_congr fun z => ?_
    simp only [Real.norm_eq_abs, abs_mul]
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have e2 : ∫⁻ z, ENNReal.ofReal |IconvF D f m M P n gυ z| ^ bp β ∂cylinderMeasure d T =
      ∫⁻ z, ENNReal.ofReal (|IconvF D f m M P n gυ z| ^ bp β) ∂cylinderMeasure d T :=
    lintegral_congr fun z => ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hbp0.le
  rw [e1]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hAne hn.ne) (hHold.trans (le_of_eq ?_))
  simp only [hAdef, hG, e2]

/-- **Proposition `prop:hjb-limsup-no-shift`** (`main.tex` 3465-3730). -/
theorem hjb_no_shift {c : ℝ} (hsep : SeparatedDeviation D f c)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hυ : StrictTest D υ gυ τυ aυ bυ)
    (M : Mollifiers d) (P : Step2Params d T τυ) :
    Integrable (fun z => max (m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
      D.H z (gυ z) (Real.toNNReal (m z)))) 0) (cylinderMeasure d T) ∧
    ((∃ c0 : ℝ, ∀ᶠ n in atTop,
        c0 ≤ ∫ z, stepA D m m (testGradient (constTest D M P D.hT hυ.bv.2.1 n))
          (constTest D M P D.hT hυ.bv.2.1 n).timeDeriv z ∂cylinderMeasure d T) →
      Integrable (fun z => m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gυ z) (Real.toNNReal (m z)))) (cylinderMeasure d T) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (∫ z, stepA D m m (testGradient (constTest D M P D.hT hυ.bv.2.1 n))
          (constTest D M P D.hT hυ.bv.2.1 n).timeDeriv z ∂cylinderMeasure d T) ≤
          (∫ z, m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
            D.H z (gυ z) (Real.toNNReal (m z))) ∂cylinderMeasure d T) + ε) := by
  have hT := D.hT
  have hsep' := hsep
  obtain ⟨hc1, hfcont, hfb, -⟩ := hsep'
  have hc0 : 0 ≤ c := by linarith
  have hg := hυ.grad_memLp
  have hpos := memLp_posPart_hInner hfcont hc0 hfb hm hm0 hυ
  have hneg := memLp_negPart_hInner hfcont hc0 hfb hm hm0 hυ
  have hhint : Integrable (hInner D f m τυ gυ) (cylinderMeasure d T) :=
    ((hpos.integrable (one_le_ofReal_bp D.hβ)).sub (memLp_one_iff_integrable.1 hneg)).congr
      (Eventually.of_forall fun z => max_zero_sub_max_neg_zero_eq_self _)
  have hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T) :=
    (hhint.add (τυ.integrable_rnDeriv _)).congr (Eventually.of_forall fun z => by
      simp only [hInner, Pi.add_apply]; ring)
  have hfm := integrable_m_mul_f D hc0 hfcont hfb hm hm0
  set J : Q d → ℝ := fun z => m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
    D.H z (gυ z) (Real.toNNReal (m z))) with hJdef
  have hJ : ∀ z, J z = m z * hInner D f m τυ gυ z - m z * f (Real.toNNReal (m z)) := fun z => by
    simp only [hJdef, hInner]; ring
  have := holder_bp D.hβ
  have hmhpos : Integrable (fun z => m z * max (hInner D f m τυ gυ z) 0) (cylinderMeasure d T) :=
    hm.integrable_mul hpos
  have hmhae : AEStronglyMeasurable (fun z => m z * hInner D f m τυ gυ z)
      (cylinderMeasure d T) :=
    hm.aestronglyMeasurable.mul (aesm_hInner hfcont hm.aestronglyMeasurable
      hg.aestronglyMeasurable)
  have hJae : AEStronglyMeasurable J (cylinderMeasure d T) := by
    have : J = fun z => m z * hInner D f m τυ gυ z - m z * f (Real.toNNReal (m z)) := funext hJ
    rw [this]
    exact hmhae.sub hfm.aestronglyMeasurable
  refine ⟨?_, fun ⟨c0, hc0'⟩ => ?_⟩
  · refine (hmhpos.add hfm.norm).mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hJae) ?_
    filter_upwards [hm0] with z hz
    have h1 : m z * hInner D f m τυ gυ z ≤ m z * max (hInner D f m τυ gυ z) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hz
    have h2 : -(m z * f (Real.toNNReal (m z))) ≤ ‖m z * f (Real.toNNReal (m z))‖ := by
      rw [Real.norm_eq_abs]; exact neg_le_abs _
    have h3 : 0 ≤ m z * max (hInner D f m τυ gυ z) 0 := mul_nonneg hz (le_max_right _ _)
    have h4 := norm_nonneg (m z * f (Real.toNNReal (m z)))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Pi.add_apply]
    refine max_le ?_ (by linarith)
    have e := hJ z
    simp only [hJdef] at e
    rw [e]
    linarith
  · obtain ⟨Mt, hMt⟩ := M.exists_bound_t
    obtain ⟨Mx, hMx⟩ := M.bdd_x
    set Lf : ℝ := ∫ z, m z * f (Real.toNNReal (m z)) ∂cylinderMeasure d T with hLf
    have hIlim := tendsto_integral_m_mul_IconvF D hsep hm hg M P hυ.bv hA
    have hlint := tendsto_lintegral_IconvF D hsep hm hg M P hυ.bv hT hA
    have hfin : ∀ᶠ n in atTop, Integrable (fun z => m z * IconvF D f m M P n gυ z)
        (cylinderMeasure d T) := by
      filter_upwards [hlint.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn
      exact integrable_mul_of_lintegral_bp D hm
        (aesm_IconvF D hfcont hm.aestronglyMeasurable hg.aestronglyMeasurable M P n) hn
    have hSle : ∀ᶠ n in atTop, (∫ z, stepA D m m
        (testGradient (constTest D M P D.hT hυ.bv.2.1 n))
        (constTest D M P D.hT hυ.bv.2.1 n).timeDeriv z ∂cylinderMeasure d T) ≤
      (∫ z, m z * halfMollify (Kn M P n) (hFun D f m τυ gυ) (cylinderSection d z)
        ∂cylinderMeasure d T) +
      (∫ z, m z * IconvF D f m M P n gυ z ∂cylinderMeasure d T) - Lf :=
      hfin.mono fun n hn => integral_stepA_le_F D hm hm0 hυ M P hhint hfm n hn
    have hlow : ∃ c' : ℝ, ∀ᶠ n in atTop, c' ≤ ∫ z, m z * halfMollify (halfKernel M.ζt M.ζx
        (P.τ n) (P.ξ n)) (extendTerminal T (hInner D f m τυ gυ) (fun _ => 0))
        (cylinderSection d z) ∂cylinderMeasure d T := by
      refine ⟨c0 + Lf - 1, ?_⟩
      filter_upwards [hc0', hSle, hIlim.eventually (Iio_mem_nhds one_pos)] with n h1 h2 h3
      change c0 + Lf - 1 ≤ ∫ z, m z * halfMollify (Kn M P n) (hFun D f m τυ gυ)
        (cylinderSection d z) ∂cylinderMeasure d T
      have h3' : (∫ z, m z * IconvF D f m M P n gυ z ∂cylinderMeasure d T) < 1 := h3
      linarith
    obtain ⟨hmh, hlimsup⟩ := limsup_integral_mul_halfMollify hT P.ξ_anti P.τ_anti P.ξ_pos P.τ_pos
      P.ξ_tendsto P.τ_tendsto M.smooth_t M.smooth_x M.supp_t M.supp_x M.nonneg_t M.nonneg_x hMt hMx
      M.int_t M.int_x (p := ENNReal.ofReal β) (q := ENNReal.ofReal (bp β))
      (ENNReal.one_le_ofReal.2 D.hβ.le) (one_le_ofReal_bp D.hβ) ENNReal.ofReal_ne_top hm hm0
      hpos hneg hlow
    have hJint : Integrable J (cylinderMeasure d T) := by
      have : J = fun z => m z * hInner D f m τυ gυ z - m z * f (Real.toNNReal (m z)) := funext hJ
      rw [this]
      exact hmh.sub hfm
    have hJval : (∫ z, J z ∂cylinderMeasure d T) =
        (∫ z, m z * hInner D f m τυ gυ z ∂cylinderMeasure d T) - Lf := by
      rw [hLf, ← integral_sub hmh hfm]
      exact integral_congr_ae (Eventually.of_forall hJ)
    refine ⟨hJint, fun ε hε => ?_⟩
    filter_upwards [hlimsup (ε / 2) (by linarith), hIlim.eventually (Iio_mem_nhds
      (by linarith : (0 : ℝ) < ε / 2)), hSle] with n h1 h2 h3
    change (∫ z, m z * halfMollify (Kn M P n) (hFun D f m τυ gυ) (cylinderSection d z)
      ∂cylinderMeasure d T) ≤ _ at h1
    have h2' : (∫ z, m z * IconvF D f m M P n gυ z ∂cylinderMeasure d T) < ε / 2 := h2
    have hJv : (∫ z, m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gυ z) (Real.toNNReal (m z))) ∂cylinderMeasure d T) =
        (∫ z, m z * hInner D f m τυ gυ z ∂cylinderMeasure d T) - Lf := hJval
    rw [hJv]
    linarith

end Assembly

end

end Papers.GomesUcer2026
