/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessTail
import AnalysisBase.BoundedVariation.HalfMollifierVitali

/-!
# `I_n → 0` in `L^{β'}(Q)` (`main.tex` 3628-3725)

* `tendsto_lintegral_IconvBF`: the tail, `∫ |Ĩ_n|^{β'} → 0` (dominated convergence);
* `tendsto_IconvAF_ae`: `I_n^A → 0` a.e.;
* `tendsto_lintegral_IconvAF`: `∫ |I_n^A|^{β'} → 0` by Vitali (a.e. convergence and the uniform
  `L^{qβ'}` bound, `lq_bound_hcAF`; library `tendsto_lintegral_weighted_of_lq` with the weight `1`
  applied to `|I_n^A|^{β'}`);
* `tendsto_lintegral_IconvF`: `∫ |I_n|^{β'} → 0`.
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

section Conv2

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {f : ℝ≥0 → ℝ} {m : Q d → ℝ} {gυ : Q d → E d}
  {τυ : SignedMeasure (Q d)} {υ : Q d → ℝ}

/-- **The tail `Ĩ_n → 0` in `L^{β'}`** (`hc2-leftover-converges-Lbeta'`). -/
theorem tendsto_lintegral_IconvBF {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1))
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) (M : Mollifiers d)
    (P : Step2Params d T τυ) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (|IconvBF D f m M P n z| ^ bp β)
      ∂cylinderMeasure d T) atTop (𝓝 0) := by
  have hT := D.hT
  have hbp := bp_gt_one D.hβ
  have hbp0 : 0 < bp β := by linarith
  obtain ⟨C', B, hC', hB, hIB⟩ := abs_IconvBF_le (D := D) (f := f) (m := m) (τυ := τυ) hc hfc
  set W : Q d → ℝ := tailW D m C' B c with hW
  have hWm : MemLp W (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := memLp_tailW C' B c hm
  set Bd : Q d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖W z‖ ^ bp β) with hBd
  have hint : Integrable (fun z => ‖W z‖ ^ bp β) (cylinderMeasure d T) := by
    have := hWm.integrable_norm_rpow (ENNReal.ofReal_pos.2 hbp0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hbp0.le] using this
  have hfin : ∫⁻ z, Bd z ∂cylinderMeasure d T ≠ ⊤ := hint.lintegral_lt_top.ne
  have hBdm : AEMeasurable Bd (cylinderMeasure d T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable
  set S : ℕ → Set (Q d) := fun n => {z | T - P.τ n ≤ z.1} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le measurable_const measurable_fst
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hpt : ∀ n, ∀ᵐ z ∂cylinderMeasure d T, ENNReal.ofReal (|IconvBF D f m M P n z| ^ bp β) ≤
      (S n).indicator Bd z := by
    intro n
    filter_upwards [hIB M P n] with z hz
    by_cases hzS : z ∈ S n
    · rw [indicator_of_mem hzS]
      rw [indicator_of_mem hzS] at hz
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hz.trans ?_) hbp0.le)
      exact (le_abs_self _).trans (le_of_eq (Real.norm_eq_abs _).symm)
    · rw [indicator_of_notMem hzS]
      rw [indicator_of_notMem hzS] at hz
      have : |IconvBF D f m M P n z| = 0 := le_antisymm hz (abs_nonneg _)
      rw [this, Real.zero_rpow hbp0.ne', ENNReal.ofReal_zero]
  have hdom : Tendsto (fun n => ∫⁻ z, (S n).indicator Bd z ∂cylinderMeasure d T) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := cylinderMeasure d T)
      (F := fun n z => (S n).indicator Bd z) (f := fun _ => (0 : ℝ≥0∞)) (bound := Bd)
      (fun n => hBdm.indicator (hSm n))
      (fun n => Eventually.of_forall fun z => indicator_le_self' (fun _ _ => zero_le) z) hfin ?_
    · simpa using this
    · filter_upwards [ht] with z hz
      have hev : ∀ᶠ n in atTop, z ∉ S n := by
        filter_upwards [P.τ_tendsto.eventually (gt_mem_nhds (by linarith [hz.2] :
          0 < T - z.1))] with n hn
        simp only [hS, mem_setOf_eq, not_le]
        linarith
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
      filter_upwards [hev] with n hn
      rw [indicator_of_notMem hn]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom (fun n => zero_le)
    (fun n => ?_)
  exact lintegral_mono_ae (hpt n)

/-- **`I_n^A → 0` a.e.**: `I_n^A = I_n` as soon as `τ_n < T - t`. -/
theorem tendsto_IconvAF_ae (M : Mollifiers d) (P : Step2Params d T τυ)
    (hbv : HasAnisotropicBV T υ gυ τυ) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T))
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) :
    ∀ᵐ z ∂cylinderMeasure d T,
      Tendsto (fun n => IconvAF D f m gυ M P n z) atTop (𝓝 0) := by
  have hT := D.hT
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [tendsto_IconvF_ae D f m M P hT hbv hg hA, ht] with z hI hz
  have hev : ∀ᶠ n in atTop, P.τ n < T - z.1 :=
    P.τ_tendsto.eventually (gt_mem_nhds (by linarith [hz.2]))
  refine hI.congr' ?_
  filter_upwards [hev] with n hn
  unfold IconvF IconvAF
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hkv : Kn M P n v = 0
  · simp [hkv]
  · obtain ⟨⟨hv0, hvτ⟩, -⟩ := halfKernel_eq_zero M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n) hkv
    have hlt : (shiftPt d z v).1 < T := by simp only [shiftPt]; linarith
    simp [hcAF, hlt]

/-- `I_n^A` is a.e. strongly measurable. -/
theorem aesm_IconvAF (hf : Continuous f) (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T)) (M : Mollifiers d)
    (P : Step2Params d T τυ) (n : ℕ) :
    AEStronglyMeasurable (fun z => IconvAF D f m gυ M P n z) (cylinderMeasure d T) := by
  have hF := aesm_hcAFm D hf hm hg
  have hG : AEStronglyMeasurable (fun p : Q d × (ℝ × E d) =>
      Kn M P n p.2 * hcAF D f m gυ p.1 (shiftPt d p.1 p.2))
      ((cylinderMeasure d T).prod volume) :=
    ((isHalfKernel_Kn (T := T) (τυ := τυ) M P n).continuous.measurable.comp
      measurable_snd).aestronglyMeasurable.mul hF
  exact hG.integral_prod_right' (f := fun p : Q d × (ℝ × E d) =>
    Kn M P n p.2 * hcAF D f m gυ p.1 (shiftPt d p.1 p.2))

/-- **`∫ |I_n^A|^{β'} → 0`** (Vitali, `main.tex` 3668-3725). -/
theorem tendsto_lintegral_IconvAF {c : ℝ} (hsep : SeparatedDeviation D f c)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (M : Mollifiers d)
    (P : Step2Params d T τυ) (hbv : HasAnisotropicBV T υ gυ τυ)
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (|IconvAF D f m gυ M P n z| ^ bp β)
      ∂cylinderMeasure d T) atTop (𝓝 0) := by
  have hβ := D.hβ
  have hbp := bp_gt_one hβ
  have hbp0 : 0 < bp β := by linarith
  have hc := hsep.1
  obtain ⟨K, hK, hb⟩ := lq_bound_hcAF D hsep hm hg
  have hc1 : 0 < c - 1 := by linarith
  have hq : 1 < c / (c - 1) := (one_lt_div hc1).2 (by linarith)
  have hfm : ∀ n, AEStronglyMeasurable (fun z => IconvAF D f m gυ M P n z)
      (cylinderMeasure d T) := fun n =>
    aesm_IconvAF D hsep.2.1 hm.aestronglyMeasurable hg.aestronglyMeasurable M P n
  have hcont : Continuous (fun x : ℝ => |x| ^ bp β) :=
    continuous_abs.rpow_const (fun _ => Or.inr hbp0.le)
  have key := tendsto_lintegral_weighted_of_lq (μ := cylinderMeasure d T) (m := fun _ => (1 : ℝ))
    (integrable_const _) (Eventually.of_forall fun _ => zero_le_one)
    (f := fun n z => |IconvAF D f m gυ M P n z| ^ bp β) (f₀ := fun _ => 0)
    (fun n => hcont.comp_aestronglyMeasurable (hfm n)) aestronglyMeasurable_const hq hK
    (fun n => by
      have h1 := hb (Kn M P n) (isHalfKernel_Kn (T := T) (τυ := τυ) M P n)
      refine le_trans (le_of_eq ?_) h1
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_one, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), mul_comm (bp β)]
      rfl)
    (by
      filter_upwards [tendsto_IconvAF_ae D M P hbv hg hA] with z hz
      have := (hcont.tendsto 0).comp hz
      have h0 : |(0 : ℝ)| ^ bp β = 0 := by simp [Real.zero_rpow hbp0.ne']
      rw [h0] at this
      exact this)
  simpa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using key

/-- **`∫ |I_n|^{β'} → 0`**: `I_n → 0` in `L^{β'}(Q)`. -/
theorem tendsto_lintegral_IconvF {c : ℝ} (hsep : SeparatedDeviation D f c)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (M : Mollifiers d)
    (P : Step2Params d T τυ) (hbv : HasAnisotropicBV T υ gυ τυ) (hT : 0 < T)
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (|IconvF D f m M P n gυ z| ^ bp β)
      ∂cylinderMeasure d T) atTop (𝓝 0) := by
  have hbp := bp_gt_one D.hβ
  have hsep' := hsep
  obtain ⟨hc, hfcont, hfb, -⟩ := hsep'
  have hc0 : 0 ≤ c := by linarith
  have hA' := tendsto_lintegral_IconvAF D hsep hm hg M P hbv hA
  have hB' := tendsto_lintegral_IconvBF D hc0 hfb hm M P (f := f) (τυ := τυ)
  have hsum : Tendsto (fun n => ENNReal.ofReal ((2 : ℝ) ^ (bp β - 1)) *
      ((∫⁻ z, ENNReal.ofReal (|IconvAF D f m gυ M P n z| ^ bp β) ∂cylinderMeasure d T) +
        ∫⁻ z, ENNReal.ofReal (|IconvBF D f m M P n z| ^ bp β) ∂cylinderMeasure d T))
      atTop (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (bp β - 1)) * (0 + 0))) :=
    ENNReal.Tendsto.const_mul (hA'.add hB') (Or.inr ENNReal.ofReal_ne_top)
  rw [add_zero, mul_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
    (fun n => ?_)
  have hae := IconvF_eq_add D hc0 hfcont hfb M P hT hbv hg hA n
  calc ∫⁻ z, ENNReal.ofReal (|IconvF D f m M P n gυ z| ^ bp β) ∂cylinderMeasure d T
      ≤ ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ (bp β - 1)) *
        (ENNReal.ofReal (|IconvAF D f m gυ M P n z| ^ bp β) +
          ENNReal.ofReal (|IconvBF D f m M P n z| ^ bp β)) ∂cylinderMeasure d T := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with z hz
        rw [hz, ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := rpow_add_le_two_pow hbp.le (abs_nonneg (IconvAF D f m gυ M P n z))
          (abs_nonneg (IconvBF D f m M P n z))
        exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (by linarith)).trans h1
    _ = _ := by
        have hmA : AEMeasurable (fun z => ENNReal.ofReal (|IconvAF D f m gυ M P n z| ^ bp β))
            (cylinderMeasure d T) :=
          ENNReal.measurable_ofReal.comp_aemeasurable
            (((continuous_abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ bp β))
              ).comp_aestronglyMeasurable
              (aesm_IconvAF D hfcont hm.aestronglyMeasurable hg.aestronglyMeasurable M P n)
              ).aemeasurable)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmA]

end Conv2

end

end Papers.GomesUcer2026
