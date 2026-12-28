/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessLq
import Papers.GomesUcer2026.UniquenessSeparated
import Papers.GomesUcer2026.StrongStep2Meas

/-!
# The uniform `L^{qβ'}` bound of `I_n^A`: measurability and assembly

Gomes and Üçer, `main.tex` 3668-3725 (`mollification-Lqbeta'-bound-calculation`):
`lq_bound_hcAF`, for every half kernel `k`,
`∫ |∫ k(v) h^{c,A}(z+v; z) dv|^{qβ'} dz ≤ K` with `K` independent of `k`
(library `lintegral_mul_rpow_halfMollify_le` with the weight `1`, then `lintegral_translate_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation
open AnalysisBase.Sobolev.CylinderGluing (cylinderMeasure_sub_le cylinderMeasure_sub_eq)

namespace Papers.GomesUcer2026

noncomputable section

section Lq2

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {f : ℝ≥0 → ℝ} {m : Q d → ℝ} {gυ : Q d → E d}

/-- `hcAF` on the product, as a function of `(z, v)`. -/
theorem aesm_hcAFm (hf : Continuous f) (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun w : Q d × (ℝ × E d) => hcAF D f m gυ w.1 (shiftPt d w.1 w.2))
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
  have hS : MeasurableSet {w : Q d × (ℝ × E d) | w.1.1 + w.2.1 < T} :=
    measurableSet_lt ((measurable_fst.comp measurable_fst).add
      (measurable_fst.comp measurable_snd)) measurable_const
  have e : (fun w : Q d × (ℝ × E d) => hcAF D f m gυ w.1 (shiftPt d w.1 w.2)) =
      {w : Q d × (ℝ × E d) | w.1.1 + w.2.1 < T}.indicator (fun w =>
        D.H w.1 (gradExtV D gυ (shiftPt d w.1 w.2)) (Real.toNNReal (m w.1)) +
          f (Real.toNNReal (m w.1)) - EFun D f m gυ (shiftPt d w.1 w.2)) := by
    funext w
    by_cases h : w.1.1 + w.2.1 < T
    · simp [hcAF, hcFunF, indicator, h, shiftPt]
    · simp [hcAF, indicator, h, shiftPt]
  rw [e]
  exact ((hHm.add hfm).sub hB).indicator hS

theorem extend_PhiFun_nonneg (z : Q d) :
    0 ≤ extendTerminal T (PhiFun D m gυ) (fun _ => 0) z := by
  unfold extendTerminal PhiFun
  split_ifs
  · exact le_rfl
  · exact add_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
  · exact le_rfl

/-- Translating the extension: for `0 ≤ s ≤ T`,
`∫_{Q_T} ext Φ (t + s, x + y) ≤ ∫_{Q_T} Φ`. -/
theorem lintegral_shift_ext_le (hT : 0 < T) (Φ : Q d → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (y : UnitAddTorus (Fin d)) :
    ∫⁻ z, ENNReal.ofReal (extendTerminal T Φ (fun _ => 0) (z.1 + s, z.2 + y))
        ∂cylinderMeasure d T ≤ ∫⁻ w, ENNReal.ofReal (Φ w) ∂cylinderMeasure d T := by
  set S : Set (Q d) := {z | z.1 < T - s} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_fst measurable_const
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have ha : ∀ᵐ z ∂cylinderMeasure d T,
      ENNReal.ofReal (extendTerminal T Φ (fun _ => 0) (z.1 + s, z.2 + y)) =
        S.indicator (fun z => ENNReal.ofReal (Φ (z.1 + s, z.2 + y))) z := by
    filter_upwards [ht] with z hz
    by_cases h : z.1 < T - s
    · have h1 : 0 < (z.1 + s, z.2 + y).1 := by simp only; linarith [hz.1, hs.1]
      have h2 : (z.1 + s, z.2 + y).1 < T := by simp only; linarith
      simp only [indicator, hS, mem_setOf_eq, h, if_true, extendTerminal_of_mem h1 h2]
    · have h2 : T ≤ (z.1 + s, z.2 + y).1 := by simp only; linarith
      simp [indicator, hS, h, extendTerminal_of_ge hT h2]
  calc ∫⁻ z, ENNReal.ofReal (extendTerminal T Φ (fun _ => 0) (z.1 + s, z.2 + y))
        ∂cylinderMeasure d T
      = ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (Φ (z.1 + s, z.2 + y))) z
          ∂cylinderMeasure d T := lintegral_congr_ae ha
    _ = ∫⁻ z in S, ENNReal.ofReal (Φ (z.1 + s, z.2 + y)) ∂cylinderMeasure d T :=
        lintegral_indicator hSm _
    _ = ∫⁻ z, ENNReal.ofReal (Φ (z.1 + s, z.2 + y)) ∂cylinderMeasure d (T - s) := by
        rw [hS, cylinderMeasure_sub_eq hs.1]
    _ ≤ ∫⁻ w, ENNReal.ofReal (Φ w) ∂cylinderMeasure d T :=
        lintegral_translate_le hs.1 y (fun w => ENNReal.ofReal (Φ w))

/-- **The uniform `L^{qβ'}` bound** (`mollification-Lqbeta'-bound-calculation`,
`main.tex` 3668-3725): for every half kernel `k`, with `q = c/(c-1)`,
`∫ |∫ k(v) h^{c,A}(z+v; z) dv|^{qβ'} dz ≤ K`. -/
theorem lq_bound_hcAF {c : ℝ} (hsep : SeparatedDeviation D f c)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ k : ℝ × E d → ℝ, IsHalfKernel T k →
      ∫⁻ z, ENNReal.ofReal (|∫ v, k v * hcAF D f m gυ z (shiftPt d z v)| ^
        (c / (c - 1) * bp β)) ∂cylinderMeasure d T ≤ K := by
  obtain ⟨hc, hfc, -, hdevz⟩ := hsep
  have hT := D.hT
  have hα := D.hα
  have hβ := D.hβ
  have hbp := bp_gt_one hβ
  set Cq : ℝ := lqConst (β := β) c with hCq
  have hCq0 : 0 ≤ Cq := by
    rw [hCq]; unfold lqConst
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
  have hc1 : 0 < c - 1 := by linarith
  have hr : 1 < c / (c - 1) * bp β := by
    have h1 : 1 < c / (c - 1) := (one_lt_div hc1).2 (by linarith)
    nlinarith
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hbp0 : 0 < bp β := by linarith
  -- integrability of `Φ`
  have hgα : Integrable (fun z => ‖gυ z‖ ^ α) (cylinderMeasure d T) := by
    have := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hα0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hα0.le] using this
  have hmβ : Integrable (fun z => |m z| ^ β) (cylinderMeasure d T) := by
    have := hm.integrable_norm_rpow (ENNReal.ofReal_pos.2 hβ0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hβ0.le] using this
  have hVb : Integrable (fun z => |D.V z| ^ bp β) (cylinderMeasure d T) := by
    have := D.potential.integrable_norm_rpow (ENNReal.ofReal_pos.2 hbp0).ne'
      ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hbp0.le] using this
  have hΦint : Integrable (PhiFun D m gυ) (cylinderMeasure d T) := (hgα.add hmβ).add hVb
  have hΦ2int : Integrable (PhiTwo D m) (cylinderMeasure d T) := hmβ.add hVb
  have hE1 : ∫⁻ w, ENNReal.ofReal (PhiFun D m gυ w) ∂cylinderMeasure d T ≠ ⊤ :=
    (hΦint.lintegral_lt_top).ne
  have hE2 : ∫⁻ z, ENNReal.ofReal (PhiTwo D m z) ∂cylinderMeasure d T ≠ ⊤ :=
    (hΦ2int.lintegral_lt_top).ne
  refine ⟨ENNReal.ofReal Cq * ∫⁻ w, ENNReal.ofReal (PhiFun D m gυ w) ∂cylinderMeasure d T +
    ENNReal.ofReal Cq * ∫⁻ z, ENNReal.ofReal (PhiTwo D m z) ∂cylinderMeasure d T,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE1,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE2⟩, fun k hk => ?_⟩
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hkm := hk.measurable_ofReal
  have hk1 := hk.lintegral_ofReal_eq_one
  have hF := aesm_hcAFm D hfc hm.aestronglyMeasurable hg.aestronglyMeasurable
  have hu : AEStronglyMeasurable (PhiFun D m gυ) (cylinderMeasure d T) := hΦint.aestronglyMeasurable
  have hΨ₁ : AEMeasurable ((fun z' => ENNReal.ofReal Cq * ENNReal.ofReal
      (extendTerminal T (PhiFun D m gυ) (fun _ => 0) z')) ∘ liftMap d) volume := by
    have h1 := aemeasurable_liftMap (d := d)
      (aestronglyMeasurable_extendTerminal hT hu
        (measurable_const : Measurable (fun _ : UnitAddTorus (Fin d) => (0 : ℝ)))).aemeasurable
    exact (ENNReal.measurable_ofReal.comp_aemeasurable h1).const_mul _
  have hΨ₂ : AEMeasurable (fun z => ENNReal.ofReal Cq * ENNReal.ofReal (PhiTwo D m z))
      (cylinderMeasure d T) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hΦ2int.aestronglyMeasurable.aemeasurable
      ).const_mul _
  have hdom : ∀ᵐ z ∂cylinderMeasure d T, ∀ᵐ v ∂(volume : Measure (ℝ × E d)), k v ≠ 0 →
      ENNReal.ofReal (|hcAF D f m gυ z (shiftPt d z v)| ^ (c / (c - 1) * bp β)) ≤
        ENNReal.ofReal Cq * ENNReal.ofReal
          (extendTerminal T (PhiFun D m gυ) (fun _ => 0) (shiftPt d z v)) +
        ENNReal.ofReal Cq * ENNReal.ofReal (PhiTwo D m z) := by
    filter_upwards [hdevz, ht, D.potential_one] with z hz hz1 hVz
    have hP : ∀ᵐ z' ∂cylinderMeasure d T, 1 ≤ D.V z' ∧ ∀ (p : E d) (m₁ m₂ : ℝ≥0),
        |D.H z p m₁ + f m₁ - D.H z' p m₂ - f m₂| ≤
          c * (‖p‖ ^ (α * (β - 1) / β) + (m₁ : ℝ) ^ (β - 1) + (m₂ : ℝ) ^ (β - 1) + D.V z +
            D.V z') ^ (1 - 1 / c) := by
      filter_upwards [hz, D.potential_one] with z' h1 h2 using ⟨h2, h1⟩
    filter_upwards [ae_shiftPt_of_ae hP z] with v hv hkv
    have hv1 := (hk.supp_time v hkv).1
    have hpos : 0 < (shiftPt d z v).1 := by
      simp only [shiftPt]; linarith [hz1.1]
    by_cases hlt : (shiftPt d z v).1 < T
    · obtain ⟨hV', hdev'⟩ := hv ⟨hpos, hlt⟩
      have := hcAF_rpow_le (f := f) (m := m) (gυ := gυ) hc z (shiftPt d z v) hpos hVz hV' hdev'
      have h0 := extend_PhiFun_nonneg (D := D) (m := m) (gυ := gυ) (shiftPt d z v)
      have h2 : 0 ≤ PhiTwo D m z :=
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [← ENNReal.ofReal_mul hCq0, ← ENNReal.ofReal_mul hCq0,
        ← ENNReal.ofReal_add (mul_nonneg hCq0 h0) (mul_nonneg hCq0 h2)]
      refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
      ring
    · have : hcAF D f m gυ z (shiftPt d z v) = 0 := by simp [hcAF, hlt]
      rw [this, abs_zero, Real.zero_rpow (by linarith : c / (c - 1) * bp β ≠ 0),
        ENNReal.ofReal_zero]
      exact zero_le
  have key := lintegral_mul_rpow_halfMollify_le (T := T) (q := c / (c - 1) * bp β) hr (k := k) hk
    (m := fun _ => (1 : ℝ≥0∞)) aemeasurable_const (fun _ => ENNReal.one_ne_top)
    (F := fun w : Q d × (ℝ × E d) => hcAF D f m gυ w.1 (shiftPt d w.1 w.2)) hF
    (Ψ₁ := fun z' => ENNReal.ofReal Cq * ENNReal.ofReal
      (extendTerminal T (PhiFun D m gυ) (fun _ => 0) z')) hΨ₁
    (Ψ₂ := fun z => ENNReal.ofReal Cq * ENNReal.ofReal (PhiTwo D m z)) hΨ₂ hdom
  simp only [one_mul] at key
  have b1 : (∫⁻ v, ENNReal.ofReal (k v) * ∫⁻ z, ENNReal.ofReal Cq * ENNReal.ofReal
      (extendTerminal T (PhiFun D m gυ) (fun _ => 0) (shiftPt d z v)) ∂cylinderMeasure d T) ≤
      ENNReal.ofReal Cq * ∫⁻ w, ENNReal.ofReal (PhiFun D m gυ w) ∂cylinderMeasure d T := by
    calc (∫⁻ v, ENNReal.ofReal (k v) * ∫⁻ z, ENNReal.ofReal Cq * ENNReal.ofReal
          (extendTerminal T (PhiFun D m gυ) (fun _ => 0) (shiftPt d z v)) ∂cylinderMeasure d T)
        ≤ ∫⁻ v, ENNReal.ofReal (k v) *
          (ENNReal.ofReal Cq * ∫⁻ w, ENNReal.ofReal (PhiFun D m gυ w) ∂cylinderMeasure d T) := by
          refine lintegral_mono fun v => ?_
          by_cases hkv : k v = 0
          · simp [hkv]
          · refine mul_le_mul' le_rfl ?_
            obtain ⟨hs0, hsT⟩ := hk.supp_time v hkv
            have h1 := lintegral_shift_ext_le hT (PhiFun D m gυ) (s := v.1) ⟨hs0, hsT⟩
              (torusQuotient d v.2)
            simp_rw [shiftPt_eq_add]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl h1
      _ = _ := by rw [lintegral_mul_const _ hkm, hk1, one_mul]
  have b2 : (∫⁻ z, ENNReal.ofReal Cq * ENNReal.ofReal (PhiTwo D m z) ∂cylinderMeasure d T) =
      ENNReal.ofReal Cq * ∫⁻ z, ENNReal.ofReal (PhiTwo D m z) ∂cylinderMeasure d T :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  exact key.trans (add_le_add b1 b2.le)


end Lq2

end

end Papers.GomesUcer2026
