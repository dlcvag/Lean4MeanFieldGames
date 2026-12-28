/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Bound

/-!
# Step 2: the uniform `L^q(m)` bound of `I_n`

Gomes and Üçer, `main.tex` 2540-2570 (`mollification-Lqm-bound-pre.calculation`,
`mollification-Lqm-bound-calculation`): for every half kernel `K` (in particular `K_n`),
`∫ m(z) |∫ K(v) h^c(z + v; z) dv|^q dz ≤ C` with `C` independent of `K`, `q = c/(c-1) > 1`.

* `lintegral_psi1_shift_le`: the shifted term, `∫ m(z) (|Dυ(z + v)|^α + V(z + v)) dz ≤ C + C_Y`
  for `v = (s, y)` with `0 ≤ s ≤ T`, by `AdmissibleBV.shift` and Young's inequality
  (`V ∈ L^{β'}`, `m ∈ L^β`);
* `lq_bound_hcA`: the uniform bound.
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

section Shift

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- Young's inequality in `ℝ≥0∞`. -/
theorem ofReal_mul_le_young {a b p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal (|a| ^ p / p + |b| ^ q / q) := by
  by_cases ha : a ≤ 0
  · rw [ENNReal.ofReal_of_nonpos ha, zero_mul]; exact zero_le
  by_cases hb : b ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hb, mul_zero]; exact zero_le
  replace ha := not_le.1 ha
  replace hb := not_le.1 hb
  rw [← ENNReal.ofReal_mul ha.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.young_inequality_of_nonneg ha.le hb.le hpq
  rwa [abs_of_pos ha, abs_of_pos hb]

/-- `Ψ₁(z') = |Dυ*(z')|^α + V(z')` on `(0,T)`, `0` elsewhere. -/
def psi1 (gυ : Q d → E d) (z' : Q d) : ℝ≥0∞ :=
  ENNReal.ofReal (extendTerminal T (fun w => ‖gυ w‖ ^ α + D.V w) (fun _ => 0) z')

/-- `Ψ₂(z) = V(z)`. -/
def psi2 (z : Q d) : ℝ≥0∞ := ENNReal.ofReal (D.V z)

/-- The Young constant. -/
def youngConst (m : Q d → ℝ) : ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (|m z| ^ β / β) ∂cylinderMeasure d T) +
    ∫⁻ z, ENNReal.ofReal (|D.V z| ^ bp β / bp β) ∂cylinderMeasure d T

theorem youngConst_ne_top {m : Q d → ℝ} (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    youngConst D m ≠ ⊤ := by
  have hβ := D.hβ
  have hβ0 : 0 < β := by linarith
  have hbp1 := bp_gt_one hβ
  have h1 : Integrable (fun z => |m z| ^ β) (cylinderMeasure d T) := by
    have := hm.integrable_norm_rpow (ENNReal.ofReal_pos.2 hβ0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hβ0.le] using this
  have h2 : Integrable (fun z => |D.V z| ^ bp β) (cylinderMeasure d T) := by
    have hbp0 : 0 < bp β := by linarith
    have := D.potential.integrable_norm_rpow (ENNReal.ofReal_pos.2 hbp0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hbp0.le] using this
  unfold youngConst
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · refine ne_top_of_le_ne_top h1.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
    exact ENNReal.ofReal_le_ofReal (div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hβ.le)
  · refine ne_top_of_le_ne_top h2.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
    exact ENNReal.ofReal_le_ofReal (div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hbp1.le)

/-- **The shifted term** (`main.tex` 2552-2557): for `0 ≤ s ≤ T` and `y ∈ 𝕋ᵈ`,
`∫ m(z) Ψ₁(t + s, x + y) dz ≤ C + C_Y`. -/
theorem lintegral_psi1_shift_le {m : Q d → ℝ}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmae : AEStronglyMeasurable m (cylinderMeasure d T)) {gυ : Q d → E d} {C : ℝ}
    (hshift : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : UnitAddTorus (Fin d),
      Integrable (fun z => m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) ∧
      (∫ z, m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (y : UnitAddTorus (Fin d)) :
    ∫⁻ z, ENNReal.ofReal (m z) * psi1 D gυ (z.1 + s, z.2 + y) ∂cylinderMeasure d T ≤
      ENNReal.ofReal C + youngConst D m := by
  have hs0 := hs.1
  have hβ := D.hβ
  have hconj : β.HolderConjugate (bp β) := Real.HolderConjugate.conjExponent hβ
  set S : Set (Q d) := {z | z.1 < T - s} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_fst measurable_const
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have ha : ∀ᵐ z ∂cylinderMeasure d T, ENNReal.ofReal (m z) * psi1 D gυ (z.1 + s, z.2 + y) =
      S.indicator (fun z => ENNReal.ofReal (m z) *
        ENNReal.ofReal (‖gυ (z.1 + s, z.2 + y)‖ ^ α + D.V (z.1 + s, z.2 + y))) z := by
    filter_upwards [ht] with z hz
    by_cases h : z.1 < T - s
    · have h1 : 0 < (z.1 + s, z.2 + y).1 := by simp only; linarith [hz.1]
      have h2 : (z.1 + s, z.2 + y).1 < T := by simp only; linarith
      simp only [indicator, hS, mem_setOf_eq, h, if_true, psi1,
        extendTerminal_of_mem h1 h2]
    · have h2 : T ≤ (z.1 + s, z.2 + y).1 := by simp only; linarith
      simp [indicator, hS, h, psi1, extendTerminal_of_ge D.hT h2]
  have hmT : cylinderMeasure d (T - s) ≤ cylinderMeasure d T := cylinderMeasure_sub_le hs0
  have hm0' : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ m z := ae_mono hmT hm0
  obtain ⟨hI, hC⟩ := hshift s hs y
  calc ∫⁻ z, ENNReal.ofReal (m z) * psi1 D gυ (z.1 + s, z.2 + y) ∂cylinderMeasure d T
      = ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (m z) *
        ENNReal.ofReal (‖gυ (z.1 + s, z.2 + y)‖ ^ α + D.V (z.1 + s, z.2 + y))) z
          ∂cylinderMeasure d T := lintegral_congr_ae ha
    _ = ∫⁻ z in S, ENNReal.ofReal (m z) *
        ENNReal.ofReal (‖gυ (z.1 + s, z.2 + y)‖ ^ α + D.V (z.1 + s, z.2 + y))
          ∂cylinderMeasure d T := lintegral_indicator hSm _
    _ = ∫⁻ z, ENNReal.ofReal (m z) *
        ENNReal.ofReal (‖gυ (z.1 + s, z.2 + y)‖ ^ α + D.V (z.1 + s, z.2 + y))
          ∂cylinderMeasure d (T - s) := by rw [hS, cylinderMeasure_sub_eq hs0]
    _ ≤ ∫⁻ z, (ENNReal.ofReal (m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α) +
        (ENNReal.ofReal (|m z| ^ β / β) + ENNReal.ofReal
          (|D.V (z.1 + s, z.2 + y)| ^ bp β / bp β))) ∂cylinderMeasure d (T - s) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hm0'] with z hz
        have h1 : ENNReal.ofReal (‖gυ (z.1 + s, z.2 + y)‖ ^ α + D.V (z.1 + s, z.2 + y)) ≤
            ENNReal.ofReal (‖gυ (z.1 + s, z.2 + y)‖ ^ α) +
              ENNReal.ofReal (D.V (z.1 + s, z.2 + y)) := ENNReal.ofReal_add_le
        calc ENNReal.ofReal (m z) * ENNReal.ofReal
              (‖gυ (z.1 + s, z.2 + y)‖ ^ α + D.V (z.1 + s, z.2 + y))
            ≤ ENNReal.ofReal (m z) * (ENNReal.ofReal (‖gυ (z.1 + s, z.2 + y)‖ ^ α) +
              ENNReal.ofReal (D.V (z.1 + s, z.2 + y))) := by gcongr
          _ = ENNReal.ofReal (m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α) +
              ENNReal.ofReal (m z) * ENNReal.ofReal (D.V (z.1 + s, z.2 + y)) := by
              rw [mul_add, ENNReal.ofReal_mul hz]
          _ ≤ _ := by
              gcongr
              refine (ofReal_mul_le_young hconj).trans ?_
              exact ENNReal.ofReal_add_le
    _ = (∫⁻ z, ENNReal.ofReal (m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α) ∂cylinderMeasure d (T - s)) +
        ∫⁻ z, (ENNReal.ofReal (|m z| ^ β / β) + ENNReal.ofReal
          (|D.V (z.1 + s, z.2 + y)| ^ bp β / bp β)) ∂cylinderMeasure d (T - s) :=
        lintegral_add_left' hI.aemeasurable.ennreal_ofReal _
    _ ≤ ENNReal.ofReal C + youngConst D m := by
        refine add_le_add ?_ ?_
        · rw [← ofReal_integral_eq_lintegral_ofReal hI (by
            filter_upwards [hm0'] with z hz
            exact mul_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _))]
          exact ENNReal.ofReal_le_ofReal hC
        · have hmae' : AEMeasurable (fun z => ENNReal.ofReal (|m z| ^ β / β))
              (cylinderMeasure d (T - s)) :=
            (ENNReal.measurable_ofReal.comp_aemeasurable
              ((hmae.norm.aemeasurable.pow_const β).div_const β)).mono_measure hmT
          rw [lintegral_add_left' hmae']
          unfold youngConst
          refine add_le_add (lintegral_mono' hmT le_rfl) ?_
          exact lintegral_translate_le (T := T) hs0 y
            (fun z' => ENNReal.ofReal (|D.V z'| ^ bp β / bp β))

theorem devConst_nonneg (hR : HighestOrderFree D) {c : ℝ} (hc : 1 < c) {B L M : ℝ} (hB : 0 ≤ B)
    (hL : 0 ≤ L) : 0 ≤ devConst D hR c B L M := by
  unfold devConst
  have : 0 < hR.R (Real.toNNReal M + Real.toNNReal M) := by
    have := hR.R_ge_one (Real.toNNReal M + Real.toNNReal M); linarith
  refine mul_nonneg (Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _) ?_
  have : 0 ≤ 2 ^ (α - 1) * ((B + B) ^ α + L ^ α) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hL _))
  have h2 : (0 : ℝ) ≤ 2 ^ α := Real.rpow_nonneg (by norm_num) _
  linarith

/-- **The uniform `L^q(m)` bound** (`mollification-Lqm-bound-calculation`, `main.tex` 2545-2570):
there are `q > 1` and a finite constant bounding, for every half kernel `k`,
`∫ m(z) |∫ k(v) h^c(z + v; z) dv|^q dz` (first branch `hcA` of `h^c`). -/
theorem lq_bound_hcA (hR : HighestOrderFree D) {m : Q d → ℝ}
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {gυ : Q d → E d}
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) {C : ℝ}
    (hshift : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : UnitAddTorus (Fin d),
      Integrable (fun z => m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) ∧
      (∫ z, m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C)
    {ℓ : Q d → E d} (hℓ : AEStronglyMeasurable ℓ (cylinderMeasure d T)) {L : ℝ} (hL : 0 ≤ L)
    (hℓb : ∀ z, ‖ℓ z‖ ≤ L) {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) :
    ∃ q : ℝ, 1 < q ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ k : ℝ × E d → ℝ, IsHalfKernel T k →
      ∫⁻ z, ENNReal.ofReal (m z) *
        ENNReal.ofReal (|∫ v, k v * hcA D ℓ gυ μt z (shiftPt d z v)| ^ q)
          ∂cylinderMeasure d T ≤ K := by
  have hT := D.hT
  obtain ⟨c, hc, hdev⟩ := deviation_quadruple D hR
  have hc1 : 0 < c - 1 := by linarith
  have hq : 1 < c / (c - 1) := (one_lt_div hc1).2 (by linarith)
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  set Cd := devConst D hR c B L M with hCd
  have hCd0 : 0 ≤ Cd := devConst_nonneg D hR hc hB0 hL
  have hYne := youngConst_ne_top D hm
  refine ⟨c / (c - 1), hq, ENNReal.ofReal Cd * (ENNReal.ofReal C + youngConst D m) +
    ENNReal.ofReal Cd * youngConst D m, ?_, fun k hk => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hYne⟩),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYne⟩
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hkm := hk.measurable_ofReal
  have hk1 := hk.lintegral_ofReal_eq_one
  -- measurability
  have hF := aesm_hcAm D hT hg.aestronglyMeasurable hℓ hμt
  have hu : AEStronglyMeasurable (fun w => ‖gυ w‖ ^ α + D.V w) (cylinderMeasure d T) :=
    ((hg.aestronglyMeasurable.norm.aemeasurable.pow_const α).add
      D.potential.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hΨ₁ : AEMeasurable ((fun z' => ENNReal.ofReal Cd * psi1 D gυ z') ∘ liftMap d) volume := by
    have h1 := aemeasurable_liftMap (d := d)
      (aestronglyMeasurable_extendTerminal hT hu
        (measurable_const : Measurable (fun _ : UnitAddTorus (Fin d) => (0 : ℝ)))).aemeasurable
    exact (ENNReal.measurable_ofReal.comp_aemeasurable h1).const_mul _
  have hΨ₂ : AEMeasurable (fun z => ENNReal.ofReal Cd * psi2 D z) (cylinderMeasure d T) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      D.potential.aestronglyMeasurable.aemeasurable).const_mul _
  -- domination
  have hdom : ∀ᵐ z ∂cylinderMeasure d T, ∀ᵐ v ∂(volume : Measure (ℝ × E d)), k v ≠ 0 →
      ENNReal.ofReal (|hcAm D ℓ gυ μt (z, v)| ^ (c / (c - 1))) ≤
        ENNReal.ofReal Cd * psi1 D gυ (shiftPt d z v) + ENNReal.ofReal Cd * psi2 D z := by
    filter_upwards [hdev, ht, D.potential_one] with z hz hz1 hVz
    have hP : ∀ᵐ z' ∂cylinderMeasure d T, 1 ≤ D.V z' ∧ ∀ (p₁ p₂ : E d) (m₁ m₂ : ℝ≥0),
        |D.H z p₁ m₁ - D.H z' p₂ m₂| ≤ c * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖) *
          (‖p₁‖ ^ α + ‖p₂‖ ^ α + D.V z + D.V z') ^ (1 - 1 / c) := by
      filter_upwards [hz, D.potential_one] with z' h1 h2 using ⟨h2, h1⟩
    filter_upwards [ae_shiftPt_of_ae hP z] with v hv hkv
    have hv1 := (hk.supp_time v hkv).1
    rw [hcAm_eq D ℓ gυ μt hT z v hz1.1 hv1]
    by_cases hlt : (shiftPt d z v).1 < T
    · have hpos : 0 < (shiftPt d z v).1 := by
        simp only [shiftPt]; linarith [hz1.1]
      obtain ⟨hV', hdev'⟩ := hv ⟨hpos, hlt⟩
      have := hcA_rpow_le D hR hc hB0 hL hB (gυ := gυ) hℓb hμM z (shiftPt d z v) hVz hV' hdev'
      have e1 : psi1 D gυ (shiftPt d z v) = ENNReal.ofReal
          (‖gυ (shiftPt d z v)‖ ^ α + D.V (shiftPt d z v)) := by
        simp only [psi1, extendTerminal_of_mem hpos hlt]
      have hg0 : 0 ≤ ‖gυ (shiftPt d z v)‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
      have hV0 : 0 ≤ D.V z := by linarith
      have hV0' : 0 ≤ D.V (shiftPt d z v) := by linarith
      rw [e1]
      simp only [psi2]
      rw [← ENNReal.ofReal_mul hCd0, ← ENNReal.ofReal_mul hCd0, ← ENNReal.ofReal_add
        (mul_nonneg hCd0 (add_nonneg hg0 hV0')) (mul_nonneg hCd0 hV0)]
      refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
      ring
    · have : hcA D ℓ gυ μt z (shiftPt d z v) = 0 := by simp [hcA, hlt]
      rw [this, abs_zero, Real.zero_rpow (by positivity), ENNReal.ofReal_zero]
      exact zero_le
  have hmae : AEMeasurable (fun z => ENNReal.ofReal (m z)) (cylinderMeasure d T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hm.aestronglyMeasurable.aemeasurable
  have key := lintegral_mul_rpow_halfMollify_le (T := T) (q := c / (c - 1)) hq (k := k) hk
    (m := fun z => ENNReal.ofReal (m z)) hmae (fun z => ENNReal.ofReal_ne_top)
    (F := hcAm D ℓ gυ μt) hF (Ψ₁ := fun z' => ENNReal.ofReal Cd * psi1 D gυ z') hΨ₁
    (Ψ₂ := fun z => ENNReal.ofReal Cd * psi2 D z) hΨ₂ hdom
  have hconv : ∀ᵐ z ∂cylinderMeasure d T,
      (∫ v, k v * hcAm D ℓ gυ μt (z, v)) = ∫ v, k v * hcA D ℓ gυ μt z (shiftPt d z v) := by
    filter_upwards [ht] with z hz
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hkv : k v = 0
    · simp [hkv]
    · simp only [hcAm_eq D ℓ gυ μt hT z v hz.1 (hk.supp_time v hkv).1]
  have b1 : (∫⁻ v, ENNReal.ofReal (k v) * ∫⁻ z, ENNReal.ofReal (m z) *
      (ENNReal.ofReal Cd * psi1 D gυ (shiftPt d z v)) ∂cylinderMeasure d T) ≤
      ENNReal.ofReal Cd * (ENNReal.ofReal C + youngConst D m) := by
    calc (∫⁻ v, ENNReal.ofReal (k v) * ∫⁻ z, ENNReal.ofReal (m z) *
        (ENNReal.ofReal Cd * psi1 D gυ (shiftPt d z v)) ∂cylinderMeasure d T)
        ≤ ∫⁻ v, ENNReal.ofReal (k v) *
          (ENNReal.ofReal Cd * (ENNReal.ofReal C + youngConst D m)) := by
          refine lintegral_mono fun v => ?_
          by_cases hkv : k v = 0
          · simp [hkv]
          · refine mul_le_mul' le_rfl ?_
            obtain ⟨hs0, hsT⟩ := hk.supp_time v hkv
            have h1 := lintegral_psi1_shift_le D hm0 hm.aestronglyMeasurable hshift
              (s := v.1) ⟨hs0, hsT⟩ (torusQuotient d v.2)
            simp_rw [shiftPt_eq_add]
            calc ∫⁻ z, ENNReal.ofReal (m z) * (ENNReal.ofReal Cd *
                  psi1 D gυ (z.1 + v.1, z.2 + torusQuotient d v.2)) ∂cylinderMeasure d T
                = ENNReal.ofReal Cd * ∫⁻ z, ENNReal.ofReal (m z) *
                  psi1 D gυ (z.1 + v.1, z.2 + torusQuotient d v.2) ∂cylinderMeasure d T := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  refine lintegral_congr fun z => ?_
                  ring
              _ ≤ _ := mul_le_mul' le_rfl h1
      _ = _ := by rw [lintegral_mul_const _ hkm, hk1, one_mul]
  have b2 : (∫⁻ z, ENNReal.ofReal (m z) * (ENNReal.ofReal Cd * psi2 D z)
      ∂cylinderMeasure d T) ≤ ENNReal.ofReal Cd * youngConst D m := by
    have hconj : β.HolderConjugate (bp β) := Real.HolderConjugate.conjExponent D.hβ
    have hmae' : AEMeasurable (fun z => ENNReal.ofReal (|m z| ^ β / β)) (cylinderMeasure d T) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hm.aestronglyMeasurable.norm.aemeasurable.pow_const β).div_const β)
    calc ∫⁻ z, ENNReal.ofReal (m z) * (ENNReal.ofReal Cd * psi2 D z) ∂cylinderMeasure d T
        = ENNReal.ofReal Cd * ∫⁻ z, ENNReal.ofReal (m z) * psi2 D z ∂cylinderMeasure d T := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z => ?_
          ring
      _ ≤ ENNReal.ofReal Cd * youngConst D m := by
          refine mul_le_mul' le_rfl ?_
          unfold youngConst
          rw [← lintegral_add_left' hmae']
          refine lintegral_mono fun z => ?_
          exact (ofReal_mul_le_young hconj).trans ENNReal.ofReal_add_le
  calc ∫⁻ z, ENNReal.ofReal (m z) *
        ENNReal.ofReal (|∫ v, k v * hcA D ℓ gυ μt z (shiftPt d z v)| ^ (c / (c - 1)))
          ∂cylinderMeasure d T
      = ∫⁻ z, ENNReal.ofReal (m z) *
        ENNReal.ofReal (|∫ v, k v * hcAm D ℓ gυ μt (z, v)| ^ (c / (c - 1)))
          ∂cylinderMeasure d T := by
        refine lintegral_congr_ae ?_
        filter_upwards [hconv] with z hz
        rw [hz]
    _ ≤ _ := key.trans (add_le_add b1 b2)

end Shift

end

end Papers.GomesUcer2026
