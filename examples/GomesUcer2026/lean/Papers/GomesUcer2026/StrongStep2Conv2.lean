/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Conv
import AnalysisBase.BoundedVariation.HalfMollifierVitali

/-!
# Step 2: `I_n → H(Dυ, μ) - H(Dυ + ℓ, μ)` in `L¹(m)` (`mhc-lim`, first part)

Gomes and Üçer, `main.tex` 2457-2540:

* `HJBContext`: the data and bounds of the proof (`m ∈ L^β`, `Dυ ∈ L^α` with
  `sup ∫ m |Dυ(· + s, · + y)|^α < ∞`, `ℓ`, `μ` bounded);
* `IconvA`, `IconvB`: the first branch `t' < T` and the tail `t' ≥ T` of `I_n`;
* `tendsto_IconvA_ae`: `I_n - Ĩ_n → H(Dυ, μ) - H(Dυ + ℓ, μ)` a.e. (`I.n-converges-ae`);
* `tendsto_IconvA_L1`: the same in `L¹(Q, m)` (Vitali, with `lq_bound_hcA`).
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
  (D : Data d T α β b g)

/-- The data and bounds used in the proof of `lem:hjb-limsup`: a density `m ∈ L^β`, `m ≥ 0`;
`Dυ ∈ L^α` with the shifted energy bound of `AdmissibleBV.shift`; `ℓ` and `μ` bounded. -/
structure HJBContext (D : Data d T α β b g) (m : Q d → ℝ) (gυ ℓ : Q d → E d)
    (μt : Q d → ℝ) where
  hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)
  hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z
  hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)
  Cs : ℝ
  hshift : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : UnitAddTorus (Fin d),
    Integrable (fun z => m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) ∧
    (∫ z, m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ Cs
  hℓ : AEStronglyMeasurable ℓ (cylinderMeasure d T)
  Lℓ : ℝ
  hLℓ : 0 ≤ Lℓ
  hℓb : ∀ z, ‖ℓ z‖ ≤ Lℓ
  hμt : Measurable μt
  Mμ : ℝ
  hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ Mμ

variable {m : Q d → ℝ} {υ : Q d → ℝ} {gυ ℓ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ} {μt : Q d → ℝ}

/-- `I_n^A(z) = ∫ K_n(v) h^{c,A}(z + v; z) dv`: the first branch `t' < T` of `I_n`. -/
def IconvA (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ) (ℓ gυ : Q d → E d)
    (μt : Q d → ℝ) (z : Q d) : ℝ :=
  ∫ v, Kn M P n v * hcA D ℓ gυ μt z (shiftPt d z v)

/-- `I_n^B(z) = ∫ K_n(v) h^{c,B}(z + v; z) dv`: the tail `t' ≥ T`, `Ĩ_n` of `main.tex` 2496. -/
def IconvB (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ) (μt : Q d → ℝ) (z : Q d) : ℝ :=
  ∫ v, Kn M P n v * hcB D μt z (shiftPt d z v)

/-- The limit `H(z, Dυ, μ) - H(z, Dυ + ℓ, μ)` of `main.tex` 2457. -/
def fInf (ℓ gυ : Q d → E d) (μt : Q d → ℝ) (z : Q d) : ℝ :=
  D.H z (gυ z) (Real.toNNReal (μt z)) - D.H z (gυ z + ℓ z) (Real.toNNReal (μt z))

theorem integral_hcAm_eq (X : HJBContext D m gυ ℓ μt) {k : ℝ × E d → ℝ} (hk : IsHalfKernel T k) :
    ∀ᵐ z ∂cylinderMeasure d T, (∫ v, k v * hcAm D ℓ gυ μt (z, v)) =
      ∫ v, k v * hcA D ℓ gυ μt z (shiftPt d z v) := by
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht] with z hz
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hkv : k v = 0
  · simp [hkv]
  · simp only [hcAm_eq D ℓ gυ μt D.hT z v hz.1 (hk.supp_time v hkv).1]

theorem aesm_IconvA' (X : HJBContext D m gυ ℓ μt) {k : ℝ × E d → ℝ} (hk : IsHalfKernel T k) :
    AEStronglyMeasurable (fun z => ∫ v, k v * hcA D ℓ gυ μt z (shiftPt d z v))
      (cylinderMeasure d T) := by
  have hF := aesm_hcAm D D.hT X.hg.aestronglyMeasurable X.hℓ X.hμt
  have hG : AEStronglyMeasurable (fun p : Q d × (ℝ × E d) => k p.2 * hcAm D ℓ gυ μt p)
      ((cylinderMeasure d T).prod volume) :=
    (hk.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hF
  exact (hG.integral_prod_right' (f := fun p : Q d × (ℝ × E d) => k p.2 * hcAm D ℓ gυ μt p)).congr
    (integral_hcAm_eq D X hk)

/-- The tail branch as a function on the product. -/
theorem aesm_IconvB' (X : HJBContext D m gυ ℓ μt) {k : ℝ × E d → ℝ} (hk : IsHalfKernel T k) :
    AEStronglyMeasurable (fun z => ∫ v, k v * hcB D μt z (shiftPt d z v))
      (cylinderMeasure d T) := by
  have hfst : QuasiMeasurePreserving (fun w : Q d × (ℝ × E d) => w.1)
      ((cylinderMeasure d T).prod volume) (cylinderMeasure d T) :=
    Measure.quasiMeasurePreserving_fst
  have hH : AEStronglyMeasurable (fun w : Q d × (ℝ × E d) =>
      D.H w.1 (duTV D w.1.2) (Real.toNNReal (μt w.1))) ((cylinderMeasure d T).prod volume) :=
    aesm_H_comp_of_qmp D hfst ((measurable_duTV D).comp (measurable_snd.comp measurable_fst)
      ).aestronglyMeasurable (continuous_real_toNNReal.comp_aestronglyMeasurable
        (X.hμt.comp measurable_fst).aestronglyMeasurable)
  have hS : MeasurableSet {w : Q d × (ℝ × E d) | T ≤ w.1.1 + w.2.1} :=
    measurableSet_le measurable_const ((measurable_fst.comp measurable_fst).add
      (measurable_fst.comp measurable_snd))
  have e : ∀ w : Q d × (ℝ × E d), k w.2 * hcB D μt w.1 (shiftPt d w.1 w.2) =
      k w.2 * {w : Q d × (ℝ × E d) | T ≤ w.1.1 + w.2.1}.indicator (fun w =>
        D.H w.1 (duTV D w.1.2) (Real.toNNReal (μt w.1))) w := by
    intro w
    by_cases h : T ≤ w.1.1 + w.2.1
    · simp [hcB, indicator, h, shiftPt, not_lt.2 h]
    · simp [hcB, indicator, h, shiftPt, not_le.1 h]
  have hG : AEStronglyMeasurable (fun w : Q d × (ℝ × E d) =>
      k w.2 * hcB D μt w.1 (shiftPt d w.1 w.2)) ((cylinderMeasure d T).prod volume) := by
    simp_rw [e]
    exact (hk.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
      (hH.indicator hS)
  exact hG.integral_prod_right' (f := fun w : Q d × (ℝ × E d) =>
    k w.2 * hcB D μt w.1 (shiftPt d w.1 w.2))

theorem integrable_Hbase (X : HJBContext D m gυ ℓ μt) :
    Integrable (fun z' => D.H z' (gυ z' + ℓ z') (Real.toNNReal (μt z'))) (cylinderMeasure d T) := by
  have hα := D.hα
  have hα0 : 0 < α := by linarith
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  have hV : Integrable D.V (cylinderMeasure d T) :=
    D.potential.integrable (one_le_ofReal_bp D.hβ)
  have hgα : Integrable (fun z => ‖gυ z‖ ^ α) (cylinderMeasure d T) := by
    have := X.hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hα0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hα0.le] using this
  have hdom : Integrable (fun z => C' * (2 ^ (α - 1) * (‖gυ z‖ ^ α + X.Lℓ ^ α) +
      (max X.Mμ 0) ^ (β - 1) + D.V z)) (cylinderMeasure d T) :=
    ((((hgα.add (integrable_const _)).const_mul _).add (integrable_const _)).add hV).const_mul _
  refine hdom.mono' (aesm_H_comp D (X.hg.aestronglyMeasurable.add X.hℓ)
    (continuous_real_toNNReal.comp_aestronglyMeasurable X.hμt.aestronglyMeasurable)) ?_
  filter_upwards [hC'] with z hz
  rw [Real.norm_eq_abs]
  refine (hz _ _).trans (mul_le_mul_of_nonneg_left ?_ hC'0.le)
  have h1 : ‖gυ z + ℓ z‖ ≤ ‖gυ z‖ + X.Lℓ := (norm_add_le _ _).trans (by linarith [X.hℓb z])
  have h2 : ‖gυ z + ℓ z‖ ^ α ≤ 2 ^ (α - 1) * (‖gυ z‖ ^ α + X.Lℓ ^ α) :=
    (Real.rpow_le_rpow (norm_nonneg _) h1 hα0.le).trans
      (rpow_add_le_two_pow hα.le (norm_nonneg _) X.hLℓ)
  have h3 : (((Real.toNNReal (μt z) : ℝ≥0) : ℝ)) ^ (β - 1) ≤ (max X.Mμ 0) ^ (β - 1) := by
    refine Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (by linarith [D.hβ])
    rw [Real.coe_toNNReal']
    exact max_le_max (X.hμM z).2 le_rfl
  linarith

theorem integrable_m (X : HJBContext D m gυ ℓ μt) : Integrable m (cylinderMeasure d T) :=
  X.hm.integrable (ENNReal.one_le_ofReal.2 D.hβ.le)

/-- The uniform `L^q(m)` bound for every `n` (`mollification-Lqm-bound-pre.calculation`). -/
theorem lq_bound_IconvA (hR : HighestOrderFree D) (X : HJBContext D m gυ ℓ μt) :
    ∃ q : ℝ, 1 < q ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ k : ℝ × E d → ℝ, IsHalfKernel T k →
      ∫⁻ z, ENNReal.ofReal (m z) * ENNReal.ofReal
        (|∫ v, k v * hcA D ℓ gυ μt z (shiftPt d z v)| ^ q) ∂cylinderMeasure d T ≤ K :=
  lq_bound_hcA D hR X.hm X.hm0 X.hg X.hshift X.hℓ X.hLℓ X.hℓb X.hμt X.hμM

/-- `m I_n^A` is integrable. -/
theorem integrable_m_mul_IconvA (hR : HighestOrderFree D) (X : HJBContext D m gυ ℓ μt)
    {k : ℝ × E d → ℝ} (hk : IsHalfKernel T k) :
    Integrable (fun z => m z * ∫ v, k v * hcA D ℓ gυ μt z (shiftPt d z v))
      (cylinderMeasure d T) := by
  obtain ⟨q, hq, K, hK, hb⟩ := lq_bound_IconvA D hR X
  exact integrable_mul_of_lq (integrable_m D X) X.hm0 (aesm_IconvA' D X hk) hq hK (hb k hk)

theorem aesm_fInf (X : HJBContext D m gυ ℓ μt) :
    AEStronglyMeasurable (fInf D ℓ gυ μt) (cylinderMeasure d T) := by
  have hnn : AEStronglyMeasurable (fun z => Real.toNNReal (μt z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable X.hμt.aestronglyMeasurable
  exact (aesm_H_comp D X.hg.aestronglyMeasurable hnn).sub
    (aesm_H_comp D (X.hg.aestronglyMeasurable.add X.hℓ) hnn)

/-- **`I.n-converges-ae`** (`main.tex` 2473-2492): `I_n - Ĩ_n → H(Dυ, μ) - H(Dυ + ℓ, μ)` a.e. -/
theorem tendsto_IconvA_ae (M : Mollifiers d) (P : Step2Params d T τυ)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (X : HJBContext D m gυ ℓ μt) :
    ∀ᵐ z ∂cylinderMeasure d T,
      Tendsto (fun n => IconvA D M P n ℓ gυ μt z) atTop (𝓝 (fInf D ℓ gυ μt z)) := by
  have hT := D.hT
  obtain ⟨Mt, hMt⟩ := M.exists_bound_t
  obtain ⟨Mx, hMx⟩ := M.bdd_x
  have hu := integrable_Hbase D X
  have hHext := tendsto_halfMollify_extend_ae hT P.ξ_anti P.τ_anti P.ξ_pos P.τ_pos P.ξ_tendsto
    P.τ_tendsto M.smooth_t M.smooth_x M.supp_t M.supp_x M.nonneg_t M.nonneg_x hMt hMx M.int_t
    M.int_x hu
  have hjens := tendsto_jensen_ae D M P hT X.hg μt
  have hJ : ∀ᵐ z ∂cylinderMeasure d T, ∀ n, Integrable (fun v => Kn M P n v *
      D.H z (jensenPt D gυ z v) (Real.toNNReal (μt z))) (volume : Measure (ℝ × E d)) :=
    ae_all_iff.2 fun n => (hamiltonian_jensen D M P hT hυ n μt).mono fun z hz => hz.1
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hHext, hjens, hJ, ht] with z h2 h1 hJz hz1
  have hev : ∀ᶠ n in atTop, P.τ n < T - z.1 :=
    P.τ_tendsto.eventually (gt_mem_nhds (by linarith [hz1.2]))
  have hloc : LocallyIntegrable (periodicLift (HextFun D ℓ gυ μt)) volume :=
    locallyIntegrable_extendTerminal hT hu (integrable_zero _ _ _)
  have heq : ∀ᶠ n in atTop, (∫ v, Kn M P n v * D.H z (jensenPt D gυ z v)
      (Real.toNNReal (μt z))) - halfMollify (Kn M P n) (HextFun D ℓ gυ μt) (cylinderSection d z) =
        IconvA D M P n ℓ gυ μt z := by
    filter_upwards [hev] with n hn
    have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
    have hB := integrable_halfMollify_integrand hK.continuous hK.compact hloc (cylinderSection d z)
    have hpt : ∀ v : ℝ × E d, Kn M P n v * hcA D ℓ gυ μt z (shiftPt d z v) =
        Kn M P n v * D.H z (jensenPt D gυ z v) (Real.toNNReal (μt z)) -
          periodicLift (HextFun D ℓ gυ μt) (cylinderSection d z + v) * Kn M P n v := by
      intro v
      by_cases hkv : Kn M P n v = 0
      · simp [hkv]
      · obtain ⟨⟨hv0, hvτ⟩, -⟩ := halfKernel_eq_zero M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n) hkv
        have hpos : 0 < (shiftPt d z v).1 := by simp only [shiftPt]; linarith [hz1.1]
        have hlt : (shiftPt d z v).1 < T := by simp only [shiftPt]; linarith
        have e1 : gradExtV D gυ (shiftPt d z v) = gυ (shiftPt d z v) := by
          ext i
          simp [gradExtV, gradExt, extendTerminal_of_mem hpos hlt]
        have e2 : periodicLift (HextFun D ℓ gυ μt) (cylinderSection d z + v) =
            D.H (shiftPt d z v) (gυ (shiftPt d z v) + ℓ (shiftPt d z v))
              (Real.toNNReal (μt (shiftPt d z v))) := by
          show HextFun D ℓ gυ μt (shiftPt d z v) = _
          simp only [HextFun, extendTerminal_of_mem hpos hlt]
        rw [e2]
        simp only [hcA, hlt, if_true, jensenPt, e1]
        ring
    unfold IconvA
    simp_rw [hpt]
    rw [integral_sub (hJz n) hB]
    rfl
  exact (h1.sub h2).congr' heq

/-- **`I_n^A → H(Dυ, μ) - H(Dυ + ℓ, μ)` in `L¹(Q, m)`** (Vitali, `main.tex` 2535-2540). -/
theorem tendsto_IconvA_L1 (hR : HighestOrderFree D) (M : Mollifiers d)
    (P : Step2Params d T τυ) (hυ : AdmissibleBV D m υ gυ τυ aυ bυ)
    (X : HJBContext D m gυ ℓ μt) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (m z) *
      ENNReal.ofReal |IconvA D M P n ℓ gυ μt z - fInf D ℓ gυ μt z| ∂cylinderMeasure d T)
      atTop (𝓝 0) := by
  obtain ⟨q, hq, K, hK, hb⟩ := lq_bound_IconvA D hR X
  exact tendsto_lintegral_weighted_of_lq (integrable_m D X) X.hm0
    (fun n => aesm_IconvA' D X (isHalfKernel_Kn M P n)) (aesm_fInf D X) hq hK
    (fun n => hb _ (isHalfKernel_Kn M P n)) (tendsto_IconvA_ae D M P hυ X)

/-- `∫ m V ≤ C_Y` (Young's inequality). -/
theorem lintegral_m_mul_V_le (X : HJBContext D m gυ ℓ μt) :
    ∫⁻ z, ENNReal.ofReal (m z) * ENNReal.ofReal (D.V z) ∂cylinderMeasure d T ≤
      youngConst D m := by
  have hconj : β.HolderConjugate (bp β) := Real.HolderConjugate.conjExponent D.hβ
  have hmae' : AEMeasurable (fun z => ENNReal.ofReal (|m z| ^ β / β)) (cylinderMeasure d T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((X.hm.aestronglyMeasurable.norm.aemeasurable.pow_const β).div_const β)
  unfold youngConst
  rw [← lintegral_add_left' hmae']
  exact lintegral_mono fun z => (ofReal_mul_le_young hconj).trans ENNReal.ofReal_add_le

/-- **The tail `Ĩ_n → 0` in `L¹(Q, m)`** (`hc-leftover-converges-L1m`, `main.tex` 2495-2510). -/
theorem tendsto_IconvB_L1 (M : Mollifiers d) (P : Step2Params d T τυ)
    (X : HJBContext D m gυ ℓ μt) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (m z) * ENNReal.ofReal |IconvB D M P n μt z|
      ∂cylinderMeasure d T) atTop (𝓝 0) := by
  have hT := D.hT
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  set w : Q d → ℝ := fun z => C' * (B ^ α + (max X.Mμ 0) ^ (β - 1) + D.V z) with hw
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hmae : AEMeasurable (fun z => ENNReal.ofReal (m z)) (cylinderMeasure d T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (integrable_m D X).aestronglyMeasurable.aemeasurable
  have hwm : AEMeasurable (fun z => ENNReal.ofReal (w z)) (cylinderMeasure d T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((aestronglyMeasurable_const.add D.potential.aestronglyMeasurable).const_mul _
        ).aemeasurable
  set S : ℕ → Set (Q d) := fun n => {z | T - P.τ n ≤ z.1} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le measurable_const measurable_fst
  -- pointwise bound of the tail
  have hpt : ∀ n, ∀ᵐ z ∂cylinderMeasure d T, ENNReal.ofReal |IconvB D M P n μt z| ≤
      (S n).indicator (fun z => ENNReal.ofReal (w z)) z := by
    intro n
    filter_upwards [hC'] with z hz
    have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
    by_cases hzS : z ∈ S n
    · rw [indicator_of_mem hzS]
      refine ENNReal.ofReal_le_ofReal ?_
      have hHd : |D.H z (duTV D z.2) (Real.toNNReal (μt z))| ≤ w z := by
        refine (hz _ _).trans (mul_le_mul_of_nonneg_left ?_ hC'0.le)
        have h1 : ‖duTV D z.2‖ ^ α ≤ B ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (hB z.2) (by linarith [D.hα])
        have h2 : (((Real.toNNReal (μt z) : ℝ≥0) : ℝ)) ^ (β - 1) ≤ (max X.Mμ 0) ^ (β - 1) := by
          refine Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (by linarith [D.hβ])
          rw [Real.coe_toNNReal']
          exact max_le_max (X.hμM z).2 le_rfl
        linarith
      have hw0 : 0 ≤ w z := (abs_nonneg _).trans hHd
      unfold IconvB
      calc |∫ v, Kn M P n v * hcB D μt z (shiftPt d z v)| =
          ‖∫ v, Kn M P n v * hcB D μt z (shiftPt d z v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ v, Kn M P n v * w z := by
          refine norm_integral_le_of_norm_le (hK.integrable.mul_const _) ?_
          refine Eventually.of_forall fun v => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg v)]
          refine mul_le_mul_of_nonneg_left ?_ (hK.nonneg v)
          by_cases hlt : (shiftPt d z v).1 < T
          · simp [hcB, hlt, hw0]
          · simp only [hcB, hlt, if_false]; exact hHd
        _ = w z := by rw [integral_mul_const, hK.integral_one, one_mul]
    · rw [indicator_of_notMem hzS]
      have : IconvB D M P n μt z = 0 := by
        unfold IconvB
        refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
        by_cases hkv : Kn M P n v = 0
        · simp [hkv]
        · obtain ⟨⟨hv0, hvτ⟩, -⟩ := halfKernel_eq_zero M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n) hkv
          have hlt : (shiftPt d z v).1 < T := by
            simp only [shiftPt]
            have : z.1 < T - P.τ n := not_le.1 hzS
            linarith
          simp [hcB, hlt]
      rw [this, abs_zero, ENNReal.ofReal_zero]
  -- dominated convergence
  have hbound : ∫⁻ z, ENNReal.ofReal (m z) * ENNReal.ofReal (w z) ∂cylinderMeasure d T ≠ ⊤ := by
    have hYne := youngConst_ne_top D X.hm
    have hmint : ∫⁻ z, ENNReal.ofReal (m z) ∂cylinderMeasure d T ≠ ⊤ :=
      (integrable_m D X).lintegral_lt_top.ne
    have h1 : ∀ z, ENNReal.ofReal (m z) * ENNReal.ofReal (w z) ≤
        ENNReal.ofReal (C' * (B ^ α + (max X.Mμ 0) ^ (β - 1))) * ENNReal.ofReal (m z) +
        ENNReal.ofReal C' * (ENNReal.ofReal (m z) * ENNReal.ofReal (D.V z)) := by
      intro z
      have hc0 : 0 ≤ B ^ α + (max X.Mμ 0) ^ (β - 1) :=
        add_nonneg (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg (le_max_right _ _) _)
      calc ENNReal.ofReal (m z) * ENNReal.ofReal (w z)
          ≤ ENNReal.ofReal (m z) * (ENNReal.ofReal (C' * (B ^ α + (max X.Mμ 0) ^ (β - 1))) +
            ENNReal.ofReal C' * ENNReal.ofReal (D.V z)) := by
            refine mul_le_mul' le_rfl ?_
            calc ENNReal.ofReal (w z)
                = ENNReal.ofReal (C' * (B ^ α + (max X.Mμ 0) ^ (β - 1)) + C' * D.V z) := by
                  rw [hw]; congr 1; ring
              _ ≤ ENNReal.ofReal (C' * (B ^ α + (max X.Mμ 0) ^ (β - 1))) +
                  ENNReal.ofReal (C' * D.V z) := ENNReal.ofReal_add_le
              _ = _ := by rw [ENNReal.ofReal_mul (q := D.V z) hC'0.le]
        _ = _ := by ring
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
    rw [lintegral_add_left' (hmae.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hmint ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top hYne (lintegral_m_mul_V_le D X))⟩
  have hdom : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (m z) *
      (S n).indicator (fun z => ENNReal.ofReal (w z)) z ∂cylinderMeasure d T) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := cylinderMeasure d T)
      (F := fun n z => ENNReal.ofReal (m z) *
        (S n).indicator (fun z => ENNReal.ofReal (w z)) z) (f := fun _ => (0 : ℝ≥0∞))
      (bound := fun z => ENNReal.ofReal (m z) * ENNReal.ofReal (w z))
      (fun n => hmae.mul (hwm.indicator (hSm n)))
      (fun n => Eventually.of_forall fun z => mul_le_mul' le_rfl
        (indicator_le_self' (fun _ _ => zero_le) z)) hbound ?_
    · simpa using this
    · filter_upwards [ht] with z hz
      have hev : ∀ᶠ n in atTop, z ∉ S n := by
        filter_upwards [P.τ_tendsto.eventually (gt_mem_nhds (by linarith [hz.2] :
          0 < T - z.1))] with n hn
        simp only [hS, mem_setOf_eq, not_le]
        linarith
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
      filter_upwards [hev] with n hn
      rw [indicator_of_notMem hn, mul_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom (fun n => zero_le)
    (fun n => ?_)
  refine lintegral_mono_ae ?_
  filter_upwards [hpt n] with z hz
  exact mul_le_mul' le_rfl hz

end Conv2

end

end Papers.GomesUcer2026
