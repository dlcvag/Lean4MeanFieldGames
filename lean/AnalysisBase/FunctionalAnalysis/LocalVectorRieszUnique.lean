/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.LocalVectorRieszNorm

/-!
# Uniqueness in the Riesz representation theorem: the measure of an open set

For a regular measure `μ` and a measurable `σ` of norm one `μ`-a.e., `μ V` is the supremum of
`∫ g · σ dμ` over `|g| ≤ 1`, `spt g ⊆ V`. In the book this is the definition of `μ`
(Definition 1.30, p. 59) and the identity `(⋆⋆)` of Claim 6 (p. 63); here it is proved from
the representation alone, which is what the uniqueness of `(μ, σ)` needs. A radial retraction
onto the unit ball keeps the approximating fields of norm at most one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

section Retraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial retraction of `E` onto its closed unit ball. -/
noncomputable def retr (v : E) : E := (max 1 ‖v‖)⁻¹ • v

theorem continuous_retr : Continuous (retr : E → E) :=
  (Continuous.inv₀ (continuous_const.max continuous_norm)
    (fun v => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')).smul continuous_id

theorem retr_of_norm_le {v : E} (h : ‖v‖ ≤ 1) : retr v = v := by
  simp [retr, max_eq_left h]

theorem retr_zero : retr (0 : E) = 0 := by simp [retr]

theorem norm_retr_le (v : E) : ‖retr v‖ ≤ 1 := by
  rw [retr, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le one_pos
    (le_max_left _ _))]
  rcases le_total ‖v‖ 1 with h | h
  · rw [max_eq_left h]; simpa using h
  · rw [max_eq_right h]
    rcases eq_or_lt_of_le (zero_le_one.trans h) with h0 | h0
    · rw [← h0]; simp
    · rw [inv_mul_cancel₀ h0.ne']

theorem norm_retr_sub_le (a : E) {b : E} (hb : ‖b‖ ≤ 1) : ‖retr a - b‖ ≤ ‖a - b‖ := by
  rcases le_total ‖a‖ 1 with h | h
  · rw [retr_of_norm_le h]
  · set t := ‖a‖ with ht
    have hpos : 0 < t := lt_of_lt_of_le one_pos h
    have hr : retr a = t⁻¹ • a := by
      unfold retr; rw [← ht, max_eq_right h]
    rw [hr]
    have hn : ‖t⁻¹ • a‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, ← ht, inv_mul_cancel₀ hpos.ne']
    have hp : inner ℝ a b ≤ t := (real_inner_le_norm a b).trans
      (by rw [ht]; exact mul_le_of_le_one_right (norm_nonneg _) hb)
    have hu : t⁻¹ * t = 1 := inv_mul_cancel₀ hpos.ne'
    have hu1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sub_sq_real, norm_sub_sq_real, hn, inner_smul_left, ← ht]
    simp only [conj_trivial]
    nlinarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.2 hu1), sq_nonneg (t - 1), hu]

end Retraction

section Approx

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}
  {μ : Measure X} [μ.Regular] {σ : X → EuclideanSpace ℝ (Fin m)}

/-- A unit field supported in an open set `V`, almost aligned with `σ` on a compact `K ⊆ V`. -/
theorem exists_unit_field_approx (hσm : AEStronglyMeasurable σ μ) (hσ1 : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C_c(X, EuclideanSpace ℝ (Fin m)), (∀ x, ‖g x‖ ≤ 1) ∧
      tsupport (g : X → EuclideanSpace ℝ (Fin m)) ⊆ V ∧
      μ.real K - δ ≤ ∫ x, inner ℝ (g x) (σ x) ∂μ := by
  have hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ 1 := by filter_upwards [hσ1] with x hx; exact hx.le
  obtain ⟨f₁, hf1K, hf1c, hf1V, hf1⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  obtain ⟨f₂, hf2K, hf2c, hf2V, hf2⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hf1c hV hf1V
  set h : X → EuclideanSpace ℝ (Fin m) := fun x => f₁ x • σ x with hh
  have hf1i : Integrable (fun x => f₁ x) μ :=
    f₁.continuous.integrable_of_hasCompactSupport (show HasCompactSupport f₁ from hf1c)
  have hhi : Integrable h μ := by
    refine Integrable.mono' hf1i (f₁.continuous.aestronglyMeasurable.smul hσm) ?_
    filter_upwards [hB] with x hx
    simp only [hh, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf1 x).1]
    calc f₁ x * ‖σ x‖ ≤ f₁ x * 1 := mul_le_mul_of_nonneg_left hx (hf1 x).1
      _ = f₁ x := mul_one _
  obtain ⟨g0, hg0s, hg0ε, hg0c, hg0i⟩ := hhi.exists_hasCompactSupport_integral_sub_le hδ
  let g1 : C_c(X, EuclideanSpace ℝ (Fin m)) := ccOf
    (g := fun x => f₂ x • retr (g0 x))
    (f₂.continuous.smul (continuous_retr.comp hg0c))
    (HasCompactSupport.intro hf2c (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]))
  have hg1 : ∀ x, g1 x = f₂ x • retr (g0 x) := fun x => rfl
  refine ⟨g1, fun x => ?_, ?_, ?_⟩
  · rw [hg1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf2 x).1]
    calc f₂ x * ‖retr (g0 x)‖ ≤ 1 * 1 :=
          mul_le_mul (hf2 x).2 (norm_retr_le _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · exact (tsupport_smul_subset_left (f₂ : X → ℝ) (fun x => retr (g0 x))).trans hf2V
  · have hg1i : Integrable g1 μ :=
      g1.continuous.integrable_of_hasCompactSupport g1.hasCompactSupport
    have hdi : Integrable (fun x => h x - g1 x) μ := hhi.sub hg1i
    have hg0i' : Integrable (fun x => h x - g0 x) μ := hhi.sub hg0i
    have hpt : ∀ᵐ x ∂μ, ‖h x - g1 x‖ ≤ ‖h x - g0 x‖ := by
      filter_upwards [hσ1] with x hx
      have hhx : ‖h x‖ ≤ 1 := by
        simp only [hh, norm_smul, hx, Real.norm_eq_abs, abs_of_nonneg (hf1 x).1, mul_one]
        exact (hf1 x).2
      have hfix : h x = f₂ x • h x := by
        by_cases hx0 : f₁ x = 0
        · simp [hh, hx0]
        · have hmem : x ∈ tsupport (f₁ : X → ℝ) := subset_tsupport _ (Function.mem_support.2 hx0)
          have h2 : f₂ x = 1 := hf2K hmem
          rw [h2, one_smul]
      calc ‖h x - g1 x‖ = ‖f₂ x • (h x - retr (g0 x))‖ := by
            rw [hg1, smul_sub, ← hfix]
        _ = f₂ x * ‖h x - retr (g0 x)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf2 x).1]
        _ ≤ 1 * ‖h x - g0 x‖ := by
            refine mul_le_mul (hf2 x).2 ?_ (norm_nonneg _) zero_le_one
            have := norm_retr_sub_le (g0 x) hhx
            rwa [norm_sub_rev, norm_sub_rev (g0 x)] at this
        _ = ‖h x - g0 x‖ := one_mul _
    have hI : ∫ x, inner ℝ (h x) (σ x) ∂μ - ∫ x, inner ℝ (g1 x) (σ x) ∂μ ≤ δ := by
      rw [← integral_sub (inner_integrable hσm hB hhi) (inner_integrable hσm hB hg1i)]
      calc ∫ x, (inner ℝ (h x) (σ x) - inner ℝ (g1 x) (σ x)) ∂μ
          ≤ ∫ x, ‖h x - g0 x‖ ∂μ := by
            refine (integral_mono_ae ((inner_integrable hσm hB hhi).sub
              (inner_integrable hσm hB hg1i)) hdi.norm ?_).trans
              (integral_mono_ae hdi.norm hg0i'.norm hpt)
            filter_upwards [hσ1] with x hx
            simp only [Pi.sub_apply]
            rw [← inner_sub_left]
            calc inner ℝ (h x - g1 x) (σ x) ≤ ‖inner ℝ (h x - g1 x) (σ x)‖ := le_abs_self _
              _ ≤ ‖h x - g1 x‖ * ‖σ x‖ := norm_inner_le_norm _ _
              _ = ‖h x - g1 x‖ := by rw [hx, mul_one]
        _ ≤ δ := hg0ε
    have hK2 : μ.real K ≤ ∫ x, inner ℝ (h x) (σ x) ∂μ := by
      have hheq : ∀ᵐ x ∂μ, inner ℝ (h x) (σ x) = f₁ x := by
        filter_upwards [hσ1] with x hx
        simp only [hh, inner_smul_left, real_inner_self_eq_norm_sq, hx, conj_trivial]
        ring
      rw [integral_congr_ae hheq]
      calc μ.real K = ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂μ := by
            rw [integral_indicator_const _ hK.measurableSet]; simp
        _ ≤ ∫ x, f₁ x ∂μ := by
          refine integral_mono ((integrable_indicator_iff hK.measurableSet).2
            (integrableOn_const hK.measure_lt_top.ne)) hf1i (fun x => ?_)
          by_cases hx : x ∈ K
          · simp only [indicator_of_mem hx, hf1K hx, Pi.one_apply]; exact le_rfl
          · simp only [indicator_of_notMem hx]; exact (hf1 x).1
    linarith

/-- `μ V` is the supremum of `∫ g · σ dμ` over `|g| ≤ 1`, `spt g ⊆ V`. -/
theorem measure_open_eq_iSup (hσm : AEStronglyMeasurable σ μ) (hσ1 : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (V : Set X) (hV : IsOpen V) :
    μ V = ⨆ g : {g : C_c(X, EuclideanSpace ℝ (Fin m)) //
        (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : X → EuclideanSpace ℝ (Fin m)) ⊆ V},
      ENNReal.ofReal (∫ x, inner ℝ (g.1 x) (σ x) ∂μ) := by
  have hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ 1 := by filter_upwards [hσ1] with x hx; exact hx.le
  apply le_antisymm
  · refine le_of_forall_lt (fun r hr => ?_)
    obtain ⟨K, hKV, hK, hrK⟩ := Measure.Regular.innerRegular hV r hr
    obtain ⟨r', -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hrK
    have hKr : μ K = ENNReal.ofReal (μ.real K) := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
    have hKpos : 0 < μ.real K := by
      rcases (ENNReal.toReal_nonneg : 0 ≤ (μ K).toReal).eq_or_lt with h0 | h0
      · exfalso
        rw [hKr, show μ.real K = 0 from h0.symm] at hr2
        simp at hr2
      · exact h0
    have hr3 : r' < μ.real K := by
      rw [hKr] at hr2
      exact (ENNReal.ofReal_lt_ofReal_iff hKpos).1 hr2
    obtain ⟨g, hg1, hgV, hgi⟩ := exists_unit_field_approx hσm hσ1 hK hV hKV
      (δ := μ.real K - r') (by linarith)
    have : ENNReal.ofReal r' ≤ ENNReal.ofReal (∫ x, inner ℝ (g x) (σ x) ∂μ) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact hr1.trans_le (this.trans (le_iSup (fun g : {g : C_c(X, EuclideanSpace ℝ (Fin m)) //
      (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : X → EuclideanSpace ℝ (Fin m)) ⊆ V} =>
        ENNReal.ofReal (∫ x, inner ℝ (g.1 x) (σ x) ∂μ)) ⟨g, hg1, hgV⟩))
  · refine iSup_le (fun g => ?_)
    have hsupp : ∀ x, x ∉ V → g.1 x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (g.2.2 h))
    have hgi : Integrable g.1 μ :=
      g.1.continuous.integrable_of_hasCompactSupport g.1.hasCompactSupport
    have hi : Integrable (fun x => ‖g.1 x‖) μ := hgi.norm
    have hle : ∫ x, inner ℝ (g.1 x) (σ x) ∂μ ≤ ∫ x, ‖g.1 x‖ ∂μ := by
      refine integral_mono_ae (inner_integrable hσm hB hgi) hi ?_
      filter_upwards [hσ1] with x hx
      calc inner ℝ (g.1 x) (σ x) ≤ ‖inner ℝ (g.1 x) (σ x)‖ := le_abs_self _
        _ ≤ ‖g.1 x‖ * ‖σ x‖ := norm_inner_le_norm _ _
        _ = ‖g.1 x‖ := by rw [hx, mul_one]
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => norm_nonneg _)]
    calc ∫⁻ x, ENNReal.ofReal ‖g.1 x‖ ∂μ ≤ ∫⁻ x, V.indicator 1 x ∂μ := by
          refine lintegral_mono (fun x => ?_)
          by_cases hx : x ∈ V
          · simp only [indicator_of_mem hx, Pi.one_apply]
            exact ENNReal.ofReal_le_one.2 (g.2.1 x)
          · simp [hsupp x hx, indicator_of_notMem hx]
      _ = μ V := by rw [lintegral_indicator_one hV.measurableSet]

end Approx

section Unique

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}

/-- A bounded measurable field `τ` that integrates to zero against every `C_c` field vanishes
almost everywhere. -/
theorem ae_eq_zero_of_integral_inner_eq_zero {μ : Measure X} [μ.Regular]
    {τ : X → EuclideanSpace ℝ (Fin m)} (hτm : AEStronglyMeasurable τ μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖τ x‖ ≤ B)
    (h0 : ∀ g : C_c(X, EuclideanSpace ℝ (Fin m)), ∫ x, inner ℝ (g x) (τ x) ∂μ = 0) :
    τ =ᵐ[μ] 0 := by
  set B' : ℝ := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hB'ae : ∀ᵐ x ∂μ, ‖τ x‖ ≤ B' := by
    filter_upwards [hB] with x hx; exact hx.trans (le_max_left _ _)
  have key : ∀ {h : X → EuclideanSpace ℝ (Fin m)}, Integrable h μ → ∀ ε : ℝ, 0 < ε →
      ε * |∫ x, inner ℝ (h x) (τ x) ∂μ| ≤ ∫ x, ‖h x‖ ∂μ := by
    intro h hh ε hε
    have := abs_integral_inner_le (σ := fun x => ε • τ x) (B := ε * B') (μ := μ)
      (hτm.const_smul ε) (by positivity) (by
        filter_upwards [hB'ae] with x hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left hx hε.le) (fun g => by
        simp only [inner_smul_right]
        rw [integral_const_mul, h0 g, mul_zero, abs_zero]
        exact integral_nonneg (fun x => norm_nonneg _)) hh
    simp only [inner_smul_right] at this
    rwa [integral_const_mul, abs_mul, abs_of_pos hε] at this
  have zero_h : ∀ {h : X → EuclideanSpace ℝ (Fin m)}, Integrable h μ →
      ∫ x, inner ℝ (h x) (τ x) ∂μ = 0 := by
    intro h hh
    by_contra hne
    have hc : 0 < |∫ x, inner ℝ (h x) (τ x) ∂μ| := abs_pos.2 hne
    have hn : 0 ≤ ∫ x, ‖h x‖ ∂μ := integral_nonneg (fun x => norm_nonneg _)
    have := key hh ((∫ x, ‖h x‖ ∂μ + 1) / |∫ x, inner ℝ (h x) (τ x) ∂μ|) (by positivity)
    rw [div_mul_cancel₀ _ hc.ne'] at this
    linarith
  have hsq : (fun x => ‖τ x‖ ^ 2) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hs => ?_)
      (fun s hs hμs => ?_)
    · refine Measure.integrableOn_of_bounded (M := B' ^ 2) hs.ne (hτm.norm.pow 2) ?_
      exact ae_restrict_of_ae (by
        filter_upwards [hB'ae] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    · have hh : Integrable (s.indicator τ) μ := by
        refine Integrable.mono' ((integrable_indicator_iff hs).2
          (integrableOn_const hμs.ne) : Integrable (s.indicator fun _ => B') μ)
          (hτm.indicator hs) ?_
        filter_upwards [hB'ae] with x hx
        by_cases hxs : x ∈ s <;> simp [hxs, hx, hB'0]
      have := zero_h hh
      have e : ∀ x, inner ℝ (s.indicator τ x) (τ x) = s.indicator (fun x => ‖τ x‖ ^ 2) x := by
        intro x
        by_cases hxs : x ∈ s
        · simp [hxs, real_inner_self_eq_norm_sq]
        · simp [hxs]
      simp only [e] at this
      rwa [integral_indicator hs] at this
  filter_upwards [hsq] with x hx
  simpa using hx

/-- **Uniqueness** of `(μ, σ)` for regular measures on a locally compact space. -/
theorem riesz_unique_general (L : C_c(X, EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ)
    {μ μ' : Measure X} [μ.Regular] [μ'.Regular]
    {σ σ' : X → EuclideanSpace ℝ (Fin m)}
    (hσ : AEStronglyMeasurable σ μ) (hσ1 : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hL : ∀ f : C_c(X, EuclideanSpace ℝ (Fin m)), L f = ∫ x, inner ℝ (f x) (σ x) ∂μ)
    (hσ' : AEStronglyMeasurable σ' μ') (hσ1' : ∀ᵐ x ∂μ', ‖σ' x‖ = 1)
    (hL' : ∀ f : C_c(X, EuclideanSpace ℝ (Fin m)), L f = ∫ x, inner ℝ (f x) (σ' x) ∂μ') :
    μ = μ' ∧ σ =ᵐ[μ] σ' := by
  have hopen : ∀ V : Set X, IsOpen V → μ V = μ' V := fun V hV => by
    rw [measure_open_eq_iSup hσ hσ1 V hV, measure_open_eq_iSup hσ' hσ1' V hV]
    exact iSup_congr (fun g => by rw [← hL, ← hL'])
  have hμ : μ = μ' := by
    refine Measure.ext (fun A _ => ?_)
    rw [Set.measure_eq_iInf_isOpen A μ, Set.measure_eq_iInf_isOpen A μ']
    exact iInf_congr fun U => iInf_congr fun _ => iInf_congr fun hU => hopen U hU
  subst hμ
  refine ⟨rfl, ?_⟩
  have hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ 1 := by filter_upwards [hσ1] with x hx; exact hx.le
  have hB' : ∀ᵐ x ∂μ, ‖σ' x‖ ≤ 1 := by filter_upwards [hσ1'] with x hx; exact hx.le
  have hz : (σ - σ') =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_inner_eq_zero (hσ.sub hσ') (B := 2) ?_ (fun g => ?_)
    · filter_upwards [hσ1, hσ1'] with x hx hx'
      calc ‖(σ - σ') x‖ ≤ ‖σ x‖ + ‖σ' x‖ := norm_sub_le _ _
        _ = 2 := by rw [hx, hx']; norm_num
    · have hgi : Integrable g μ :=
        g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
      have := integral_sub (inner_integrable hσ hB hgi) (inner_integrable hσ' hB' hgi)
      simp only [Pi.sub_apply, inner_sub_right]
      rw [this, ← hL g, ← hL' g, sub_self]
  filter_upwards [hz] with x hx
  exact sub_eq_zero.1 hx

end Unique

end AnalysisBase.FunctionalAnalysis
