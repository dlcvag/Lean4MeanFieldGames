/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Lp.Nemytskii

/-!
# Convex Conjugate of Integral Functionals on `L^p`

This module proves the interchange of Fenchel conjugation and integration on Lebesgue spaces
`L^p(μ; E)` (`1 ≤ p ≤ ∞`), following Ivar Ekeland and Roger Témam, *Convex Analysis and
Variational Problems*, SIAM, 1999:

* `AnalysisBase.Convex.conjugate_extended_integral` (Chapter IX, §2.1, Proposition 2.1 and
  Remark 2.1, printed pp. 271–273, PDF pp. 286–288, Carathéodory case): on a σ-finite measure
  space `(X, μ)` and a separable real inner product space `E`, for Hölder conjugate exponents
  `1 ≤ p, q ≤ ∞` and a Carathéodory integrand `g : X → E → ℝ` whose negative part has finite
  integral along every `u ∈ L^p(μ; E)` and which is integrable along at least one
  `u₀ ∈ L^p(μ; E)`, the Fenchel conjugate of the extended integral functional
  `u ↦ ∫⁺ g(x, u(x)) dμ - ∫⁻ (-g(x, u(x))) dμ` at the pairing functional induced by
  `v ∈ L^q(μ; E)` equals the extended integral of the pointwise conjugate
  `x ↦ g*(x, v(x))`.
* `AnalysisBase.Convex.conjugate_integral` (Chapter IV, §1.2, Proposition 1.2, printed p. 78,
  PDF p. 93): when `x ↦ g(x, u(x))` is integrable for every `u ∈ L^p(μ; E)`, the Fenchel
  conjugate of `u ↦ (∫ x, g(x, u(x)) dμ : EReal)` at `v ∈ L^q(μ; E)` equals the extended integral
  of `x ↦ g*(x, v(x))`.

Because Bochner integration returns `0` on non-integrable functions whereas both the primal
integral (in Proposition IX.2.1) and the dual integral `∫ g*(x, v(x)) dμ` (even in Proposition
IV.1.2) take values in `ℝ ∪ {+∞}`, extended integrals are expressed explicitly as differences of
positive-part and negative-part Lebesgue integrals (`∫⁻`), where the negative-part Lebesgue
integral is always finite (`< ⊤`). The proof constructs explicit finite-piecewise near-maximizers
in `L^p(μ; E)` from a countable dense sequence in `E` and `spanningSets μ`, avoiding abstract
measurable-selection machinery and covering all conjugate pairs `1 ≤ p, q ≤ ∞` uniformly.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Convex

/-! ### 1. Extended-real and Lebesgue-integral helpers -/

private lemma toENNReal_sub_coe_of_le {z : EReal} {c : ℝ} (hc : (c : EReal) ≤ z) :
    z.toENNReal + ENNReal.ofReal (-c) =
      (z - (c : EReal)).toENNReal + (-z).toENNReal + ENNReal.ofReal c := by
  induction z with
  | bot =>
    exfalso
    exact (EReal.bot_lt_coe c).not_ge hc
  | top =>
    have htop_sub : (⊤ : EReal) - (c : EReal) = ⊤ := by
      change (⊤ : EReal) + ((-c : ℝ) : EReal) = ⊤
      exact EReal.top_add_coe (-c)
    rw [EReal.toENNReal_top, htop_sub, EReal.toENNReal_top, EReal.neg_top, EReal.toENNReal_bot,
      add_zero, top_add, top_add]
  | coe r =>
    have hcr : c ≤ r := EReal.coe_le_coe_iff.mp hc
    have h1 : (r : EReal) - (c : EReal) = ((r - c : ℝ) : EReal) := (EReal.coe_sub r c).symm
    have h2 : -(r : EReal) = ((-r : ℝ) : EReal) := (EReal.coe_neg r).symm
    rw [h1, h2, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    rcases le_or_gt 0 r with hr | hr <;> rcases le_or_gt 0 c with hc0 | hc0
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hc0),
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr), add_zero, add_zero,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hcr) hc0, sub_add_cancel]
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr), ENNReal.ofReal_of_nonpos hc0.le,
        add_zero, add_zero, ← ENNReal.ofReal_add hr (neg_nonneg.mpr hc0.le)]
      rfl
    · exfalso
      linarith
    · rw [ENNReal.ofReal_of_nonpos hr.le, ENNReal.ofReal_of_nonpos hc0.le,
        zero_add, add_zero, ← ENNReal.ofReal_add (sub_nonneg.mpr hcr) (neg_nonneg.mpr hr.le)]
      congr 1
      ring

private lemma lintegral_ofReal_lt_top_of_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ :=
  (lintegral_mono fun x => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (f x))).trans_lt hf.hasFiniteIntegral

private lemma coe_ennreal_eq_coe_toReal {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (a : EReal) = ((a.toReal : ℝ) : EReal) := by
  lift a to ℝ≥0 using ha
  rfl

private lemma coe_integral_eq_lintegral_sub
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    ((∫ x, f x ∂μ : ℝ) : EReal) =
      ((∫⁻ x, ENNReal.ofReal (f x) ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, ENNReal.ofReal (-f x) ∂μ : ℝ≥0∞) : EReal) := by
  have hpos : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ :=
    (lintegral_ofReal_lt_top_of_integrable hf).ne
  have hneg : (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) ≠ ⊤ :=
    (lintegral_ofReal_lt_top_of_integrable hf.neg).ne
  rw [coe_ennreal_eq_coe_toReal hpos, coe_ennreal_eq_coe_toReal hneg, ← EReal.coe_sub,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

private lemma extended_integral_eq_coe_or_top
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_neg : (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) ≠ ⊤) :
    (Integrable f μ ∧
      ((∫⁻ x, ENNReal.ofReal (f x) ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ x, ENNReal.ofReal (-f x) ∂μ : ℝ≥0∞) : EReal) =
        ((∫ x, f x ∂μ : ℝ) : EReal)) ∨
      ((∫⁻ x, ENNReal.ofReal (f x) ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ x, ENNReal.ofReal (-f x) ∂μ : ℝ≥0∞) : EReal) = ⊤ := by
  set Ipos : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (f x) ∂μ
  set Ineg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-f x) ∂μ
  rcases eq_or_ne Ipos ⊤ with htop | hfin
  · right
    lift Ineg to ℝ≥0 using hf_neg with ineg
    rw [htop]
    change (⊤ : EReal) + ((-(ineg : ℝ) : ℝ) : EReal) = ⊤
    exact EReal.top_add_coe _
  · left
    have h_enorm : ∀ x, ‖f x‖ₑ ≤ ENNReal.ofReal (f x) + ENNReal.ofReal (-f x) := by
      intro x
      rw [Real.enorm_eq_ofReal_abs]
      rcases le_or_gt 0 (f x) with hx | hx
      · rw [abs_of_nonneg hx]
        exact le_self_add
      · rw [abs_of_neg hx]
        exact le_add_self
    have h_fin : HasFiniteIntegral f μ := by
      calc ∫⁻ x, ‖f x‖ₑ ∂μ
        _ ≤ ∫⁻ x, (ENNReal.ofReal (f x) + ENNReal.ofReal (-f x)) ∂μ := lintegral_mono h_enorm
        _ = Ipos + Ineg :=
            lintegral_add_left' hf_meas.aemeasurable.ennreal_ofReal _
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin.lt_top, hf_neg.lt_top⟩
    have hf_int : Integrable f μ := ⟨hf_meas, h_fin⟩
    exact ⟨hf_int, (coe_integral_eq_lintegral_sub hf_int).symm⟩

private lemma aemeasurable_toENNReal_sub_coe
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Φ : X → EReal} {m₀ : X → ℝ}
    (hΦ : AEMeasurable Φ μ) (hm₀ : AEMeasurable m₀ μ)
    (hle : ∀ᵐ x ∂μ, (m₀ x : EReal) ≤ Φ x) :
    AEMeasurable (fun x => (Φ x - (m₀ x : EReal)).toENNReal) μ := by
  classical
  let Φ' : X → EReal := hΦ.mk Φ
  let m₀' : X → ℝ := hm₀.mk m₀
  let φReal : X → ℝ := fun x => (Φ' x).toENNReal.toReal - (-Φ' x).toENNReal.toReal
  let ψ : X → ℝ≥0∞ := fun x =>
    if Φ' x = ⊤ then ⊤ else ENNReal.ofReal (φReal x - m₀' x)
  have h_top_meas : MeasurableSet {x : X | Φ' x = ⊤} :=
    hΦ.measurable_mk (measurableSet_singleton ⊤)
  have h_φReal_meas : Measurable φReal :=
    (ENNReal.measurable_toReal.comp
      (EReal.continuous_toENNReal.measurable.comp hΦ.measurable_mk)).sub
      (ENNReal.measurable_toReal.comp
        ((EReal.continuous_toENNReal.comp continuous_neg).measurable.comp hΦ.measurable_mk))
  have h_branch : Measurable (fun x => ENNReal.ofReal (φReal x - m₀' x)) :=
    ENNReal.measurable_ofReal.comp (h_φReal_meas.sub hm₀.measurable_mk)
  have hψ_meas : Measurable ψ := Measurable.ite h_top_meas measurable_const h_branch
  refine hψ_meas.aemeasurable.congr ?_
  filter_upwards [hΦ.ae_eq_mk, hm₀.ae_eq_mk, hle] with x hxΦ hxm hxle
  dsimp only [ψ]
  by_cases htop' : Φ' x = ⊤
  · rw [ite_eq_left htop']
    have htop : Φ x = ⊤ := hxΦ.trans htop'
    have htop_sub : (⊤ : EReal) - (m₀ x : EReal) = ⊤ := by
      change (⊤ : EReal) + ((-m₀ x : ℝ) : EReal) = ⊤
      exact EReal.top_add_coe (-m₀ x)
    rw [htop, htop_sub, EReal.toENNReal_top]
  · rw [ite_eq_right htop']
    have htop : Φ x ≠ ⊤ := fun h => htop' (hxΦ.symm.trans h)
    have hbot : Φ x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot (m₀ x)) hxle
    dsimp only [φReal, Φ', m₀']
    rw [← hxΦ, ← hxm]
    set r : ℝ := (Φ x).toReal
    have hcoe : Φ x = (r : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hcoe, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, ← EReal.coe_sub,
      EReal.real_coe_toENNReal]
    congr 1
    rcases le_or_gt 0 r with hr | hr
    · rw [ENNReal.toReal_ofReal hr, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr),
        ENNReal.toReal_zero, sub_zero]
    · rw [ENNReal.ofReal_of_nonpos hr.le, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hr.le), zero_sub, neg_neg]

private lemma ereal_lintegral_eq_add_integral_of_ae_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Φ : X → EReal} {m₀ : X → ℝ}
    (hΦ : AEMeasurable Φ μ) (hm₀ : Integrable m₀ μ)
    (hle : ∀ᵐ x ∂μ, (m₀ x : EReal) ≤ Φ x) :
    ((∫⁻ x, (Φ x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-Φ x).toENNReal ∂μ : ℝ≥0∞) : EReal) =
      ((∫⁻ x, (Φ x - (m₀ x : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) +
        ((∫ x, m₀ x ∂μ : ℝ) : EReal) := by
  have h_pos_meas : AEMeasurable (fun x => (Φ x).toENNReal) μ :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable hΦ
  have h_neg_meas : AEMeasurable (fun x => (-Φ x).toENNReal) μ :=
    (EReal.continuous_toENNReal.comp continuous_neg).measurable.comp_aemeasurable hΦ
  have h_diff_meas : AEMeasurable (fun x => (Φ x - (m₀ x : EReal)).toENNReal) μ :=
    aemeasurable_toENNReal_sub_coe hΦ hm₀.aemeasurable hle
  have h_ae_eq : ∀ᵐ x ∂μ,
      (Φ x).toENNReal + ENNReal.ofReal (-m₀ x) =
        (Φ x - (m₀ x : EReal)).toENNReal + (-Φ x).toENNReal + ENNReal.ofReal (m₀ x) := by
    filter_upwards [hle] with x hx
    exact toENNReal_sub_coe_of_le hx
  set Ipos : ℝ≥0∞ := ∫⁻ x, (Φ x).toENNReal ∂μ
  set Ineg : ℝ≥0∞ := ∫⁻ x, (-Φ x).toENNReal ∂μ
  set Idiff : ℝ≥0∞ := ∫⁻ x, (Φ x - (m₀ x : EReal)).toENNReal ∂μ
  set Mpos : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (m₀ x) ∂μ
  set Mneg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-m₀ x) ∂μ
  have h_sum_eq : Ipos + Mneg = Idiff + Ineg + Mpos := by
    calc Ipos + Mneg
      _ = ∫⁻ x, ((Φ x).toENNReal + ENNReal.ofReal (-m₀ x)) ∂μ :=
          (lintegral_add_left' h_pos_meas _).symm
      _ = ∫⁻ x,
            ((Φ x - (m₀ x : EReal)).toENNReal + (-Φ x).toENNReal + ENNReal.ofReal (m₀ x)) ∂μ :=
          lintegral_congr_ae h_ae_eq
      _ = (∫⁻ x, ((Φ x - (m₀ x : EReal)).toENNReal + (-Φ x).toENNReal) ∂μ) + Mpos :=
          lintegral_add_left' (h_diff_meas.add h_neg_meas) _
      _ = Idiff + Ineg + Mpos := by rw [lintegral_add_left' h_diff_meas]
  have hMpos_fin : Mpos ≠ ⊤ := (lintegral_ofReal_lt_top_of_integrable hm₀).ne
  have hMneg_fin : Mneg ≠ ⊤ := (lintegral_ofReal_lt_top_of_integrable hm₀.neg).ne
  have hIneg_le : Ineg ≤ Mneg := by
    refine lintegral_mono_ae ?_
    filter_upwards [hle] with x hx
    have hneg : -Φ x ≤ ((-m₀ x : ℝ) : EReal) := by
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr hx
    simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hneg
  have hIneg_fin : Ineg ≠ ⊤ := ne_top_of_le_ne_top hMneg_fin hIneg_le
  lift Mpos to ℝ≥0 using hMpos_fin with mpos hmpos
  lift Mneg to ℝ≥0 using hMneg_fin with mneg hmneg
  lift Ineg to ℝ≥0 using hIneg_fin with ineg hineg
  have hm₀_int_eq : ∫ x, m₀ x ∂μ = (mpos : ℝ) - (mneg : ℝ) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hm₀]
    change Mpos.toReal - Mneg.toReal = (mpos : ℝ) - (mneg : ℝ)
    rw [← hmpos, ← hmneg]
    rfl
  rcases eq_or_ne Idiff ⊤ with hIdiff | hIdiff
  · have hIpos : Ipos = ⊤ := by
      by_contra hne
      have hlt : Ipos + (mneg : ℝ≥0∞) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, ENNReal.coe_lt_top⟩
      rw [h_sum_eq, hIdiff, top_add, top_add] at hlt
      exact lt_irrefl ⊤ hlt
    rw [hIdiff, hIpos, EReal.coe_ennreal_top]
    have h1 : (⊤ : EReal) - (((ineg : ℝ≥0) : ℝ≥0∞) : EReal) = ⊤ := by
      change (⊤ : EReal) + ((-(ineg : ℝ) : ℝ) : EReal) = ⊤
      exact EReal.top_add_coe _
    rw [h1, EReal.top_add_coe]
  · lift Idiff to ℝ≥0 using hIdiff with idiff
    have hIpos_fin : Ipos ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at h_sum_eq
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩, ENNReal.coe_ne_top⟩ h_sum_eq.symm
    lift Ipos to ℝ≥0 using hIpos_fin with ipos
    have h_nnreal : ipos + mneg = idiff + ineg + mpos := by
      exact_mod_cast h_sum_eq
    have h_real : (ipos : ℝ) - (ineg : ℝ) = (idiff : ℝ) + ((mpos : ℝ) - (mneg : ℝ)) := by
      have h_r : (ipos : ℝ) + (mneg : ℝ) = (idiff : ℝ) + (ineg : ℝ) + (mpos : ℝ) := by
        exact_mod_cast h_nnreal
      linarith
    rw [hm₀_int_eq]
    change ((ipos : ℝ) : EReal) - ((ineg : ℝ) : EReal) =
      ((idiff : ℝ) : EReal) + (((mpos : ℝ) - (mneg : ℝ) : ℝ) : EReal)
    rw [← EReal.coe_sub, ← EReal.coe_add, h_real]

private lemma add_coe_le_iff {z w : EReal} {c : ℝ} :
    z + (c : EReal) ≤ w ↔ z ≤ w + ((-c : ℝ) : EReal) := by
  induction z with
  | bot => simp
  | top =>
    rw [EReal.top_add_coe, top_le_iff, top_le_iff]
    induction w with
    | bot => simp
    | top => simp
    | coe s =>
      rw [← EReal.coe_add]
      simp
  | coe r =>
    rw [← EReal.coe_add]
    induction w with
    | bot => simp
    | top => simp
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

private lemma iSup_coe_ennreal_add_coe {ι : Type*} [Nonempty ι] (a : ι → ℝ≥0∞) (c : ℝ) :
    ((⨆ i, a i : ℝ≥0∞) : EReal) + (c : EReal) =
      ⨆ i, (((a i : ℝ≥0∞) : EReal) + (c : EReal)) := by
  have h_ennreal : ((⨆ i, a i : ℝ≥0∞) : EReal) = ⨆ i, ((a i : ℝ≥0∞) : EReal) := by
    refine le_antisymm ?_ (iSup_le fun i => EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup a i))
    set S : EReal := ⨆ i, ((a i : ℝ≥0∞) : EReal)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hS0 : 0 ≤ S :=
      (EReal.coe_ennreal_nonneg (a i₀)).trans (le_iSup (fun j => ((a j : ℝ≥0∞) : EReal)) i₀)
    rcases eq_or_ne S ⊤ with htop | hfin
    · rw [htop]
      exact le_top
    · rw [← EReal.coe_toENNReal hS0, EReal.coe_ennreal_le_coe_ennreal_iff]
      refine iSup_le fun i => ?_
      have hi : ((a i : ℝ≥0∞) : EReal) ≤ (S.toENNReal : EReal) := by
        rw [EReal.coe_toENNReal hS0]
        exact le_iSup (fun j => ((a j : ℝ≥0∞) : EReal)) i
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hi
  rw [h_ennreal]
  refine le_antisymm ?_
    (iSup_le fun i => add_le_add_left (le_iSup (fun j => ((a j : ℝ≥0∞) : EReal)) i) (c : EReal))
  rw [add_coe_le_iff]
  refine iSup_le fun i => ?_
  rw [← add_coe_le_iff]
  exact le_iSup (fun j => ((a j : ℝ≥0∞) : EReal) + (c : EReal)) i

/-! ### 2. Separable pointwise conjugate and pairing integrability -/

private lemma conjugate_eq_iSup_denseSeq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {f : E → ℝ} (hf : Continuous f) (y : E) :
    conjugate (fun ξ => (f ξ : EReal)) (innerSL ℝ y) =
      ⨆ k : ℕ, ((inner ℝ y (TopologicalSpace.denseSeq E k) -
        f (TopologicalSpace.denseSeq E k) : ℝ) : EReal) := by
  let d : ℕ → E := TopologicalSpace.denseSeq E
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  set M : EReal := ⨆ k : ℕ, ((inner ℝ y (d k) - f (d k) : ℝ) : EReal)
  refine le_antisymm ?_ ?_
  · let S : Set E := {ξ : E | ((inner ℝ y ξ - f ξ : ℝ) : EReal) ≤ M}
    have h_cont : Continuous (fun ξ : E => ((inner ℝ y ξ - f ξ : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((continuous_const.inner continuous_id).sub hf)
    have hS_closed : IsClosed S := isClosed_le h_cont continuous_const
    have hS_range : range d ⊆ S := by
      rintro _ ⟨k, rfl⟩
      exact le_iSup (fun k : ℕ => ((inner ℝ y (d k) - f (d k) : ℝ) : EReal)) k
    refine iSup_le fun ξ => ?_
    have hξ : ((inner ℝ y ξ - f ξ : ℝ) : EReal) ≤ M :=
      hS_closed.closure_subset_iff.mpr hS_range (hd ξ)
    rw [innerSL_apply_apply, ← EReal.coe_sub]
    exact hξ
  · refine iSup_le fun k => ?_
    simpa only [conjugate, innerSL_apply_apply, EReal.coe_sub] using
      le_iSup (fun ξ : E => ((innerSL ℝ y) ξ : EReal) - (f ξ : EReal)) (d k)

private lemma aemeasurable_pointwise_conjugate
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {q : ℝ≥0∞} {g : X → E → ℝ}
    (hmeas : ∀ ξ : E, AEStronglyMeasurable (fun x => g x ξ) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (g x))
    (v : Lp E q μ) :
    AEMeasurable (fun x => conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))) μ := by
  let d : ℕ → E := TopologicalSpace.denseSeq E
  have hk_meas : ∀ k : ℕ,
      AEMeasurable (fun x => ((inner ℝ (v x) (d k) - g x (d k) : ℝ) : EReal)) μ := by
    intro k
    have h_real : AEStronglyMeasurable (fun x => inner ℝ (v x) (d k) - g x (d k)) μ :=
      ((Lp.aestronglyMeasurable v).inner aestronglyMeasurable_const).sub (hmeas (d k))
    exact continuous_coe_real_ereal.measurable.comp_aemeasurable h_real.aemeasurable
  refine (AEMeasurable.iSup hk_meas).congr ?_
  filter_upwards [hcont] with x hx
  exact (conjugate_eq_iSup_denseSeq hx (v x)).symm

private lemma integrable_inner_lp
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (v : Lp E q μ) (u : Lp E p μ) :
    Integrable (fun x => inner ℝ (v x) (u x)) μ := by
  have hq_p : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  exact (L1.integrable_coeFn ((innerSL ℝ).holder 1 v u)).congr ((innerSL ℝ).coeFn_holder v u)

/-! ### 3. Main theorems -/

/-- **Convex conjugate of an extended integral functional on `L^p`** (Ekeland–Témam, Chapter IX,
§2.1, Proposition 2.1 and Remark 2.1, printed pp. 271–273, PDF pp. 286–288, Carathéodory case):
let `(X, μ)` be a σ-finite measure space, `E` a separable real inner product space, and
`1 ≤ p, q ≤ ∞` Hölder conjugate exponents. Let `g : X → E → ℝ` be a Carathéodory integrand whose
negative part has finite Lebesgue integral along every `u ∈ L^p(μ; E)` and which is integrable
along at least one `u₀ ∈ L^p(μ; E)`. Then for every `v ∈ L^q(μ; E)`, the Fenchel conjugate of the
extended integral functional
`u ↦ ∫⁺ g(x, u(x)) dμ(x) - ∫⁻ (-g(x, u(x))) dμ(x)`
at `(innerSL ℝ).lpPairing μ q p v` equals the extended integral of the pointwise conjugate
`x ↦ conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))`. -/
theorem conjugate_extended_integral
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {g : X → E → ℝ}
    (hmeas : ∀ ξ : E, AEStronglyMeasurable (fun x => g x ξ) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (g x))
    (hneg : ∀ u : Lp E p μ, (∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ) ≠ ⊤)
    (hu₀ : ∃ u₀ : Lp E p μ, Integrable (fun x => g x (u₀ x)) μ)
    (v : Lp E q μ) :
    conjugate
        (fun u : Lp E p μ =>
          ((∫⁻ x, ENNReal.ofReal (g x (u x)) ∂μ : ℝ≥0∞) : EReal) -
            ((∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ : ℝ≥0∞) : EReal))
        ((innerSL ℝ).lpPairing μ q p v) =
      ((∫⁻ x, (conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))).toENNReal ∂μ : ℝ≥0∞) :
          EReal) -
        ((∫⁻ x, (-(conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x)))).toENNReal ∂μ :
            ℝ≥0∞) : EReal) := by
  classical
  set G : Lp E p μ → EReal := fun u =>
    ((∫⁻ x, ENNReal.ofReal (g x (u x)) ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ : ℝ≥0∞) : EReal)
  set Φ : X → EReal := fun x => conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))
  set pair : Lp E p μ →L[ℝ] ℝ := (innerSL ℝ).lpPairing μ q p v
  have hq_p : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  refine le_antisymm ?_ ?_
  · -- Upper bound: pointwise Fenchel inequality integrated over `X`.
    refine iSup_le fun u => ?_
    have hgu_meas : AEStronglyMeasurable (fun x => g x (u x)) μ :=
      AnalysisBase.Lp.aestronglyMeasurable_nemytskii hmeas hcont (Lp.aestronglyMeasurable u)
    rcases extended_integral_eq_coe_or_top hgu_meas (hneg u) with ⟨hgu_int, hGu_eq⟩ | hGu_top
    · have hvu_int : Integrable (fun x => inner ℝ (v x) (u x)) μ := integrable_inner_lp v u
      have hpair_u : pair u = ∫ x, inner ℝ (v x) (u x) ∂μ :=
        (innerSL ℝ).lpPairing_eq_integral v u
      let fu : X → ℝ := fun x => inner ℝ (v x) (u x) - g x (u x)
      have hfu_int : Integrable fu μ := hvu_int.sub hgu_int
      have h_diff_eq : (pair u : EReal) - G u = ((∫ x, fu x ∂μ : ℝ) : EReal) := by
        change (pair u : EReal) -
          (((∫⁻ x, ENNReal.ofReal (g x (u x)) ∂μ : ℝ≥0∞) : EReal) -
            ((∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ : ℝ≥0∞) : EReal)) = _
        rw [hpair_u, hGu_eq, ← EReal.coe_sub, ← integral_sub hvu_int hgu_int]
      rw [h_diff_eq, coe_integral_eq_lintegral_sub hfu_int]
      have hfu_le_Φ : ∀ x, (fu x : EReal) ≤ Φ x := by
        intro x
        simpa only [Φ, conjugate, innerSL_apply_apply, EReal.coe_sub, fu] using
          le_iSup (fun ξ : E => ((innerSL ℝ (v x)) ξ : EReal) - (g x ξ : EReal)) (u x)
      refine EReal.sub_le_sub ?_ ?_
      · rw [EReal.coe_ennreal_le_coe_ennreal_iff]
        refine lintegral_mono fun x => ?_
        simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal (hfu_le_Φ x)
      · rw [EReal.coe_ennreal_le_coe_ennreal_iff]
        refine lintegral_mono fun x => ?_
        have hneg_le : -Φ x ≤ ((-fu x : ℝ) : EReal) := by
          simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hfu_le_Φ x)
        simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hneg_le
    · change (pair u : EReal) -
        (((∫⁻ x, ENNReal.ofReal (g x (u x)) ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ : ℝ≥0∞) : EReal)) ≤ _
      rw [hGu_top]
      change (pair u : EReal) + (⊥ : EReal) ≤ _
      simp
  · -- Lower bound: explicit finite-candidate near-maximizers on `spanningSets μ N`.
    obtain ⟨u₀, hu₀_int⟩ := hu₀
    let d : ℕ → E := TopologicalSpace.denseSeq E
    let g₀_mk : X → ℝ := hu₀_int.aestronglyMeasurable.mk (fun x => g x (u₀ x))
    have hg₀_meas : Measurable g₀_mk :=
      hu₀_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg₀_ae : (fun x => g x (u₀ x)) =ᵐ[μ] g₀_mk := hu₀_int.aestronglyMeasurable.ae_eq_mk
    let g_mk : ℕ → X → ℝ := fun k => (hmeas (d k)).mk (fun x => g x (d k))
    have hg_meas : ∀ k, Measurable (g_mk k) :=
      fun k => (hmeas (d k)).stronglyMeasurable_mk.measurable
    have hg_ae : ∀ k, (fun x => g x (d k)) =ᵐ[μ] g_mk k := fun k => (hmeas (d k)).ae_eq_mk
    let score₀ : X → ℝ := fun x => inner ℝ (v x) (u₀ x) - g₀_mk x
    let val : ℕ → X → ℝ := fun k x => inner ℝ (v x) (d k) - g_mk k x
    have hscore₀_meas : Measurable score₀ :=
      (((Lp.stronglyMeasurable v).inner (Lp.stronglyMeasurable u₀)).measurable).sub hg₀_meas
    have hval_meas : ∀ k, Measurable (val k) := fun k =>
      (((Lp.stronglyMeasurable v).inner stronglyMeasurable_const).measurable).sub (hg_meas k)
    let m₀ : X → ℝ := fun x => inner ℝ (v x) (u₀ x) - g x (u₀ x)
    have hm₀_int : Integrable m₀ μ := (integrable_inner_lp v u₀).sub hu₀_int
    have hm₀_le_Φ : ∀ x, (m₀ x : EReal) ≤ Φ x := by
      intro x
      simpa only [Φ, conjugate, innerSL_apply_apply, EReal.coe_sub, m₀] using
        le_iSup (fun ξ : E => ((innerSL ℝ (v x)) ξ : EReal) - (g x ξ : EReal)) (u₀ x)
    have hΦ_meas : AEMeasurable Φ μ := aemeasurable_pointwise_conjugate hmeas hcont v
    -- Recursive construction of `(cand N j, score N j)` testing `d 0, ..., d (j - 1)`.
    let effVal : ℕ → ℕ → X → ℝ := fun N k x =>
      if x ∈ spanningSets μ N ∧ |g_mk k x| ≤ (N : ℝ) then max (score₀ x) (val k x) else score₀ x
    let stepPair : ℕ → ℕ → (X → E) × (X → ℝ) := fun N j =>
      Nat.rec ((u₀ : X → E), score₀)
        (fun k prev =>
          let A : Set X :=
            spanningSets μ N ∩ {x : X | |g_mk k x| ≤ (N : ℝ)} ∩ {x : X | prev.2 x < val k x}
          (A.piecewise (fun _ => d k) prev.1, fun x => max (prev.2 x) (effVal N k x))) j
    let cand : ℕ → ℕ → X → E := fun N j => (stepPair N j).1
    let score : ℕ → ℕ → X → ℝ := fun N j => (stepPair N j).2
    have hscore_succ : ∀ N j x, score N (j + 1) x = max (score N j x) (effVal N j x) :=
      fun _ _ _ => rfl
    have hscore₀_le : ∀ N j x, score₀ x ≤ score N j x := by
      intro N j x
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact ih.trans (le_max_left _ _)
    have hscore_meas : ∀ N j, Measurable (score N j) := by
      intro N j
      induction j with
      | zero => exact hscore₀_meas
      | succ j ih =>
        have h_adm : MeasurableSet {x : X | x ∈ spanningSets μ N ∧ |g_mk j x| ≤ (N : ℝ)} :=
          (measurableSet_spanningSets μ N).inter
            (measurableSet_le (hg_meas j).abs measurable_const)
        have heff_meas : Measurable (effVal N j) :=
          Measurable.ite h_adm (hscore₀_meas.max (hval_meas j)) hscore₀_meas
        exact ih.max heff_meas
    let A_set : ℕ → ℕ → Set X := fun N j =>
      spanningSets μ N ∩ {x : X | |g_mk j x| ≤ (N : ℝ)} ∩ {x : X | score N j x < val j x}
    have hcand_succ : ∀ N j, cand N (j + 1) = (A_set N j).piecewise (fun _ => d j) (cand N j) :=
      fun _ _ => rfl
    have hA_meas : ∀ N j, MeasurableSet (A_set N j) := fun N j =>
      ((measurableSet_spanningSets μ N).inter
        (measurableSet_le (hg_meas j).abs measurable_const)).inter
        (measurableSet_lt (hscore_meas N j) (hval_meas j))
    have hA_fin : ∀ N j, μ (A_set N j) < ⊤ := fun N j =>
      (measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt
        (measure_spanningSets_lt_top μ N)
    have hcand_memLp : ∀ N j, MemLp (cand N j) p μ := by
      intro N j
      induction j with
      | zero => exact Lp.memLp u₀
      | succ j ih =>
        rw [hcand_succ]
        have hconst : MemLp (fun _ : X => d j) p (μ.restrict (A_set N j)) :=
          (memLp_indicator_iff_restrict (hA_meas N j).nullMeasurableSet).mp
            (memLp_indicator_const p (hA_meas N j).nullMeasurableSet (d j)
              (Or.inr (hA_fin N j).ne))
        exact MemLp.piecewise (hA_meas N j).nullMeasurableSet hconst (ih.restrict (A_set N j)ᶜ)
    have hcand_int : ∀ N j, Integrable (fun x => g x (cand N j x)) μ := by
      intro N j
      induction j with
      | zero => exact hu₀_int
      | succ j ih =>
        have h_pw : (fun x => g x (cand N (j + 1) x)) =
            (A_set N j).piecewise (fun x => g x (d j)) (fun x => g x (cand N j x)) := by
          ext x
          rw [hcand_succ]
          by_cases hx : x ∈ A_set N j <;> simp [hx]
        rw [h_pw]
        have hg_mk_on : IntegrableOn (g_mk j) (A_set N j) μ := by
          refine (integrableOn_const (C := (N : ℝ)) (hs := (hA_fin N j).ne)).mono'
            (hg_meas j).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (hA_meas N j)] with x hx
          exact (Real.norm_eq_abs _).trans_le hx.1.2
        have hg_on : IntegrableOn (fun x => g x (d j)) (A_set N j) μ :=
          hg_mk_on.congr_fun_ae (ae_restrict_of_ae (hg_ae j).symm)
        exact Integrable.piecewise (hA_meas N j).nullMeasurableSet hg_on ih.integrableOn
    -- Pointwise link between `score N j` and `cand N j` almost everywhere.
    have h_all_ae : ∀ᵐ x ∂μ, g x (u₀ x) = g₀_mk x ∧ ∀ k, g x (d k) = g_mk k x :=
      hg₀_ae.and (ae_all_iff.mpr hg_ae)
    have hscore_eq_cand : ∀ N j, ∀ᵐ x ∂μ,
        score N j x = inner ℝ (v x) (cand N j x) - g x (cand N j x) := by
      intro N j
      filter_upwards [h_all_ae] with x ⟨hx₀, hxk⟩
      induction j with
      | zero =>
        change inner ℝ (v x) (u₀ x) - g₀_mk x = inner ℝ (v x) (u₀ x) - g x (u₀ x)
        rw [hx₀]
      | succ j ih =>
        rw [hscore_succ, hcand_succ]
        by_cases hxA : x ∈ A_set N j
        · simp only [piecewise_eq_of_mem _ _ _ hxA]
          have h_adm : x ∈ spanningSets μ N ∧ |g_mk j x| ≤ (N : ℝ) := hxA.1
          have h_lt : score N j x < val j x := hxA.2
          have heff : effVal N j x = val j x := by
            simp only [effVal, ite_eq_left h_adm]
            exact max_eq_right ((hscore₀_le N j x).trans h_lt.le)
          rw [heff, max_eq_right h_lt.le]
          dsimp only [val]
          rw [hxk j]
        · simp only [piecewise_eq_of_notMem _ _ _ hxA, ← ih]
          by_cases h_adm : x ∈ spanningSets μ N ∧ |g_mk j x| ≤ (N : ℝ)
          · have h_le : val j x ≤ score N j x := by
              by_contra hnot
              exact hxA ⟨h_adm, lt_of_not_ge hnot⟩
            simp only [effVal, ite_eq_left h_adm]
            exact max_eq_left (max_le (hscore₀_le N j x) h_le)
          · simp only [effVal, ite_eq_right h_adm]
            exact max_eq_left (hscore₀_le N j x)
    -- Monotonicity of `score N (N + 1) x` with respect to `N`.
    have heff_mono : ∀ N k x, effVal N k x ≤ effVal (N + 1) k x := by
      intro N k x
      dsimp only [effVal]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        exact h2 ⟨spanningSets_mono N.le_succ h1.1,
          h1.2.trans (Nat.cast_le.mpr N.le_succ)⟩
      · exact le_max_left _ _
      · exact le_rfl
    have hscore_mono_N : ∀ N j x, score N j x ≤ score (N + 1) j x := by
      intro N j x
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [hscore_succ, hscore_succ]
        exact max_le_max ih (heff_mono N j x)
    let φSeq : ℕ → X → ℝ := fun N x => score N (N + 1) x
    have hφSeq_mono : ∀ x, Monotone (fun N => φSeq N x) := by
      intro x
      refine monotone_nat_of_le_succ fun N => ?_
      calc score N (N + 1) x
        _ ≤ score (N + 1) (N + 1) x := hscore_mono_N N (N + 1) x
        _ ≤ max (score (N + 1) (N + 1) x) (effVal (N + 1) (N + 1) x) := le_max_left _ _
        _ = score (N + 1) (N + 2) x := rfl
    have h_eff_le_score : ∀ N k j x, k < j → effVal N k x ≤ score N j x := by
      intro N k j x hkj
      induction j with
      | zero => exact (Nat.not_lt_zero k hkj).elim
      | succ j ih =>
        rw [hscore_succ]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | rfl
        · exact (ih hlt).trans (le_max_left _ _)
        · exact le_max_right _ _
    -- Pointwise convergence of `ENNReal.ofReal (φSeq N x - score₀ x)` to `(Φ x - m₀ x).toENNReal`.
    let ψSeq : ℕ → X → ℝ≥0∞ := fun N x => ENNReal.ofReal (φSeq N x - score₀ x)
    have hψSeq_meas : ∀ N, Measurable (ψSeq N) :=
      fun N => ENNReal.measurable_ofReal.comp ((hscore_meas N (N + 1)).sub hscore₀_meas)
    have hψSeq_mono : Monotone ψSeq := by
      intro N₁ N₂ hN x
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hφSeq_mono x hN) (score₀ x))
    have hψSeq_iSup :
        (fun x => ⨆ N : ℕ, ψSeq N x) =ᵐ[μ] fun x => (Φ x - (m₀ x : EReal)).toENNReal := by
      filter_upwards [hcont, h_all_ae, ae_all_iff.mpr fun N => hscore_eq_cand N (N + 1)] with
        x hx_cont ⟨hx₀, hxk⟩ hx_eq
      have hm₀_eq_score₀ : m₀ x = score₀ x := by
        dsimp only [m₀, score₀]
        rw [hx₀]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun N => ?_
        have hφN_le : (φSeq N x : EReal) ≤ Φ x := by
          dsimp only [φSeq]
          rw [hx_eq N]
          simpa only [Φ, conjugate, innerSL_apply_apply, EReal.coe_sub] using
            le_iSup (fun ξ : E => ((innerSL ℝ (v x)) ξ : EReal) - (g x ξ : EReal))
              (cand N (N + 1) x)
        have hsub_le : ((φSeq N x - m₀ x : ℝ) : EReal) ≤ Φ x - (m₀ x : EReal) := by
          rw [EReal.coe_sub]
          exact EReal.sub_le_sub hφN_le le_rfl
        simpa only [ψSeq, hm₀_eq_score₀, EReal.real_coe_toENNReal] using
          EReal.toENNReal_le_toENNReal hsub_le
      · have hΦ_le_sup :
            Φ x ≤ ((⨆ N : ℕ, ψSeq N x : ℝ≥0∞) : EReal) + (m₀ x : EReal) := by
          dsimp only [Φ]
          rw [conjugate_eq_iSup_denseSeq hx_cont (v x)]
          refine iSup_le fun k => ?_
          obtain ⟨N₁, hN₁⟩ := (eventually_atTop.mp (eventually_mem_spanningSets μ x))
          obtain ⟨N₂, hN₂⟩ := exists_nat_ge |g_mk k x|
          let N : ℕ := max k (max N₁ N₂)
          have hkN : k < N + 1 := Nat.lt_succ_of_le (le_max_left k _)
          have hxSN : x ∈ spanningSets μ N :=
            hN₁ N ((le_max_left N₁ N₂).trans (le_max_right k _))
          have hxgN : |g_mk k x| ≤ (N : ℝ) :=
            hN₂.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_right k _)))
          have heff_eq : effVal N k x = max (score₀ x) (val k x) :=
            ite_eq_left ⟨hxSN, hxgN⟩
          have hval_le : inner ℝ (v x) (d k) - g x (d k) ≤ φSeq N x := by
            have h1 : inner ℝ (v x) (d k) - g x (d k) = val k x := by
              dsimp only [val]
              rw [hxk k]
            rw [h1]
            exact (le_max_right (score₀ x) (val k x)).trans
              (heff_eq.symm ▸ h_eff_le_score N k (N + 1) x hkN)
          have h_nonneg : 0 ≤ φSeq N x - score₀ x := sub_nonneg.mpr (hscore₀_le N (N + 1) x)
          have h_coe_ψ : ((ψSeq N x : ℝ≥0∞) : EReal) = ((φSeq N x - m₀ x : ℝ) : EReal) := by
            dsimp only [ψSeq]
            rw [coe_ennreal_eq_coe_toReal ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal h_nonneg, hm₀_eq_score₀]
          calc ((inner ℝ (v x) (d k) - g x (d k) : ℝ) : EReal)
            _ ≤ (φSeq N x : EReal) := EReal.coe_le_coe_iff.mpr hval_le
            _ = ((φSeq N x - m₀ x : ℝ) : EReal) + (m₀ x : EReal) := by
                rw [← EReal.coe_add, sub_add_cancel]
            _ = ((ψSeq N x : ℝ≥0∞) : EReal) + (m₀ x : EReal) := by rw [h_coe_ψ]
            _ ≤ ((⨆ M : ℕ, ψSeq M x : ℝ≥0∞) : EReal) + (m₀ x : EReal) :=
                add_le_add_left
                  (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup (fun M => ψSeq M x) N)) _
        have hsub_le : Φ x - (m₀ x : EReal) ≤ ((⨆ N : ℕ, ψSeq N x : ℝ≥0∞) : EReal) := by
          rw [sub_eq_add_neg, ← EReal.coe_neg, add_coe_le_iff, neg_neg]
          exact hΦ_le_sup
        simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hsub_le
    -- Monotone convergence of `∫⁻ ψSeq N` and comparison with `conjugate G pair`.
    rw [ereal_lintegral_eq_add_integral_of_ae_le hΦ_meas hm₀_int (Eventually.of_forall hm₀_le_Φ),
      lintegral_congr_ae hψSeq_iSup.symm, lintegral_iSup hψSeq_meas hψSeq_mono,
      iSup_coe_ennreal_add_coe]
    refine iSup_le fun N => ?_
    let uN : Lp E p μ := (hcand_memLp N (N + 1)).toLp (cand N (N + 1))
    have huN_ae : (uN : X → E) =ᵐ[μ] cand N (N + 1) := (hcand_memLp N (N + 1)).coeFn_toLp
    have hguN_int : Integrable (fun x => g x (uN x)) μ :=
      (hcand_int N (N + 1)).congr (huN_ae.symm.mono fun x hx => by dsimp only; rw [hx])
    have hGuN_eq : G uN = ((∫ x, g x (uN x) ∂μ : ℝ) : EReal) :=
      (coe_integral_eq_lintegral_sub hguN_int).symm
    have hvuN_int : Integrable (fun x => inner ℝ (v x) (uN x)) μ := integrable_inner_lp v uN
    have hφN_ae : φSeq N =ᵐ[μ] fun x => inner ℝ (v x) (uN x) - g x (uN x) := by
      filter_upwards [hscore_eq_cand N (N + 1), huN_ae] with x hx_eq hxuN
      dsimp only [φSeq]
      rw [hx_eq, hxuN]
    have hscore₀_ae : score₀ =ᵐ[μ] m₀ := by
      filter_upwards [hg₀_ae] with x hx₀
      dsimp only [score₀, m₀]
      rw [hx₀]
    have hφN_int : Integrable (φSeq N) μ := (hvuN_int.sub hguN_int).congr hφN_ae.symm
    have hscore₀_int : Integrable score₀ μ := hm₀_int.congr hscore₀_ae.symm
    have hdiff_int : Integrable (fun x => φSeq N x - score₀ x) μ := hφN_int.sub hscore₀_int
    have hdiff_nn : 0 ≤ᵐ[μ] fun x => φSeq N x - score₀ x :=
      Eventually.of_forall fun x => sub_nonneg.mpr (hscore₀_le N (N + 1) x)
    have hψN_fin : (∫⁻ x, ψSeq N x ∂μ) ≠ ⊤ :=
      (lintegral_ofReal_lt_top_of_integrable hdiff_int).ne
    have hψN_eq : ((∫⁻ x, ψSeq N x ∂μ : ℝ≥0∞) : EReal) =
        ((∫ x, (φSeq N x - score₀ x) ∂μ : ℝ) : EReal) := by
      rw [coe_ennreal_eq_coe_toReal hψN_fin,
        ← integral_eq_lintegral_of_nonneg_ae hdiff_nn hdiff_int.aestronglyMeasurable]
    have hm₀_int_congr : ∫ x, m₀ x ∂μ = ∫ x, score₀ x ∂μ := integral_congr_ae hscore₀_ae.symm
    have hsum_eq :
        ((∫⁻ x, ψSeq N x ∂μ : ℝ≥0∞) : EReal) + ((∫ x, m₀ x ∂μ : ℝ) : EReal) =
          (pair uN : EReal) - G uN := by
      rw [hψN_eq, hm₀_int_congr, ← EReal.coe_add, ← integral_add hdiff_int hscore₀_int]
      have h_cancel : (fun x => φSeq N x - score₀ x + score₀ x) = φSeq N := by
        ext x
        ring
      rw [h_cancel, integral_congr_ae hφN_ae, integral_sub hvuN_int hguN_int, EReal.coe_sub,
        ← hGuN_eq, (innerSL ℝ).lpPairing_eq_integral v uN]
      rfl
    rw [hsum_eq]
    exact le_iSup (fun u : Lp E p μ => (pair u : EReal) - G u) uN

/-- **Convex conjugate of an integral functional on `L^p`** (Ekeland–Témam, Chapter IV, §1.2,
Proposition 1.2, printed p. 78, PDF p. 93): let `(X, μ)` be a σ-finite measure space, `E` a
separable real inner product space, and `1 ≤ p, q ≤ ∞` Hölder conjugate exponents. Let
`g : X → E → ℝ` be a Carathéodory integrand such that `x ↦ g x (u x)` is integrable for every
`u ∈ L^p(μ; E)`. Then for every `v ∈ L^q(μ; E)`, the Fenchel conjugate of
`u ↦ ((∫ x, g x (u x) ∂μ : ℝ) : EReal)` at `(innerSL ℝ).lpPairing μ q p v` equals the extended
Lebesgue integral of the pointwise conjugate
`x ↦ conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))`. -/
theorem conjugate_integral
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {g : X → E → ℝ}
    (hmeas : ∀ ξ : E, AEStronglyMeasurable (fun x => g x ξ) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (g x))
    (hint : ∀ u : Lp E p μ, Integrable (fun x => g x (u x)) μ)
    (v : Lp E q μ) :
    conjugate (fun u : Lp E p μ => ((∫ x, g x (u x) ∂μ : ℝ) : EReal))
        ((innerSL ℝ).lpPairing μ q p v) =
      ((∫⁻ x, (conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))).toENNReal ∂μ : ℝ≥0∞) :
          EReal) -
        ((∫⁻ x, (-(conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x)))).toENNReal ∂μ :
            ℝ≥0∞) : EReal) := by
  have hfun : (fun u : Lp E p μ => ((∫ x, g x (u x) ∂μ : ℝ) : EReal)) =
      fun u : Lp E p μ =>
        ((∫⁻ x, ENNReal.ofReal (g x (u x)) ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ : ℝ≥0∞) : EReal) := by
    ext u
    exact coe_integral_eq_lintegral_sub (hint u)
  rw [hfun]
  exact conjugate_extended_integral hmeas hcont
    (fun u => (lintegral_ofReal_lt_top_of_integrable (hint u).neg).ne)
    ⟨0, hint 0⟩ v

end AnalysisBase.Convex
