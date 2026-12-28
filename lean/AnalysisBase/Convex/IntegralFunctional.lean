/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Extended-real integral functionals

The extended integral `erealIntegral μ f` of an extended-real function is the integral of its
positive part minus the integral of its negative part, computed with `lintegral`. In every use
here the negative part is integrable (the integrand has an integrable real lower bound), so the
difference `∞ - ∞` never occurs; the definition is nevertheless total.

For an integrand `g x z`, convex and measurable, with an integrable lower bound `β x ≤ g x z`,
the functional `u ↦ ∫ g x (u x)` is lower semicontinuous for the weak topology of
`Lp E p μ`, as an extended-real function with value `⊤` when the integral diverges.

## Main results

* `AnalysisBase.Convex.erealIntegral`: the extended integral.
* `AnalysisBase.Convex.erealIntegral_coe_eq`: it equals the Bochner integral on integrable real
  functions.
* `AnalysisBase.Convex.erealIntegral_coe_lt_top_iff`: for real functions bounded below by an
  integrable function, it is finite exactly when the function is integrable.
* `AnalysisBase.Convex.weak_lowerSemicontinuous_integral`: topological weak lower
  semicontinuity on `WeakSpace ℝ (Lp E p μ)`.
* `AnalysisBase.Convex.weighted_integral_le_liminf_of_weakly_tendsto`: the weighted `liminf`
  inequality used by the existence proofs (paper lines 1944–1952 and 1960–1962).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AnalysisBase.Convex

/-- The extended integral of an extended-real function: the integral of the positive part minus
the integral of the negative part. -/
noncomputable def erealIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem erealIntegral_coe_unfold (f : α → ℝ) :
    erealIntegral μ (fun x => (f x : EReal)) =
      ((∫⁻ x, ENNReal.ofReal (f x) ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, ENNReal.ofReal (-f x) ∂μ : ℝ≥0∞) : EReal) := by
  simp [erealIntegral]

/-- The extended integral only depends on the almost-everywhere class of the integrand. -/
theorem erealIntegral_congr_ae {f g : α → EReal} (h : f =ᵐ[μ] g) :
    erealIntegral μ f = erealIntegral μ g := by
  have e1 : ∫⁻ x, (f x).toENNReal ∂μ = ∫⁻ x, (g x).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
  have e2 : ∫⁻ x, (-f x).toENNReal ∂μ = ∫⁻ x, (-g x).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
  unfold erealIntegral
  rw [e1, e2]

/-- Monotonicity of the extended integral. -/
theorem erealIntegral_mono_ae {f g : α → EReal} (h : f ≤ᵐ[μ] g) :
    erealIntegral μ f ≤ erealIntegral μ g := by
  unfold erealIntegral
  refine EReal.sub_le_sub ?_ ?_
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (h.mono fun x hx => EReal.toENNReal_le_toENNReal hx))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (h.mono fun x hx =>
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx)))

/-- On integrable real functions the extended integral is the Bochner integral. -/
theorem erealIntegral_coe_eq (f : α → ℝ) (hf : Integrable f μ) :
    erealIntegral μ (fun x => (f x : EReal)) = (∫ x, f x ∂μ : ℝ) := by
  rw [erealIntegral_coe_unfold, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub, EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne]
  have hn : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ < ⊤ := hf.neg.lintegral_lt_top
  rw [EReal.coe_ennreal_toReal hn.ne]

/-- A function bounded below by an integrable function has a finite negative part. -/
theorem lintegral_ofReal_neg_lt_top {f b : α → ℝ} (hb : Integrable b μ)
    (hbound : ∀ᵐ x ∂μ, b x ≤ f x) : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ < ⊤ := by
  have hn : ∫⁻ x, ENNReal.ofReal (-b x) ∂μ < ⊤ := hb.neg.lintegral_lt_top
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hn
  filter_upwards [hbound] with x hx
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For a real function bounded below by an integrable function, the extended integral is finite
exactly when the function is integrable. -/
theorem erealIntegral_coe_lt_top_iff (f b : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hb : Integrable b μ) (hbound : ∀ᵐ x ∂μ, b x ≤ f x) :
    erealIntegral μ (fun x => (f x : EReal)) < ⊤ ↔ Integrable f μ := by
  constructor
  · intro h
    rw [erealIntegral_coe_unfold] at h
    have hB := lintegral_ofReal_neg_lt_top hb hbound
    have hA : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ := by
      by_contra hA
      have hA' : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ⊤ := not_lt_top_iff.mp hA
      rw [hA', EReal.coe_ennreal_top, EReal.top_sub (by simpa using hB.ne)] at h
      exact lt_irrefl _ h
    have hfb : Integrable (fun x => f x - b x) μ := by
      refine ⟨hf.sub hb.aestronglyMeasurable, ?_⟩
      have hnn : 0 ≤ᵐ[μ] fun x => f x - b x := by
        filter_upwards [hbound] with x hx
        simpa using hx
      rw [hasFiniteIntegral_iff_ofReal hnn]
      have hbn : ∫⁻ x, ENNReal.ofReal (-b x) ∂μ < ⊤ := hb.neg.lintegral_lt_top
      have hle : ∫⁻ x, ENNReal.ofReal (f x - b x) ∂μ ≤
          (∫⁻ x, ENNReal.ofReal (f x) ∂μ) + ∫⁻ x, ENNReal.ofReal (-b x) ∂μ := by
        rw [← lintegral_add_left' hf.aemeasurable.ennreal_ofReal]
        refine lintegral_mono fun x => ?_
        have := ENNReal.ofReal_add_le (p := f x) (q := -b x)
        simpa [sub_eq_add_neg] using this
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hA, hbn⟩)
    have := hfb.add hb
    convert this using 1
    ext x
    simp
  · intro h
    rw [erealIntegral_coe_eq f h]
    exact EReal.coe_lt_top _

/-- Splitting the extended integral of a function bounded below by an integrable `β`: it is the
(possibly infinite) integral of the nonnegative function `f - β` plus the real number `∫ β`. -/
theorem erealIntegral_coe_eq_add (f β : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hβ : Integrable β μ) (hlow : ∀ᵐ x ∂μ, β x ≤ f x) :
    erealIntegral μ (fun x => (f x : EReal)) =
      ((∫⁻ x, ENNReal.ofReal (f x - β x) ∂μ : ℝ≥0∞) : EReal) + ((∫ x, β x ∂μ : ℝ) : EReal) := by
  have hnn : 0 ≤ᵐ[μ] fun x => f x - β x := by
    filter_upwards [hlow] with x hx
    simpa using hx
  by_cases hint : Integrable f μ
  · have hfb : Integrable (fun x => f x - β x) μ := hint.sub hβ
    rw [erealIntegral_coe_eq f hint, ← ofReal_integral_eq_lintegral_ofReal hfb hnn,
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hnn), ← EReal.coe_add,
      integral_sub hint hβ]
    congr 1
    ring
  · have h1 : erealIntegral μ (fun x => (f x : EReal)) = ⊤ := by
      by_contra h
      exact hint ((erealIntegral_coe_lt_top_iff f β hf hβ hlow).mp (lt_top_iff_ne_top.mpr h))
    have h2 : ∫⁻ x, ENNReal.ofReal (f x - β x) ∂μ = ⊤ := by
      by_contra h
      apply hint
      have hfb : Integrable (fun x => f x - β x) μ :=
        ⟨hf.sub hβ.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
          (lt_top_iff_ne_top.mpr h)⟩
      have := hfb.add hβ
      convert this using 1
      ext x
      simp
    rw [h1, h2, EReal.coe_ennreal_top, EReal.top_add_coe]

/-- The splitting characterizes sublevel sets of the extended integral. -/
theorem erealIntegral_coe_le_coe_iff (f β : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hβ : Integrable β μ) (hlow : ∀ᵐ x ∂μ, β x ≤ f x) (y : ℝ) :
    erealIntegral μ (fun x => (f x : EReal)) ≤ (y : EReal) ↔
      (∫ x, β x ∂μ) ≤ y ∧
        ∫⁻ x, ENNReal.ofReal (f x - β x) ∂μ ≤ ENNReal.ofReal (y - ∫ x, β x ∂μ) := by
  rw [erealIntegral_coe_eq_add f β hf hβ hlow]
  set t := ∫⁻ x, ENNReal.ofReal (f x - β x) ∂μ with ht
  set I := ∫ x, β x ∂μ with hI
  by_cases htop : t = ⊤
  · rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe]
    simp
  · rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h0 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
    constructor
    · intro h
      have hIy : I ≤ y := by linarith
      refine ⟨hIy, ?_⟩
      have h' : ENNReal.ofReal t.toReal ≤ ENNReal.ofReal (y - I) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      rwa [ENNReal.ofReal_toReal htop] at h'
    · rintro ⟨hIy, h⟩
      have h' : ENNReal.ofReal t.toReal ≤ ENNReal.ofReal (y - I) := by
        rw [ENNReal.ofReal_toReal htop]; exact h
      have := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ y - I by linarith)).mp h'
      linarith

section WeakLsc

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- For an a.e. measurable `g`, the composition with an `Lp` element is a.e. measurable. -/
theorem aemeasurable_comp_lp [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : ℝ≥0∞}
    (g : α → E → ℝ) (hg : Measurable (Function.uncurry g))
    (v : Lp E p μ) : AEMeasurable (fun x => g x (v x)) μ :=
  hg.comp_aemeasurable (aemeasurable_id.prodMk (Lp.aestronglyMeasurable v).aemeasurable)

/-- The shifted functional `u ↦ ∫ (g x (u x) - β x)` (an integral of nonnegative terms, in
`[0, ∞]`) used to localize the extended integral. -/
noncomputable def shiftedIntegral {p : ℝ≥0∞} (μ : Measure α) (g : α → E → ℝ) (β : α → ℝ)
    (v : Lp E p μ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (g x (v x) - β x) ∂μ

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sublevel sets of the shifted functional of a convex integrand are convex. -/
theorem convex_sublevel_shiftedIntegral {p : ℝ≥0∞} (g : α → E → ℝ)
    (hg : Measurable (Function.uncurry g)) (hc : ∀ᵐ x ∂μ, ConvexOn ℝ univ (g x))
    (β : α → ℝ) (hβ : AEMeasurable β μ) (hlow : ∀ᵐ x ∂μ, ∀ z, β x ≤ g x z) (c : ℝ≥0∞) :
    Convex ℝ {v : Lp E p μ | shiftedIntegral μ g β v ≤ c} := by
  intro v hv w hw a b ha hb hab
  simp only [mem_ofPred_eq, shiftedIntegral] at hv hw ⊢
  have h_ae_comb : ∀ᵐ x ∂μ, (a • v + b • w : Lp E p μ) x = a • v x + b • w x :=
    (Lp.coeFn_add (a • v) (b • w)).trans
      (EventuallyEq.add (Lp.coeFn_smul a v) (Lp.coeFn_smul b w))
  have h_meas_v : AEMeasurable (fun x => ENNReal.ofReal (g x (v x) - β x)) μ :=
    ((aemeasurable_comp_lp g hg v).sub hβ).ennreal_ofReal
  have h_meas_w : AEMeasurable (fun x => ENNReal.ofReal (g x (w x) - β x)) μ :=
    ((aemeasurable_comp_lp g hg w).sub hβ).ennreal_ofReal
  have h_ae_le : ∀ᵐ x ∂μ,
      ENNReal.ofReal (g x ((a • v + b • w : Lp E p μ) x) - β x) ≤
        ENNReal.ofReal a * ENNReal.ofReal (g x (v x) - β x) +
          ENNReal.ofReal b * ENNReal.ofReal (g x (w x) - β x) := by
    filter_upwards [h_ae_comb, hc, hlow] with x hx_comb hx_c hx_low
    rw [hx_comb]
    have hconv : g x (a • v x + b • w x) ≤ a * g x (v x) + b * g x (w x) := by
      simpa [smul_eq_mul] using hx_c.2 (mem_univ _) (mem_univ _) ha hb hab
    have hba : b = 1 - a := by linarith
    have h_le : g x (a • v x + b • w x) - β x ≤
        a * (g x (v x) - β x) + b * (g x (w x) - β x) := by
      subst hba
      nlinarith
    have ha_term : 0 ≤ a * (g x (v x) - β x) := mul_nonneg ha (by linarith [hx_low (v x)])
    have hb_term : 0 ≤ b * (g x (w x) - β x) := mul_nonneg hb (by linarith [hx_low (w x)])
    calc ENNReal.ofReal (g x (a • v x + b • w x) - β x)
        ≤ ENNReal.ofReal (a * (g x (v x) - β x) + b * (g x (w x) - β x)) :=
          ENNReal.ofReal_le_ofReal h_le
      _ = ENNReal.ofReal (a * (g x (v x) - β x)) + ENNReal.ofReal (b * (g x (w x) - β x)) :=
          ENNReal.ofReal_add ha_term hb_term
      _ = _ := by rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  calc (∫⁻ x, ENNReal.ofReal (g x ((a • v + b • w : Lp E p μ) x) - β x) ∂μ)
      ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (g x (v x) - β x) +
          ENNReal.ofReal b * ENNReal.ofReal (g x (w x) - β x)) ∂μ := lintegral_mono_ae h_ae_le
    _ = ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (g x (v x) - β x) ∂μ) +
          ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (g x (w x) - β x) ∂μ := by
        rw [lintegral_add_left' (h_meas_v.const_mul _), lintegral_const_mul'' _ h_meas_v,
          lintegral_const_mul'' _ h_meas_w]
    _ ≤ ENNReal.ofReal a * c + ENNReal.ofReal b * c := by gcongr
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * c := (add_mul _ _ _).symm
    _ = ENNReal.ofReal (a + b) * c := by rw [← ENNReal.ofReal_add ha hb]
    _ = c := by rw [hab, ENNReal.ofReal_one, one_mul]

/-- Sublevel sets of the shifted functional are closed in the norm topology. -/
theorem isClosed_sublevel_shiftedIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : α → E → ℝ)
    (hg : Measurable (Function.uncurry g)) (hc : ∀ᵐ x ∂μ, ConvexOn ℝ univ (g x))
    (β : α → ℝ) (hβ : AEMeasurable β μ) (c : ℝ≥0∞) :
    IsClosed {v : Lp E p μ | shiftedIntegral μ g β v ≤ c} := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨v, hv_mem, hv_tendsto⟩ := mem_closure_iff_seq_limit.mp hw
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_tendsto).exists_seq_tendsto_ae
  have h_ae_eq : ∀ᵐ x ∂μ,
      ENNReal.ofReal (g x (w x) - β x) =
        liminf (fun k => ENNReal.ofReal (g x (v (ns k) x) - β x)) atTop := by
    filter_upwards [hns_ae, hc] with x hx hx_c
    have h_cont_x : Continuous (fun z : E => ENNReal.ofReal (g x z - β x)) := by
      have : Continuous (g x) := continuousOn_univ.mp (hx_c.continuousOn isOpen_univ)
      exact ENNReal.continuous_ofReal.comp (this.sub continuous_const)
    exact (h_cont_x.tendsto (w x) |>.comp hx).liminf_eq.symm
  simp only [mem_ofPred_eq, shiftedIntegral] at hv_mem ⊢
  calc (∫⁻ x, ENNReal.ofReal (g x (w x) - β x) ∂μ)
      = ∫⁻ x, liminf (fun k => ENNReal.ofReal (g x (v (ns k) x) - β x)) atTop ∂μ :=
        lintegral_congr_ae h_ae_eq
    _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (g x (v (ns k) x) - β x) ∂μ) atTop :=
        lintegral_liminf_le' fun k =>
          ((aemeasurable_comp_lp g hg (v (ns k))).sub hβ).ennreal_ofReal
    _ ≤ c := liminf_le_of_frequently_le'
        (Eventually.frequently (Eventually.of_forall fun k => hv_mem (ns k)))

/-- **Weak lower semicontinuity of convex integral functionals.** For a jointly measurable
integrand whose fibres are a.e. finite convex functions, bounded below by an integrable function,
the extended integral `u ↦ ∫ j x (u x)` is lower semicontinuous for the weak topology of
`Lp E p μ`, `1 ≤ p ≤ ∞`. The value is `⊤` when the integral diverges. -/
theorem weak_lowerSemicontinuous_integral (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : α → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hc : ∀ᵐ x ∂μ, ConvexOn ℝ univ (j x))
    (b : α → ℝ) (hb : Integrable b μ) (hbound : ∀ᵐ x ∂μ, ∀ z, b x ≤ j x z) :
    LowerSemicontinuous (fun u : WeakSpace ℝ (Lp E p μ) =>
      erealIntegral μ (fun x =>
        (j x (((toWeakSpace ℝ (Lp E p μ)).symm u) x) : EReal))) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  set Ψ : Lp E p μ → EReal := fun v => erealIntegral μ (fun x => (j x (v x) : EReal)) with hΨ
  have hsplit : ∀ v : Lp E p μ, Ψ v = ((shiftedIntegral μ j b v : ℝ≥0∞) : EReal) +
      ((∫ x, b x ∂μ : ℝ) : EReal) := fun v =>
    erealIntegral_coe_eq_add _ b (aemeasurable_comp_lp j hj v).aestronglyMeasurable hb
      (hbound.mono fun x hx => hx _)
  have hS : Convex ℝ {v : Lp E p μ | Ψ v ≤ y} ∧ IsClosed {v : Lp E p μ | Ψ v ≤ y} := by
    induction y using EReal.rec with
    | bot =>
      have : {v : Lp E p μ | Ψ v ≤ ⊥} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, le_bot_iff, mem_empty_iff_false, iff_false]
        intro h
        have : ((∫ x, b x ∂μ : ℝ) : EReal) ≤ Ψ v := by
          rw [hsplit v]; exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)
        rw [h] at this
        exact absurd (le_bot_iff.mp this) (EReal.coe_ne_bot _)
      rw [this]; exact ⟨convex_empty, isClosed_empty⟩
    | top =>
      simp only [le_top, ofPred_true]
      exact ⟨convex_univ, isClosed_univ⟩
    | coe r =>
      have hset : {v : Lp E p μ | Ψ v ≤ (r : EReal)} =
          {v | (∫ x, b x ∂μ) ≤ r ∧ shiftedIntegral μ j b v ≤ ENNReal.ofReal (r - ∫ x, b x ∂μ)} := by
        ext v
        exact erealIntegral_coe_le_coe_iff _ b (aemeasurable_comp_lp j hj v).aestronglyMeasurable
          hb (hbound.mono fun x hx => hx _) r
      rw [hset]
      by_cases hr : (∫ x, b x ∂μ) ≤ r
      · have : {v : Lp E p μ | (∫ x, b x ∂μ) ≤ r ∧ shiftedIntegral μ j b v ≤
            ENNReal.ofReal (r - ∫ x, b x ∂μ)} =
            {v | shiftedIntegral μ j b v ≤ ENNReal.ofReal (r - ∫ x, b x ∂μ)} := by
          ext v; simp [hr]
        rw [this]
        exact ⟨convex_sublevel_shiftedIntegral j hj hc b hb.aemeasurable hbound _,
          isClosed_sublevel_shiftedIntegral j hj hc b hb.aemeasurable _⟩
      · have : {v : Lp E p μ | (∫ x, b x ∂μ) ≤ r ∧ shiftedIntegral μ j b v ≤
            ENNReal.ofReal (r - ∫ x, b x ∂μ)} = ∅ := by
          ext v; simp [hr]
        rw [this]; exact ⟨convex_empty, isClosed_empty⟩
  have himg : (fun u : WeakSpace ℝ (Lp E p μ) => Ψ ((toWeakSpace ℝ (Lp E p μ)).symm u)) ⁻¹'
      Iic y = (toWeakSpace ℝ (Lp E p μ)) '' {v : Lp E p μ | Ψ v ≤ y} := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_image, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨(toWeakSpace ℝ (Lp E p μ)).symm u, h, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
  rw [himg]
  refine isClosed_of_closure_subset ?_
  rw [← hS.1.toWeakSpace_closure ℝ, hS.2.closure_eq]

/-- Weak lower semicontinuity of a weighted convex integral: `θ ≥ 0` measurable, `θ b`
integrable. -/
theorem weak_lowerSemicontinuous_weighted_integral (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : α → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hc : ∀ᵐ x ∂μ, ConvexOn ℝ univ (j x))
    (θ b : α → ℝ) (hθ : Measurable θ) (hθ0 : ∀ᵐ x ∂μ, 0 ≤ θ x)
    (hb : Integrable (fun x => θ x * b x) μ) (hbound : ∀ᵐ x ∂μ, ∀ z, b x ≤ j x z) :
    LowerSemicontinuous (fun u : WeakSpace ℝ (Lp E p μ) =>
      erealIntegral μ (fun x =>
        ((θ x * j x (((toWeakSpace ℝ (Lp E p μ)).symm u) x) : ℝ) : EReal))) := by
  refine weak_lowerSemicontinuous_integral μ p (fun x z => θ x * j x z)
    ((hθ.comp measurable_fst).mul hj) ?_ (fun x => θ x * b x) hb ?_
  · filter_upwards [hc, hθ0] with x hx hx0
    simpa [smul_eq_mul] using hx.smul hx0
  · filter_upwards [hbound, hθ0] with x hx hx0 z
    exact mul_le_mul_of_nonneg_left (hx z) hx0

/-- **Weighted `liminf` inequality** under weak convergence in `Lp`: the form used in the
existence proofs (paper lines 1944–1952 with `j = H`, `θ = φ`, and 1960–1962 with
`j = F*`, `θ = 1`). -/
theorem weighted_integral_le_liminf_of_weakly_tendsto (μ : Measure α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (j : α → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hc : ∀ᵐ x ∂μ, ConvexOn ℝ univ (j x))
    (θ b : α → ℝ) (hθ : Measurable θ) (hθ0 : ∀ᵐ x ∂μ, 0 ≤ θ x)
    (hb : Integrable (fun x => θ x * b x) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ z, b x ≤ j x z)
    (u : ℕ → Lp E p μ) (u₀ : Lp E p μ)
    (hweak : Tendsto (fun n => toWeakSpace ℝ (Lp E p μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E p μ) u₀))) :
    erealIntegral μ (fun x => ((θ x * j x (u₀ x) : ℝ) : EReal)) ≤
      liminf (fun n => erealIntegral μ
        (fun x => ((θ x * j x (u n x) : ℝ) : EReal))) atTop := by
  have hlsc := weak_lowerSemicontinuous_weighted_integral μ p j hj hc θ b hθ hθ0 hb hbound
    (toWeakSpace ℝ (Lp E p μ) u₀)
  refine le_of_forall_lt fun y hy => ?_
  obtain ⟨y', hyy', hy'⟩ := exists_between hy
  have hev := (hweak.eventually (hlsc y' hy'))
  simp only [LinearEquiv.symm_apply_apply] at hev
  exact lt_of_lt_of_le hyy' (le_liminf_of_le (by isBoundedDefault) (hev.mono fun n hn => hn.le))

end WeakLsc

end AnalysisBase.Convex
