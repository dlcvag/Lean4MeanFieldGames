/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderTimeSections
import AnalysisBase.BoundedVariation.CylinderTimeTraces
import AnalysisBase.BoundedVariation.CylinderTimeGreen
import AnalysisBase.BoundedVariation.CylinderSobolevBridge

/-!
# Interior time traces

For `u ∈ L¹((0,T) × 𝕋ᵈ)` with a finite time measure `τ` carried by the open cylinder, the sections
`u(t,·)` have one-sided `L¹` limits `u(s⁻,·)`, `u(s⁺,·)` at every time `s ∈ (0,T)`, with an explicit
rate, and `(u(s⁻,·) - u(0,·)) dx` is `τ` on `(0,s) × 𝕋ᵈ` pushed to the torus, `(u(s⁺,·) - u(s⁻,·))
dx` is `τ` on `{s} × 𝕋ᵈ` pushed to the torus, `(u(T,·) - u(s⁺,·)) dx` is `τ` on `(s,T) × 𝕋ᵈ` pushed
to the torus. This is the Green formula on the sub-cylinders `(0,s) × 𝕋ᵈ`, `(s,T) × 𝕋ᵈ` of
Gomes–Üçer, `prop:u-derivatives-bound:mfgsolution` (`main.tex` 2951-3010), used there with
time-independent tests. The rates are in terms of `timeStrip`, the `|τ|`-mass of a time strip.

* `AnalysisBase.BoundedVariation.moment`: the mass `τ(A × B)` of a rectangle.
* `AnalysisBase.BoundedVariation.exists_left_trace`, `exists_right_trace`: one-sided limits at
  an interior time (or at an end of the interval) with the relation to `τ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Moment

variable {d : ℕ}

/-- The mass of the rectangle `A × B` for a signed measure on the cylinder. -/
def moment (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) (A : Set ℝ)
    (B : Set (UnitAddTorus (Fin d))) : ℝ :=
  τ (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B)

variable {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

theorem abs_moment_le {A : Set ℝ} {B : Set (UnitAddTorus (Fin d))} :
    |moment τ A B| ≤ timeStrip τ A := by
  unfold moment timeStrip
  have h1 := VectorMeasure.enorm_measure_le_variation τ (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B)
  have h2 : τ.variation (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) ≤ τ.variation (Prod.fst ⁻¹' A) :=
    measure_mono inter_subset_left
  have h3 := h1.trans h2
  rw [← Real.norm_eq_abs]
  rw [← ofReal_norm_eq_enorm] at h3
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h3

theorem moment_union {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hd : Disjoint A A') {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) :
    moment τ (A ∪ A') B = moment τ A B + moment τ A' B := by
  unfold moment
  have h1 : MeasurableSet (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B : Set (ℝ × UnitAddTorus (Fin d))) :=
    (measurable_fst hA).inter (measurable_snd hB)
  have h2 : MeasurableSet (Prod.fst ⁻¹' A' ∩ Prod.snd ⁻¹' B : Set (ℝ × UnitAddTorus (Fin d))) :=
    (measurable_fst hA').inter (measurable_snd hB)
  have hdisj : Disjoint (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B : Set (ℝ × UnitAddTorus (Fin d)))
      (Prod.fst ⁻¹' A' ∩ Prod.snd ⁻¹' B) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    exact Set.disjoint_left.mp hd hz.1 hz'.1
  rw [← VectorMeasure.of_union hdisj h1 h2]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_union]
  tauto

end Moment

section Sections

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- A Lebesgue-null set `N` of bad times such that for good times the sections are integrable, and
for good `p ≤ t` the difference `u(t,·) - u(p,·)` is `τ` on `(p,t] × ·`. -/
structure GoodSections (T : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) (N : Set ℝ) : Prop where
  null : volume N = 0
  integrable : ∀ t ∈ Ioo 0 T, t ∉ N → Integrable (fun x => u (t, x)) (torusMeasure d)
  moment_eq : ∀ p ∈ Ioo 0 T, p ∉ N → ∀ t ∈ Ioo 0 T, t ∉ N → p ≤ t →
    ∀ B : Set (UnitAddTorus (Fin d)), MeasurableSet B →
      ∫ x in B, (u (t, x) - u (p, x)) ∂torusMeasure d = moment τ (Ioc p t) B
  l1_le : ∀ p ∈ Ioo 0 T, p ∉ N → ∀ t ∈ Ioo 0 T, t ∉ N → p ≤ t →
    ∫ x, |u (t, x) - u (p, x)| ∂torusMeasure d ≤ timeStrip τ (Ioc p t)

/-- Good times exist, by the section identity of `CylinderTimeSections`. -/
theorem exists_goodSections (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) : ∃ N, GoodSections T u τ N := by
  obtain ⟨N₁, hN₁, h₁⟩ := section_measure_eq hT hu hτ htime
  obtain ⟨N₂, hN₂, h₂⟩ := section_l1_le hT hu hτ htime
  refine ⟨N₁ ∪ N₂, ?_, ?_, ?_, ?_⟩
  · exact measure_union_null hN₁ hN₂
  · intro t ht htN
    exact (h₁ t ht (fun h => htN (Or.inl h))).1
  · intro p hp hpN t ht htN hpt B hB
    have heq := (h₁ t ht (fun h => htN (Or.inl h))).2 p hp (fun h => hpN (Or.inl h)) hpt
    have hfi : Integrable (fun x => u (t, x) - u (p, x)) (torusMeasure d) :=
      (h₁ t ht (fun h => htN (Or.inl h))).1.sub (h₁ p hp (fun h => hpN (Or.inl h))).1
    have := congrArg (fun m : SignedMeasure (UnitAddTorus (Fin d)) => m B) heq
    simp only [withDensityᵥ_apply hfi hB, VectorMeasure.map_apply _ measurable_snd hB,
      VectorMeasure.restrict_apply _ (measurable_fst measurableSet_Ioc) (measurable_snd hB)] at this
    rw [this, moment, inter_comm]
  · intro p hp hpN t ht htN hpt
    have := (h₂ t ht (fun h => htN (Or.inr h))).2 p hp (fun h => hpN (Or.inr h)) hpt
    exact this.trans (le_of_eq rfl)

theorem tendsto_timeStrip_left (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) (e : ℝ) :
    Tendsto (fun r => timeStrip τ (Ioo (e - r) e)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := τ.variation)
    (s := fun r : ℝ => (Prod.fst ⁻¹' Ioo (e - r) e : Set (ℝ × UnitAddTorus (Fin d)))) (a := 0)
    (fun r _ => (measurable_fst measurableSet_Ioo).nullMeasurableSet)
    (fun i j _ hij => preimage_mono (Ioo_subset_Ioo_left (by linarith)))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hempty : (⋂ r > (0 : ℝ),
      (Prod.fst ⁻¹' Ioo (e - r) e : Set (ℝ × UnitAddTorus (Fin d)))) = ∅ := by
    ext z
    simp only [mem_iInter, mem_preimage, mem_Ioo, mem_empty_iff_false, iff_false]
    intro hz
    have h1 := hz 1 one_pos
    have h2 := hz ((e - z.1) / 2) (by linarith [h1.2])
    linarith [h2.1, h1.2]
  rw [hempty, measure_empty] at h
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [timeStrip, Function.comp_def] using this

theorem tendsto_timeStrip_right (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) (e : ℝ) :
    Tendsto (fun r => timeStrip τ (Ioc e (e + r))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := τ.variation)
    (s := fun r : ℝ => (Prod.fst ⁻¹' Ioc e (e + r) : Set (ℝ × UnitAddTorus (Fin d)))) (a := 0)
    (fun r _ => (measurable_fst measurableSet_Ioc).nullMeasurableSet)
    (fun i j _ hij => preimage_mono (Ioc_subset_Ioc_right (by linarith)))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hempty : (⋂ r > (0 : ℝ),
      (Prod.fst ⁻¹' Ioc e (e + r) : Set (ℝ × UnitAddTorus (Fin d)))) = ∅ := by
    ext z
    simp only [mem_iInter, mem_preimage, mem_Ioc, mem_empty_iff_false, iff_false]
    intro hz
    have h1 := hz 1 one_pos
    have h2 := hz ((z.1 - e) / 2) (by linarith [h1.1])
    linarith [h2.2, h1.1]
  rw [hempty, measure_empty] at h
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [timeStrip, Function.comp_def] using this

theorem eq_of_close {I M : ℝ} (h : ∀ ε > 0, |I - M| < ε) : I = M := by
  by_contra hne
  have hpos : 0 < |I - M| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact lt_irrefl _ (h _ hpos)

theorem abs_setIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (B : Set α) : |∫ x in B, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral hf.abs (Eventually.of_forall fun x => abs_nonneg _)

/-- **Left limit of the sections at `e`.** For `0 ≤ p₀ < e ≤ T` the sections `u(t,·)`, `t ↑ e`,
converge in `L¹` to some `u(e⁻,·)`, with `‖u(t,·) - u(e⁻,·)‖₁ ≤ |τ|((t,e) × 𝕋ᵈ)`, and
`(u(e⁻,·) - u(p,·)) dx = τ` on `(p,e) × 𝕋ᵈ`. -/
theorem exists_left_limit {N : Set ℝ} (hG : GoodSections T u τ N) {p₀ e : ℝ} (hp₀ : 0 ≤ p₀)
    (hpe : p₀ < e) (heT : e ≤ T) :
    ∃ uL : UnitAddTorus (Fin d) → ℝ, Integrable uL (torusMeasure d) ∧
      (∀ t ∈ Ioo p₀ e, t ∉ N →
        ∫ x, |u (t, x) - uL x| ∂torusMeasure d ≤ timeStrip τ (Ioo t e)) ∧
      ∀ p ∈ Ioo p₀ e, p ∉ N → ∀ B : Set (UnitAddTorus (Fin d)), MeasurableSet B →
        ∫ x in B, (uL x - u (p, x)) ∂torusMeasure d = moment τ (Ioo p e) B := by
  have hsub : ∀ t, t ∈ Ioo p₀ e → t ∈ Ioo 0 T := fun t ht =>
    ⟨hp₀.trans_lt ht.1, ht.2.trans_le heT⟩
  obtain ⟨uL, huL, hrate⟩ := exists_trace_limit (μ := torusMeasure d)
    (fun t x => u (t, x)) {t | t ∈ Ioo p₀ e ∧ t ∉ N} (fun t => e - t)
    (fun r => timeStrip τ (Ioo (e - r) e))
    (fun t ht => hG.integrable t (hsub t ht.1) ht.2) (fun t ht => by linarith [ht.1.2])
    (fun r hr => by
      obtain ⟨t, ht, htN⟩ := exists_mem_Ioo_not_mem_null hG.null
        (show max p₀ (e - r) < e from max_lt hpe (by linarith))
      exact ⟨t, ⟨⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩, htN⟩, by
        have := (le_max_right _ _).trans_lt ht.1
        show e - t < r
        linarith⟩)
    (fun r r' hrr => timeStrip_mono (Ioo_subset_Ioo_left (by linarith)))
    (tendsto_timeStrip_left τ e)
    (fun s hs t ht => by
      rcases le_total t s with hts | hst
      · have h1 := hG.l1_le t (hsub t ht.1) ht.2 s (hsub s hs.1) hs.2 hts
        refine h1.trans (timeStrip_mono fun x hx => ⟨?_, hx.2.trans_lt hs.1.2⟩)
        have : e - t ≤ max (e - s) (e - t) := le_max_right _ _
        linarith [hx.1]
      · have h1 := hG.l1_le s (hsub s hs.1) hs.2 t (hsub t ht.1) ht.2 hst
        have h2 : ∫ x, |u (s, x) - u (t, x)| ∂torusMeasure d =
            ∫ x, |u (t, x) - u (s, x)| ∂torusMeasure d :=
          integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)
        refine (le_of_eq h2).trans
          (h1.trans (timeStrip_mono fun x hx => ⟨?_, hx.2.trans_lt ht.1.2⟩))
        have : e - s ≤ max (e - s) (e - t) := le_max_left _ _
        linarith [hx.1])
  refine ⟨uL, huL, fun t ht htN => ?_, fun p hp hpN B hB => ?_⟩
  · have := hrate t ⟨ht, htN⟩
    simpa only [sub_sub_cancel] using this
  · have hlim := tendsto_timeStrip_left τ e
    refine eq_of_close fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
    obtain ⟨t', ht', ht'N⟩ := exists_mem_Ioo_not_mem_null hG.null
      (show max p (e - δ) < e from max_lt hp.2 (by linarith))
    have ht'p : p < t' := (le_max_left _ _).trans_lt ht'.1
    have hδt : e - δ < t' := (le_max_right _ _).trans_lt ht'.1
    have ht'e : t' < e := ht'.2
    have ht'G : t' ∈ Ioo p₀ e := ⟨hp.1.trans ht'p, ht'.2⟩
    have hsm : timeStrip τ (Ioo t' e) < ε / 2 := by
      have := hδε (x := e - t') (by show 0 < e - t'; linarith) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : (0 : ℝ) < e - t')]; linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (timeStrip_nonneg _), sub_sub_cancel] at this
      exact this
    have hrt := hrate t' ⟨ht'G, ht'N⟩
    rw [sub_sub_cancel] at hrt
    have hpint := hG.integrable p (hsub p hp) hpN
    have ht'int := hG.integrable t' (hsub t' ht'G) ht'N
    have hI : ∫ x in B, (uL x - u (p, x)) ∂torusMeasure d =
        (∫ x in B, (uL x - u (t', x)) ∂torusMeasure d) +
          ∫ x in B, (u (t', x) - u (p, x)) ∂torusMeasure d := by
      rw [← integral_add (f := fun x => uL x - u (t', x)) (g := fun x => u (t', x) - u (p, x))
        (huL.sub ht'int).integrableOn (ht'int.sub hpint).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp)
    have h2 := hG.moment_eq p (hsub p hp) hpN t' (hsub t' ht'G) ht'N ht'p.le B hB
    have hU : Ioo p e = Ioc p t' ∪ Ioo t' e := by
      ext x
      simp only [mem_Ioo, mem_Ioc, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x ≤ t'
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨not_le.mp hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans_lt ht'.2⟩
        · exact ⟨ht'p.trans h1, h2⟩
    have hdisj : Disjoint (Ioc p t') (Ioo t' e) :=
      Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_lt.mpr hx.2)
    have hM := moment_union (τ := τ) measurableSet_Ioc measurableSet_Ioo hdisj hB
    rw [← hU] at hM
    have h3 : |∫ x in B, (uL x - u (t', x)) ∂torusMeasure d| ≤ timeStrip τ (Ioo t' e) := by
      refine (abs_setIntegral_le (huL.sub ht'int) B).trans ?_
      refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x =>
        abs_sub_comm _ _))) hrt
    have h4 := abs_moment_le (τ := τ) (A := Ioo t' e) (B := B)
    rw [hI, h2, hM]
    have : (∫ x in B, (uL x - u (t', x)) ∂torusMeasure d) + moment τ (Ioc p t') B -
        (moment τ (Ioc p t') B + moment τ (Ioo t' e) B) =
        (∫ x in B, (uL x - u (t', x)) ∂torusMeasure d) - moment τ (Ioo t' e) B := by ring
    rw [this]
    calc _ ≤ |∫ x in B, (uL x - u (t', x)) ∂torusMeasure d| + |moment τ (Ioo t' e) B| :=
          abs_sub _ _
      _ < ε := by linarith

/-- **Right limit of the sections at `e`.** For `0 ≤ e < q₀ ≤ T` the sections `u(t,·)`, `t ↓ e`,
converge in `L¹` to some `u(e⁺,·)`, with `‖u(t,·) - u(e⁺,·)‖₁ ≤ |τ|((e,t] × 𝕋ᵈ)`, and
`(u(q,·) - u(e⁺,·)) dx = τ` on `(e,q] × 𝕋ᵈ`. -/
theorem exists_right_limit {N : Set ℝ} (hG : GoodSections T u τ N) {e q₀ : ℝ} (he : 0 ≤ e)
    (heq : e < q₀) (hqT : q₀ ≤ T) :
    ∃ uR : UnitAddTorus (Fin d) → ℝ, Integrable uR (torusMeasure d) ∧
      (∀ t ∈ Ioo e q₀, t ∉ N →
        ∫ x, |u (t, x) - uR x| ∂torusMeasure d ≤ timeStrip τ (Ioc e t)) ∧
      ∀ q ∈ Ioo e q₀, q ∉ N → ∀ B : Set (UnitAddTorus (Fin d)), MeasurableSet B →
        ∫ x in B, (u (q, x) - uR x) ∂torusMeasure d = moment τ (Ioc e q) B := by
  have hsub : ∀ t, t ∈ Ioo e q₀ → t ∈ Ioo 0 T := fun t ht =>
    ⟨he.trans_lt ht.1, ht.2.trans_le hqT⟩
  obtain ⟨uR, huR, hrate⟩ := exists_trace_limit (μ := torusMeasure d)
    (fun t x => u (t, x)) {t | t ∈ Ioo e q₀ ∧ t ∉ N} (fun t => t - e)
    (fun r => timeStrip τ (Ioc e (e + r)))
    (fun t ht => hG.integrable t (hsub t ht.1) ht.2) (fun t ht => by linarith [ht.1.1])
    (fun r hr => by
      obtain ⟨t, ht, htN⟩ := exists_mem_Ioo_not_mem_null hG.null
        (show e < min q₀ (e + r) from lt_min heq (by linarith))
      exact ⟨t, ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, htN⟩, by
        have := ht.2.trans_le (min_le_right _ _)
        show t - e < r
        linarith⟩)
    (fun r r' hrr => timeStrip_mono (Ioc_subset_Ioc_right (by linarith)))
    (tendsto_timeStrip_right τ e)
    (fun s hs t ht => by
      rcases le_total t s with hts | hst
      · have h1 := hG.l1_le t (hsub t ht.1) ht.2 s (hsub s hs.1) hs.2 hts
        refine h1.trans (timeStrip_mono fun x hx => ⟨ht.1.1.trans hx.1, ?_⟩)
        have : s - e ≤ max (s - e) (t - e) := le_max_left _ _
        linarith [hx.2]
      · have h1 := hG.l1_le s (hsub s hs.1) hs.2 t (hsub t ht.1) ht.2 hst
        have h2 : ∫ x, |u (s, x) - u (t, x)| ∂torusMeasure d =
            ∫ x, |u (t, x) - u (s, x)| ∂torusMeasure d :=
          integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)
        refine (le_of_eq h2).trans (h1.trans (timeStrip_mono fun x hx =>
          ⟨hs.1.1.trans hx.1, ?_⟩))
        have : t - e ≤ max (s - e) (t - e) := le_max_right _ _
        linarith [hx.2])
  refine ⟨uR, huR, fun t ht htN => ?_, fun q hq hqN B hB => ?_⟩
  · have := hrate t ⟨ht, htN⟩
    simpa only [add_sub_cancel] using this
  · have hlim := tendsto_timeStrip_right τ e
    refine eq_of_close fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
    obtain ⟨t', ht', ht'N⟩ := exists_mem_Ioo_not_mem_null hG.null
      (show e < min q (e + δ) from lt_min hq.1 (by linarith))
    have ht'q : t' < q := ht'.2.trans_le (min_le_left _ _)
    have hδt : t' < e + δ := ht'.2.trans_le (min_le_right _ _)
    have ht'e : e < t' := ht'.1
    have ht'G : t' ∈ Ioo e q₀ := ⟨ht'e, ht'q.trans hq.2⟩
    have hsm : timeStrip τ (Ioc e t') < ε / 2 := by
      have := hδε (x := t' - e) (by show 0 < t' - e; linarith) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : (0 : ℝ) < t' - e)]; linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (timeStrip_nonneg _), add_sub_cancel] at this
      exact this
    have hrt := hrate t' ⟨ht'G, ht'N⟩
    rw [add_sub_cancel] at hrt
    have hqint := hG.integrable q (hsub q hq) hqN
    have ht'int := hG.integrable t' (hsub t' ht'G) ht'N
    have hI : ∫ x in B, (u (q, x) - uR x) ∂torusMeasure d =
        (∫ x in B, (u (q, x) - u (t', x)) ∂torusMeasure d) +
          ∫ x in B, (u (t', x) - uR x) ∂torusMeasure d := by
      rw [← integral_add (f := fun x => u (q, x) - u (t', x)) (g := fun x => u (t', x) - uR x)
        (hqint.sub ht'int).integrableOn (ht'int.sub huR).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp)
    have h2 := hG.moment_eq t' (hsub t' ht'G) ht'N q (hsub q hq) hqN ht'q.le B hB
    have hU : Ioc e q = Ioc e t' ∪ Ioc t' q := (Ioc_union_Ioc_eq_Ioc ht'e.le ht'q.le).symm
    have hdisj : Disjoint (Ioc e t') (Ioc t' q) :=
      Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_lt.mpr hx.2)
    have hM := moment_union (τ := τ) measurableSet_Ioc measurableSet_Ioc hdisj hB
    rw [← hU] at hM
    have h3 : |∫ x in B, (u (t', x) - uR x) ∂torusMeasure d| ≤ timeStrip τ (Ioc e t') :=
      (abs_setIntegral_le (ht'int.sub huR) B).trans hrt
    have h4 := abs_moment_le (τ := τ) (A := Ioc e t') (B := B)
    rw [hI, h2, hM]
    have : moment τ (Ioc t' q) B + (∫ x in B, (u (t', x) - uR x) ∂torusMeasure d) -
        (moment τ (Ioc e t') B + moment τ (Ioc t' q) B) =
        (∫ x in B, (u (t', x) - uR x) ∂torusMeasure d) - moment τ (Ioc e t') B := by ring
    rw [this]
    calc _ ≤ |∫ x in B, (u (t', x) - uR x) ∂torusMeasure d| + |moment τ (Ioc e t') B| :=
          abs_sub _ _
      _ < ε := by linarith

/-- Averaged convergence from the left, from the pointwise rate. -/
theorem tendsto_average_left {N : Set ℝ} (hG : GoodSections T u τ N) {p₀ e : ℝ} (hpe : p₀ < e)
    {uL : UnitAddTorus (Fin d) → ℝ}
    (hrate : ∀ t ∈ Ioo p₀ e, t ∉ N →
      ∫ x, |u (t, x) - uL x| ∂torusMeasure d ≤ timeStrip τ (Ioo t e)) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in Ioo (e - r) e, ∫ x, |u (t, x) - uL x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_average_of_small (S := fun r => Ioo (e - r) e)
    (G := fun t => ∫ x, |u (t, x) - uL x| ∂torusMeasure d)
    (fun t => integral_nonneg fun x => abs_nonneg _)
    (fun r hr => by simp [Measure.real, Real.volume_Ioo, hr.le])
    ?_ (fun r _ => by simp [Real.volume_Ioo])
  intro ε hε
  obtain ⟨δ₁, hδ₁, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_timeStrip_left τ e) ε hε
  refine ⟨min δ₁ (e - p₀), lt_min hδ₁ (by linarith), fun r hr hrδ => ?_⟩
  have hr1 : r < δ₁ := hrδ.trans_le (min_le_left _ _)
  have hr2 : r < e - p₀ := hrδ.trans_le (min_le_right _ _)
  have hsm := h (x := r) hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hr1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (timeStrip_nonneg _)] at hsm
  have hae := measure_eq_zero_iff_ae_notMem.mp hG.null
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t htN ht
  exact (hrate t ⟨by linarith [ht.1], ht.2⟩ htN).trans
    ((timeStrip_mono (Ioo_subset_Ioo_left ht.1.le)).trans hsm.le)

/-- Averaged convergence from the right, from the pointwise rate. -/
theorem tendsto_average_right {N : Set ℝ} (hG : GoodSections T u τ N) {e q₀ : ℝ}
    (heq : e < q₀) {uR : UnitAddTorus (Fin d) → ℝ}
    (hrate : ∀ t ∈ Ioo e q₀, t ∉ N →
      ∫ x, |u (t, x) - uR x| ∂torusMeasure d ≤ timeStrip τ (Ioc e t)) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in Ioo e (e + r), ∫ x, |u (t, x) - uR x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_average_of_small (S := fun r => Ioo e (e + r))
    (G := fun t => ∫ x, |u (t, x) - uR x| ∂torusMeasure d)
    (fun t => integral_nonneg fun x => abs_nonneg _)
    (fun r hr => by simp [Measure.real, Real.volume_Ioo, hr.le])
    ?_ (fun r _ => by simp [Real.volume_Ioo])
  intro ε hε
  obtain ⟨δ₁, hδ₁, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_timeStrip_right τ e) ε hε
  refine ⟨min δ₁ (q₀ - e), lt_min hδ₁ (by linarith), fun r hr hrδ => ?_⟩
  have hr1 : r < δ₁ := hrδ.trans_le (min_le_left _ _)
  have hr2 : r < q₀ - e := hrδ.trans_le (min_le_right _ _)
  have hsm := h (x := r) hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hr1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (timeStrip_nonneg _)] at hsm
  have hae := measure_eq_zero_iff_ae_notMem.mp hG.null
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t htN ht
  exact (hrate t ⟨ht.1, by linarith [ht.2]⟩ htN).trans
    ((timeStrip_mono (Ioc_subset_Ioc_right ht.2.le)).trans hsm.le)

/-- **Interior time traces and their Green formula.** Let `u ∈ L¹` have time measure `τ`
carried by the open cylinder and averaged end traces `a`, `b`. For every `s ∈ (0,T)` there are
`L¹` functions `u(s⁻,·)`, `u(s⁺,·)`, the averaged one-sided traces at `s`, with
`∫_B (u(s⁻) - a) = τ((0,s) × B)`, `∫_B (u(s⁺) - u(s⁻)) = τ({s} × B)`,
`∫_B (b - u(s⁺)) = τ((s,T) × B)` for every measurable `B ⊆ 𝕋ᵈ`. -/
theorem exists_interior_traces (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) {a b : UnitAddTorus (Fin d) → ℝ}
    (htr : HasTimeTraces T u a b) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    ∃ uL uR : UnitAddTorus (Fin d) → ℝ, Integrable uL (torusMeasure d) ∧
      Integrable uR (torusMeasure d) ∧
      Tendsto (fun r : ℝ => r⁻¹ *
        ∫ t in Ioo (s - r) s, ∫ x, |u (t, x) - uL x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ => r⁻¹ *
        ∫ t in Ioo s (s + r), ∫ x, |u (t, x) - uR x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) ∧
      (∀ B : Set (UnitAddTorus (Fin d)), MeasurableSet B →
        ∫ x in B, (uL x - a x) ∂torusMeasure d = moment τ (Ioo 0 s) B) ∧
      (∀ B : Set (UnitAddTorus (Fin d)), MeasurableSet B →
        ∫ x in B, (uR x - uL x) ∂torusMeasure d = moment τ {s} B) ∧
      ∀ B : Set (UnitAddTorus (Fin d)), MeasurableSet B →
        ∫ x in B, (b x - uR x) ∂torusMeasure d = moment τ (Ioo s T) B := by
  obtain ⟨N, hG⟩ := exists_goodSections hT hu hτ htime
  obtain ⟨uL, huL, hLrate, hLrel⟩ := exists_left_limit hG le_rfl hs.1 hs.2.le
  obtain ⟨uR, huR, hRrate, hRrel⟩ := exists_right_limit hG hs.1.le hs.2 le_rfl
  obtain ⟨a₀, ha₀, ha₀rate, ha₀rel⟩ := exists_right_limit hG (le_refl (0 : ℝ)) hT le_rfl
  obtain ⟨b₀, hb₀, hb₀rate, hb₀rel⟩ := exists_left_limit hG (le_refl (0 : ℝ)) hT le_rfl
  -- the end limits are the traces
  have hlim0 := tendsto_average_right hG hT ha₀rate
  have hlimT := tendsto_average_left hG hT hb₀rate
  have htr₀ : HasTimeTraces T u a₀ b₀ := by
    refine ⟨hT, hu, ha₀, hb₀, ?_, ?_⟩
    · simpa only [zero_add] using hlim0
    · simpa using hlimT
  obtain ⟨hae, hbe⟩ := hasTimeTraces_unique htr₀ htr
  refine ⟨uL, uR, huL, huR, tendsto_average_left hG hs.1 hLrate,
    tendsto_average_right hG hs.2 hRrate, ?_, ?_, ?_⟩
  · -- initial relation
    intro B hB
    have hcongr : ∫ x in B, (uL x - a x) ∂torusMeasure d =
        ∫ x in B, (uL x - a₀ x) ∂torusMeasure d :=
      setIntegral_congr_ae hB (by filter_upwards [hae] with x hx _ using by rw [hx])
    rw [hcongr]
    have hlim := tendsto_timeStrip_right τ 0
    refine eq_of_close fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
    obtain ⟨p, hp, hpN⟩ := exists_mem_Ioo_not_mem_null hG.null
      (show (0 : ℝ) < min s δ from lt_min hs.1 hδ)
    have hps : p < s := hp.2.trans_le (min_le_left _ _)
    have hpδ : p < δ := hp.2.trans_le (min_le_right _ _)
    have hpG : p ∈ Ioo 0 s := ⟨hp.1, hps⟩
    have hsm : timeStrip τ (Ioc 0 p) < ε / 2 := by
      have := hδε (x := p) hp.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hp.1]; exact hpδ)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (timeStrip_nonneg _), zero_add] at this
      exact this
    have hpint := hG.integrable p ⟨hp.1, hps.trans hs.2⟩ hpN
    have hrt := ha₀rate p ⟨hp.1, hps.trans hs.2⟩ hpN
    have hI : ∫ x in B, (uL x - a₀ x) ∂torusMeasure d =
        (∫ x in B, (uL x - u (p, x)) ∂torusMeasure d) +
          ∫ x in B, (u (p, x) - a₀ x) ∂torusMeasure d := by
      rw [← integral_add (f := fun x => uL x - u (p, x)) (g := fun x => u (p, x) - a₀ x)
        (huL.sub hpint).integrableOn (hpint.sub ha₀).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp)
    have h2 := hLrel p hpG hpN B hB
    have hU : Ioo 0 s = Ioc 0 p ∪ Ioo p s := by
      ext x
      simp only [mem_Ioo, mem_Ioc, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x ≤ p
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨not_le.mp hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans_lt hps⟩
        · exact ⟨hp.1.trans h1, h2⟩
    have hdisj : Disjoint (Ioc 0 p) (Ioo p s) :=
      Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_lt.mpr hx.2)
    have hM := moment_union (τ := τ) measurableSet_Ioc measurableSet_Ioo hdisj hB
    rw [← hU] at hM
    have h3 : |∫ x in B, (u (p, x) - a₀ x) ∂torusMeasure d| ≤ timeStrip τ (Ioc 0 p) :=
      (abs_setIntegral_le (hpint.sub ha₀) B).trans hrt
    have h4 := abs_moment_le (τ := τ) (A := Ioc 0 p) (B := B)
    rw [hI, h2, hM]
    have : (moment τ (Ioo p s) B) + (∫ x in B, (u (p, x) - a₀ x) ∂torusMeasure d) -
        (moment τ (Ioc 0 p) B + moment τ (Ioo p s) B) =
        (∫ x in B, (u (p, x) - a₀ x) ∂torusMeasure d) - moment τ (Ioc 0 p) B := by ring
    rw [this]
    calc _ ≤ |∫ x in B, (u (p, x) - a₀ x) ∂torusMeasure d| + |moment τ (Ioc 0 p) B| :=
          abs_sub _ _
      _ < ε := by linarith
  · -- jump relation
    intro B hB
    obtain ⟨p, hp, hpN⟩ := exists_mem_Ioo_not_mem_null hG.null hs.1
    obtain ⟨q, hq, hqN⟩ := exists_mem_Ioo_not_mem_null hG.null hs.2
    have hpT : p ∈ Ioo 0 T := ⟨hp.1, hp.2.trans hs.2⟩
    have hqT : q ∈ Ioo 0 T := ⟨hs.1.trans hq.1, hq.2⟩
    have hpq : p ≤ q := (hp.2.trans hq.1).le
    have hpint := hG.integrable p hpT hpN
    have hqint := hG.integrable q hqT hqN
    have e1 := hLrel p hp hpN B hB
    have e2 := hRrel q hq hqN B hB
    have e3 := hG.moment_eq p hpT hpN q hqT hqN hpq B hB
    have hpt : ∫ x in B, (uR x - uL x) ∂torusMeasure d =
        (∫ x in B, (u (q, x) - u (p, x)) ∂torusMeasure d) -
          (∫ x in B, (u (q, x) - uR x) ∂torusMeasure d) -
            ∫ x in B, (uL x - u (p, x)) ∂torusMeasure d := by
      rw [← integral_sub (f := fun x => u (q, x) - u (p, x)) (g := fun x => u (q, x) - uR x)
        (hqint.sub hpint).integrableOn (hqint.sub huR).integrableOn,
        ← integral_sub (f := fun x => (u (q, x) - u (p, x)) - (u (q, x) - uR x))
          (g := fun x => uL x - u (p, x))
          ((hqint.sub hpint).sub (hqint.sub huR)).integrableOn (huL.sub hpint).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    rw [hpt, e1, e2, e3]
    have hset : Ioc p q = Ioo p s ∪ ({s} ∪ Ioc s q) := by
      ext x
      simp only [mem_Ioc, mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy x s with h | h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h, h2⟩)
      · rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩)
        · exact ⟨h1, h2.le.trans hq.1.le⟩
        · exact ⟨h ▸ hp.2, h ▸ hq.1.le⟩
        · exact ⟨hp.2.trans h1, h2⟩
    have hd1 : Disjoint (Ioo p s) ({s} ∪ Ioc s q) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      rcases hx' with h | h
      · exact absurd (h ▸ hx.2) (lt_irrefl _)
      · exact absurd h.1 (not_lt.mpr hx.2.le)
    have hd2 : Disjoint ({s} : Set ℝ) (Ioc s q) :=
      Set.disjoint_left.mpr fun x hx hx' => by
        rw [mem_singleton_iff] at hx
        exact absurd hx'.1 (by rw [hx]; exact lt_irrefl _)
    have hm1 := moment_union (τ := τ) measurableSet_Ioo
      (measurableSet_singleton s |>.union measurableSet_Ioc) hd1 hB
    have hm2 := moment_union (τ := τ) (measurableSet_singleton s) measurableSet_Ioc hd2 hB
    rw [hset, hm1, hm2]
    ring
  · -- final relation
    intro B hB
    obtain ⟨q, hq, hqN⟩ := exists_mem_Ioo_not_mem_null hG.null hs.2
    have hqT : q ∈ Ioo 0 T := ⟨hs.1.trans hq.1, hq.2⟩
    have hqint := hG.integrable q hqT hqN
    have e1 := hb₀rel q hqT hqN B hB
    have e2 := hRrel q hq hqN B hB
    have hcongr : ∫ x in B, (b x - uR x) ∂torusMeasure d =
        ∫ x in B, (b₀ x - uR x) ∂torusMeasure d :=
      setIntegral_congr_ae hB (by filter_upwards [hbe] with x hx _ using by rw [hx])
    have hpt : ∫ x in B, (b₀ x - uR x) ∂torusMeasure d =
        (∫ x in B, (b₀ x - u (q, x)) ∂torusMeasure d) +
          ∫ x in B, (u (q, x) - uR x) ∂torusMeasure d := by
      rw [← integral_add (f := fun x => b₀ x - u (q, x)) (g := fun x => u (q, x) - uR x)
        (hb₀.sub hqint).integrableOn (hqint.sub huR).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp)
    rw [hcongr, hpt, e1, e2]
    have hset : Ioo s T = Ioc s q ∪ Ioo q T := by
      ext x
      simp only [mem_Ioo, mem_Ioc, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x ≤ q
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨not_le.mp hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans_lt hq.2⟩
        · exact ⟨hq.1.trans h1, h2⟩
    have hd : Disjoint (Ioc s q) (Ioo q T) :=
      Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_lt.mpr hx.2)
    have hm := moment_union (τ := τ) measurableSet_Ioc measurableSet_Ioo hd hB
    rw [hset, hm]
    ring

/-- **Green formula with a time-independent test.** If `∫_B f = τ(A × B)` for all measurable
`B ⊆ 𝕋ᵈ` and `f ∈ L¹`, then `∫ f θ dx = ∫_{A × 𝕋ᵈ} θ(x) dτ` for every smooth periodic `θ`. -/
theorem integral_eq_of_moment {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d))
    {A : Set ℝ} (hA : MeasurableSet A)
    (h : ∀ B : Set (UnitAddTorus (Fin d)), MeasurableSet B →
      ∫ x in B, f x ∂torusMeasure d = moment τ A B) (θ : SmoothPeriodic d) :
    ∫ x, f x * θ.toTorus x ∂torusMeasure d = ∫ᵛ z in Prod.fst ⁻¹' A, θ.toTorus z.2 ∂•τ := by
  obtain ⟨C, hC⟩ := exists_bound_toTorus θ
  have hg := measurable_toTorus θ
  have heq : (torusMeasure d).withDensityᵥ f = (τ.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
    ext B hB
    rw [withDensityᵥ_apply hf hB, VectorMeasure.map_apply _ measurable_snd hB,
      VectorMeasure.restrict_apply _ (measurable_fst hA) (measurable_snd hB), h B hB,
      moment, inter_comm]
  have h1 := integral_withDensityᵥ_bounded hf hg.aestronglyMeasurable (Eventually.of_forall hC)
  have hint : ((τ.restrict (Prod.fst ⁻¹' A))).Integrable
      (fun z : ℝ × UnitAddTorus (Fin d) => θ.toTorus z.2) := integrable_comp_snd hg hC
  have hm := hg.aestronglyMeasurable (μ := (τ.restrict (Prod.fst ⁻¹' A)).variation.map Prod.snd)
  have h2 : ∫ᵛ x, θ.toTorus x ∂•((τ.restrict (Prod.fst ⁻¹' A)).map Prod.snd) =
      ∫ᵛ z, θ.toTorus z.2 ∂•(τ.restrict (Prod.fst ⁻¹' A)) :=
    VectorMeasure.integral_map measurable_snd hm hint
  rw [heq] at h1
  calc ∫ x, f x * θ.toTorus x ∂torusMeasure d = ∫ x, θ.toTorus x * f x ∂torusMeasure d :=
        integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    _ = _ := h1.symm.trans h2

end Sections

end

end AnalysisBase.BoundedVariation
