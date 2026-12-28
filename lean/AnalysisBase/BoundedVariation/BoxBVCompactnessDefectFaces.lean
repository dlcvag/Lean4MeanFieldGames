/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVCompactnessFaces
import AnalysisBase.BoundedVariation.BoxBVCompactnessLimit

/-!
# Compactness on the box: the limit measure on the time faces, with one-sided bounds

Let `uₖ` be `HasBoxBV` with time measures `τₖ`, `v` a `HasBoxBV` limit with time measure `τv`, and
`σ` a weak-star limit of the `τₖ` on the closed cylinder with `∫ φ dσ = -∫ v ∂ₜφ` for tests
vanishing at both time faces. By `integral_split_faces`, `σ = τv + σ|{t=0} + σ|{t=T}`. Write
`F_T f = ∫ 1_{t=T} f dσ` and `F_0 f = ∫ 1_{t=0} f dσ` for a continuous function `f` of the space
variable. The endpoint defect says `lim ∫ uEndₖ f = ∫ vEnd f + F_T f` and
`lim ∫ u0ₖ f = ∫ v0 f - F_0 f`.

This file shows what **one-sided or two-sided smallness of `τₖ` near a time face** says about
`F_T` and `F_0`. Take the time cutoff `χ_δ` equal to `1` at the face and `0` outside the layer of
width `δ`, and `ρ = χ_δ(t) f(y)`. Then `F f = ∫ ρ dσ - ∫ ρ dτv` (`faceT_identity`,
`face0_identity`), `∫ ρ dσ = lim ∫ ρ dτₖ`, and `∫ ρ dτₖ` is bounded by the mass of `τₖ` in the
layer; the term `∫ ρ dτv` tends to `0` with `δ` because `τv` is carried by the open cylinder.

* `faceT_eq_zero_of_small`, `face0_eq_zero_of_small`: if `sup_k |τₖ|(layer_δ) → 0` as `δ → 0`, the
  limit measure does not charge the face.
* `faceT_nonneg_of_negPart_small`: if the negative parts `τₖ⁻(layer_δ)` are uniformly small near
  `t = T`, then `F_T f ≥ 0` for `f ≥ 0`; `faceT_nonpos_of_posPart_small`: the positive parts and
  `F_T f ≤ 0`. At `t = 0` the same with `face0_...`.

Signs, from the example `uₖ = 1_{t > T - 1/k}`, `τₖ = δ_{T-1/k} ≥ 0`, `v = 0`: here
`lim uEndₖ = 1 > 0 = vEnd`, `F_T = δ ≥ 0`. A uniform *lower* bound on `τₖ` (no negative
concentration) gives `F_T ≥ 0`, hence `lim uEndₖ ≥ vEnd`.

No new definitions beyond the two time cutoffs `termRamp`, `initRamp`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Measures

variable {X : Type*} [MeasurableSpace X]

theorem variation_eq_posPart_add_negPart (μ : SignedMeasure X) :
    μ.variation = μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart := by
  rw [← SignedMeasure.totalVariation_eq_variation]; rfl

theorem abs_integral_le_of_abs_le {ν : Measure X} [IsFiniteMeasure ν] {ρ : X → ℝ} {S : Set X}
    {M : ℝ} (hS : MeasurableSet S) (hρ : Integrable ρ ν)
    (h : ∀ᵐ z ∂ν, |ρ z| ≤ S.indicator (fun _ => M) z) : |∫ z, ρ z ∂ν| ≤ M * ν.real S := by
  have hi : Integrable (S.indicator fun _ => M) ν := (integrable_const M).indicator hS
  calc |∫ z, ρ z ∂ν| ≤ ∫ z, |ρ z| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm ρ
    _ ≤ ∫ z, S.indicator (fun _ => M) z ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hi h
    _ = M * ν.real S := by
        rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]

/-- **A bound for a test function carried by a set, against a signed measure.** -/
theorem abs_integral_signed_le {μ : SignedMeasure X} {ρ : X → ℝ} {S : Set X} {M : ℝ}
    (hM : 0 ≤ M) (hS : MeasurableSet S) (hρ : AEStronglyMeasurable ρ μ.variation)
    (h1 : ∀ᵐ z ∂μ.variation, |ρ z| ≤ S.indicator (fun _ => M) z) :
    |∫ᵛ z, ρ z ∂•μ| ≤ M * μ.variation.real S := by
  have hvar := variation_eq_posPart_add_negPart μ
  have hbd : ∀ᵐ z ∂μ.variation, ‖ρ z‖ ≤ M := by
    filter_upwards [h1] with z hz
    rw [Real.norm_eq_abs]
    refine hz.trans ?_
    by_cases hzS : z ∈ S <;> simp [indicator, hzS, hM]
  have hI : Integrable ρ μ.variation := Integrable.of_bound hρ M hbd
  have hP : μ.toJordanDecomposition.posPart ≤ μ.variation := by
    rw [hvar]; exact Measure.le_add_right le_rfl
  have hN : μ.toJordanDecomposition.negPart ≤ μ.variation := by
    rw [hvar]; exact Measure.le_add_left le_rfl
  have hP1 := abs_integral_le_of_abs_le hS (hI.mono_measure hP) ((ae_mono hP) h1)
  have hN1 := abs_integral_le_of_abs_le hS (hI.mono_measure hN) ((ae_mono hN) h1)
  rw [integral_signed_eq_jordan μ hI]
  have hreal : μ.variation.real S = μ.toJordanDecomposition.posPart.real S +
      μ.toJordanDecomposition.negPart.real S := by
    rw [hvar, Measure.real, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
    rfl
  rw [hreal, mul_add]
  have := abs_sub (∫ z, ρ z ∂μ.toJordanDecomposition.posPart)
    (∫ z, ρ z ∂μ.toJordanDecomposition.negPart)
  linarith

/-- **A one-sided bound for a nonnegative test function carried by a set.** -/
theorem integral_signed_bounds {μ : SignedMeasure X} {ρ : X → ℝ} {S : Set X} {M : ℝ}
    (hM : 0 ≤ M) (hS : MeasurableSet S) (hρ : AEStronglyMeasurable ρ μ.variation)
    (h0 : ∀ᵐ z ∂μ.variation, 0 ≤ ρ z)
    (h1 : ∀ᵐ z ∂μ.variation, ρ z ≤ S.indicator (fun _ => M) z) :
    -(M * μ.toJordanDecomposition.negPart.real S) ≤ ∫ᵛ z, ρ z ∂•μ ∧
      ∫ᵛ z, ρ z ∂•μ ≤ M * μ.toJordanDecomposition.posPart.real S := by
  have hvar := variation_eq_posPart_add_negPart μ
  have hbd : ∀ᵐ z ∂μ.variation, ‖ρ z‖ ≤ M := by
    filter_upwards [h0, h1] with z hz0 hz1
    rw [Real.norm_of_nonneg hz0]
    refine hz1.trans ?_
    by_cases hzS : z ∈ S <;> simp [indicator, hzS, hM]
  have hI : Integrable ρ μ.variation := Integrable.of_bound hρ M hbd
  have hP : μ.toJordanDecomposition.posPart ≤ μ.variation := by
    rw [hvar]; exact Measure.le_add_right le_rfl
  have hN : μ.toJordanDecomposition.negPart ≤ μ.variation := by
    rw [hvar]; exact Measure.le_add_left le_rfl
  have hi : ∀ ν : Measure X, IsFiniteMeasure ν → ν ≤ μ.variation →
      0 ≤ ∫ z, ρ z ∂ν ∧ ∫ z, ρ z ∂ν ≤ M * ν.real S := by
    intro ν _ hν
    refine ⟨integral_nonneg_of_ae ((ae_mono hν) h0), ?_⟩
    have := integral_mono_of_nonneg ((ae_mono hν) h0)
      ((integrable_const M).indicator hS) ((ae_mono hν) h1)
    rwa [integral_indicator_const _ hS, smul_eq_mul, mul_comm] at this
  have hp := hi _ inferInstance hP
  have hn := hi _ inferInstance hN
  rw [integral_signed_eq_jordan μ hI]
  constructor <;> linarith [hp.1, hp.2, hn.1, hn.2]

/-- **Negative part from a lower bound on a layer.** If `-ε ≤ μ A` for every measurable `A`
inside the measurable set `S`, the negative part of `μ` on `S` is at most `ε`. -/
theorem negPart_real_le {μ : SignedMeasure X} {S : Set X} {ε : ℝ} (hS : MeasurableSet S)
    (h : ∀ A : Set X, MeasurableSet A → A ⊆ S → -ε ≤ μ A) :
    μ.toJordanDecomposition.negPart.real S ≤ ε := by
  obtain ⟨s, hs, hPs, hNs⟩ := μ.toJordanDecomposition.mutuallySingular
  have h1 : μ.toJordanDecomposition.negPart (S \ s) = 0 :=
    measure_mono_null (fun x hx => hx.2) hNs
  have h2 : μ.toJordanDecomposition.negPart.real S =
      μ.toJordanDecomposition.negPart.real (S ∩ s) := by
    rw [Measure.real, Measure.real, ← measure_inter_add_sdiff S hs, h1, add_zero]
  have h3 : μ.toJordanDecomposition.posPart.real (S ∩ s) = 0 := by
    have : μ.toJordanDecomposition.posPart (S ∩ s) = 0 :=
      measure_mono_null inter_subset_right hPs
    simp [Measure.real, this]
  have h4 := SignedMeasure.apply_eq_posPart_real_sub_negPart_real μ (hS.inter hs)
  have h5 := h (S ∩ s) (hS.inter hs) inter_subset_left
  rw [h4, h3, ← h2] at h5
  linarith

/-- **Positive part from an upper bound on a layer.** If `μ A ≤ ε` for every measurable `A`
inside the measurable set `S`, the positive part of `μ` on `S` is at most `ε`. -/
theorem posPart_real_le {μ : SignedMeasure X} {S : Set X} {ε : ℝ} (hS : MeasurableSet S)
    (h : ∀ A : Set X, MeasurableSet A → A ⊆ S → μ A ≤ ε) :
    μ.toJordanDecomposition.posPart.real S ≤ ε := by
  obtain ⟨s, hs, hPs, hNs⟩ := μ.toJordanDecomposition.mutuallySingular
  have h1 : μ.toJordanDecomposition.posPart (S ∩ s) = 0 :=
    measure_mono_null inter_subset_right hPs
  have h2 : μ.toJordanDecomposition.posPart.real S =
      μ.toJordanDecomposition.posPart.real (S \ s) := by
    rw [Measure.real, Measure.real, ← measure_inter_add_sdiff S hs, h1, zero_add]
  have h3 : μ.toJordanDecomposition.negPart.real (S \ s) = 0 := by
    have : μ.toJordanDecomposition.negPart (S \ s) = 0 := measure_mono_null (fun x hx => hx.2) hNs
    simp [Measure.real, this]
  have h4 := SignedMeasure.apply_eq_posPart_real_sub_negPart_real μ (hS.diff hs)
  have h5 := h (S \ s) (hS.diff hs) sdiff_subset
  rw [h4, h3, ← h2] at h5
  linarith

end Measures

section Ramps

/-- The cutoff that is `1` from `T` on and `0` up to `T - δ`. -/
def termRamp (T δ t : ℝ) : ℝ := min 1 (max 0 (1 - (T - t) / δ))

/-- The cutoff that is `1` up to `0` and `0` from `δ` on. -/
def initRamp (δ t : ℝ) : ℝ := min 1 (max 0 (1 - t / δ))

theorem continuous_termRamp (T δ : ℝ) : Continuous (termRamp T δ) := by
  unfold termRamp; fun_prop

theorem continuous_initRamp (δ : ℝ) : Continuous (initRamp δ) := by
  unfold initRamp; fun_prop

theorem termRamp_mem (T δ t : ℝ) : 0 ≤ termRamp T δ t ∧ termRamp T δ t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem initRamp_mem (δ t : ℝ) : 0 ≤ initRamp δ t ∧ initRamp δ t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem termRamp_eq_zero {T δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ T - δ) : termRamp T δ t = 0 := by
  unfold termRamp
  have : 1 - (T - t) / δ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hδ]; linarith
  rw [max_eq_left this]
  exact min_eq_right zero_le_one

theorem termRamp_self {T δ : ℝ} (hδ : 0 < δ) : termRamp T δ T = 1 := by
  unfold termRamp
  simp

theorem initRamp_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : initRamp δ t = 0 := by
  unfold initRamp
  have : 1 - t / δ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hδ]; linarith
  rw [max_eq_left this]
  exact min_eq_right zero_le_one

theorem initRamp_zero {δ : ℝ} (hδ : 0 < δ) : initRamp δ 0 = 1 := by
  unfold initRamp
  simp

end Ramps

section Faces

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- The layer of width `δ` at the terminal face. -/
theorem measurableSet_termLayer (T δ : ℝ) :
    MeasurableSet (Ioi (T - δ) ×ˢ (univ : Set (Fin N → ℝ))) :=
  measurableSet_Ioi.prod MeasurableSet.univ

/-- The layer of width `δ` at the initial face. -/
theorem measurableSet_initLayer (δ : ℝ) :
    MeasurableSet (Iio δ ×ˢ (univ : Set (Fin N → ℝ))) :=
  measurableSet_Iio.prod MeasurableSet.univ

/-- A cutoff in time times a function of space, bounded by `M` on the closed box and carried by a
time layer `L`, is bounded by the indicator of the layer, on the closed cylinder. -/
theorem cutoff_le_indicator {χ : ℝ → ℝ} {L : Set ℝ} (hχ1 : ∀ t, |χ t| ≤ 1)
    (hχ0 : ∀ t, t ∉ L → χ t = 0) {f : (Fin N → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ y ∈ Icc a b, |f y| ≤ M) {z : ℝ × (Fin N → ℝ)} (hz : z ∈ closedBoxCylinder a b T) :
    |χ z.1 * f z.2| ≤ (L ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun _ => M) z := by
  by_cases hzL : z.1 ∈ L
  · have : z ∈ L ×ˢ (univ : Set (Fin N → ℝ)) := ⟨hzL, mem_univ _⟩
    rw [indicator_of_mem this, abs_mul]
    calc |χ z.1| * |f z.2| ≤ 1 * M := mul_le_mul (hχ1 _) (hf _ hz.2) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  · have : z ∉ L ×ˢ (univ : Set (Fin N → ℝ)) := fun h => hzL h.1
    rw [indicator_of_notMem this, hχ0 _ hzL]
    simp

theorem ae_mem_closedBoxCylinder {μ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hμ : μ.variation (closedBoxCylinder a b T)ᶜ = 0) :
    ∀ᵐ z ∂μ.variation, z ∈ closedBoxCylinder a b T := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with z hz using not_not.mp hz

/-- **The bound of a cutoff test against a measure carried by the closed cylinder.** -/
theorem abs_integral_cutoff_le {μ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hμ : μ.variation (closedBoxCylinder a b T)ᶜ = 0) {χ : ℝ → ℝ} {L : Set ℝ}
    (hL : MeasurableSet L) (hχm : Measurable χ) (hχ1 : ∀ t, |χ t| ≤ 1)
    (hχ0 : ∀ t, t ∉ L → χ t = 0) {f : (Fin N → ℝ) → ℝ} (hfm : Measurable f) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ y ∈ Icc a b, |f y| ≤ M) :
    |∫ᵛ z, χ z.1 * f z.2 ∂•μ| ≤ M * μ.variation.real (L ×ˢ (univ : Set (Fin N → ℝ))) := by
  refine abs_integral_signed_le hM (hL.prod MeasurableSet.univ)
    ((hχm.comp measurable_fst).mul (hfm.comp measurable_snd)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_closedBoxCylinder hμ] with z hz
  exact cutoff_le_indicator hχ1 hχ0 hM hf hz

/-- **The one-sided bound of a nonnegative cutoff test.** -/
theorem integral_cutoff_bounds {μ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hμ : μ.variation (closedBoxCylinder a b T)ᶜ = 0) {χ : ℝ → ℝ} {L : Set ℝ}
    (hL : MeasurableSet L) (hχm : Measurable χ) (hχ0' : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1)
    (hχ0 : ∀ t, t ∉ L → χ t = 0) {f : (Fin N → ℝ) → ℝ} (hfm : Measurable f) {M : ℝ}
    (hM : 0 ≤ M) (hf0 : ∀ y ∈ Icc a b, 0 ≤ f y) (hf : ∀ y ∈ Icc a b, f y ≤ M) :
    -(M * μ.toJordanDecomposition.negPart.real (L ×ˢ (univ : Set (Fin N → ℝ)))) ≤
        ∫ᵛ z, χ z.1 * f z.2 ∂•μ ∧
      ∫ᵛ z, χ z.1 * f z.2 ∂•μ ≤
        M * μ.toJordanDecomposition.posPart.real (L ×ˢ (univ : Set (Fin N → ℝ))) := by
  have hb := fun z (hz : z ∈ closedBoxCylinder a b T) => cutoff_le_indicator (a := a) (b := b)
    (T := T) (fun t => by rw [abs_of_nonneg (hχ0' t)]; exact hχ1 t) hχ0 hM
    (fun y hy => by rw [abs_of_nonneg (hf0 y hy)]; exact hf y hy) hz
  refine integral_signed_bounds hM (hL.prod MeasurableSet.univ)
    ((hχm.comp measurable_fst).mul (hfm.comp measurable_snd)).aestronglyMeasurable ?_ ?_
  · filter_upwards [ae_mem_closedBoxCylinder hμ] with z hz
    exact mul_nonneg (hχ0' _) (hf0 _ hz.2)
  · filter_upwards [ae_mem_closedBoxCylinder hμ] with z hz
    exact (le_abs_self _).trans (hb z hz)

section Layers

/-- **The mass of a measure carried below `T` in the layer `(T - δ, T)` tends to zero.** -/
theorem exists_termLayer_small {μ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hμ : μ.variation {z | T ≤ z.1} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ μ.variation.real (Ioi (T - δ) ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε := by
  set A : ℕ → Set (ℝ × (Fin N → ℝ)) := fun m => Ioi (T - 1 / ((m : ℝ) + 1)) ×ˢ univ with hA
  have hmono : Antitone A := fun m m' hmm' => by
    refine prod_mono (Ioi_subset_Ioi ?_) subset_rfl
    have : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmm' 1)
    linarith
  have hI : ⋂ m, A m = {z | T ≤ z.1} := by
    ext z
    simp only [hA, mem_iInter, mem_prod, mem_Ioi, mem_univ, and_true, mem_setOf_eq]
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := h m
      linarith
    · intro h m
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := μ.variation) (s := A)
    (fun m => (measurableSet_termLayer T _).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rw [hI, hμ] at ht
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ε by simpa using hε)))
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  have := hm
  simp only [Function.comp, hA] at this
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hε.le this.le

/-- **The mass of a measure carried above `0` in the layer `(0, δ)` tends to zero.** -/
theorem exists_initLayer_small {μ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hμ : μ.variation {z | z.1 ≤ 0} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ μ.variation.real (Iio δ ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε := by
  set A : ℕ → Set (ℝ × (Fin N → ℝ)) := fun m => Iio (1 / ((m : ℝ) + 1)) ×ˢ univ with hA
  have hmono : Antitone A := fun m m' hmm' => by
    refine prod_mono (Iio_subset_Iio ?_) subset_rfl
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmm' 1)
  have hI : ⋂ m, A m = {z | z.1 ≤ 0} := by
    ext z
    simp only [hA, mem_iInter, mem_prod, mem_Iio, mem_univ, and_true, mem_setOf_eq]
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hlt
      have := h m
      linarith
    · intro h m
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := μ.variation) (s := A)
    (fun m => (measurableSet_initLayer _).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rw [hI, hμ] at ht
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ε by simpa using hε)))
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  have := hm
  simp only [Function.comp, hA] at this
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hε.le this.le

end Layers

section Consequences

variable {v : ℝ × (Fin N → ℝ) → ℝ} {hg : ℝ × (Fin N → ℝ) → Fin N → ℝ}
  {τv : SignedMeasure (ℝ × (Fin N → ℝ))} {v0 vEnd : (Fin N → ℝ) → ℝ}
  {vLat : ℝ × (Fin N → ℝ) → ℝ} {σ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {τ' : ℕ → SignedMeasure (ℝ × (Fin N → ℝ))}


theorem variation_termSet_eq_zero (hv : HasBoxBV a b T v hg τv v0 vEnd vLat) :
    τv.variation {z : ℝ × (Fin N → ℝ) | T ≤ z.1} = 0 := by
  have hsub : {z : ℝ × (Fin N → ℝ) | T ≤ z.1} ⊆ (boxCylinder a b T)ᶜ :=
    fun z hz hzQ => absurd hzQ.1.2 (not_lt.2 hz)
  exact measure_mono_null hsub hv.variation_compl_eq_zero

theorem variation_initSet_eq_zero (hv : HasBoxBV a b T v hg τv v0 vEnd vLat) :
    τv.variation {z : ℝ × (Fin N → ℝ) | z.1 ≤ 0} = 0 := by
  have hsub : {z : ℝ × (Fin N → ℝ) | z.1 ≤ 0} ⊆ (boxCylinder a b T)ᶜ :=
    fun z hz hzQ => absurd hzQ.1.1 (not_lt.2 hz)
  exact measure_mono_null hsub hv.variation_compl_eq_zero

theorem termLayer_mono {δ δ' : ℝ} (h : δ ≤ δ') :
    Ioi (T - δ) ×ˢ (univ : Set (Fin N → ℝ)) ⊆ Ioi (T - δ') ×ˢ univ :=
  prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl

theorem initLayer_mono {δ δ' : ℝ} (h : δ ≤ δ') :
    Iio δ ×ˢ (univ : Set (Fin N → ℝ)) ⊆ Iio δ' ×ˢ univ :=
  prod_mono (Iio_subset_Iio h) subset_rfl

/-- **The terminal face and the cutoff.** For a continuous `f` of the space variable and
`0 < δ ≤ T`, with `ρ = termRamp T δ (t) f(y)`: `∫ 1_{t=T} f dσ = ∫ ρ dσ - ∫ ρ dτv`. -/
theorem faceT_identity (hT : 0 < T) (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0) {f : (Fin N → ℝ) → ℝ} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ =
      (∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•σ) - ∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•τv := by
  have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => termRamp T δ z.1 * f z.2 :=
    ((continuous_termRamp T δ).comp continuous_fst).mul (hf.comp continuous_snd)
  have hs := integral_split_faces hT hv hid hσ hρ
  have e0 : ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator
      (fun z : ℝ × (Fin N → ℝ) => termRamp T δ z.1 * f z.2) = fun _ => 0 := by
    funext z
    by_cases hz : z ∈ ({0} ×ˢ (univ : Set (Fin N → ℝ)))
    · rw [indicator_of_mem hz]
      have : z.1 = 0 := by simpa using hz.1
      simp [this, termRamp_eq_zero hδ (by linarith : (0 : ℝ) ≤ T - δ)]
    · rw [indicator_of_notMem hz]
  have eT : ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator
      (fun z : ℝ × (Fin N → ℝ) => termRamp T δ z.1 * f z.2) =
      ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) := by
    funext z
    by_cases hz : z ∈ ({T} ×ˢ (univ : Set (Fin N → ℝ)))
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have : z.1 = T := by simpa using hz.1
      simp [this, termRamp_self hδ]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [e0, eT, VectorMeasure.integral_zero] at hs
  linarith

/-- **The initial face and the cutoff.** With `ρ = initRamp δ (t) f(y)`, `0 < δ ≤ T`:
`∫ 1_{t=0} f dσ = ∫ ρ dσ - ∫ ρ dτv`. -/
theorem face0_identity (hT : 0 < T) (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0) {f : (Fin N → ℝ) → ℝ} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∫ᵛ z, ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ =
      (∫ᵛ z, initRamp δ z.1 * f z.2 ∂•σ) - ∫ᵛ z, initRamp δ z.1 * f z.2 ∂•τv := by
  have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => initRamp δ z.1 * f z.2 :=
    ((continuous_initRamp δ).comp continuous_fst).mul (hf.comp continuous_snd)
  have hs := integral_split_faces hT hv hid hσ hρ
  have eT : ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator
      (fun z : ℝ × (Fin N → ℝ) => initRamp δ z.1 * f z.2) = fun _ => 0 := by
    funext z
    by_cases hz : z ∈ ({T} ×ˢ (univ : Set (Fin N → ℝ)))
    · rw [indicator_of_mem hz]
      have : z.1 = T := by simpa using hz.1
      simp [this, initRamp_eq_zero hδ hδT]
    · rw [indicator_of_notMem hz]
  have e0 : ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator
      (fun z : ℝ × (Fin N → ℝ) => initRamp δ z.1 * f z.2) =
      ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) := by
    funext z
    by_cases hz : z ∈ ({0} ×ˢ (univ : Set (Fin N → ℝ)))
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have : z.1 = 0 := by simpa using hz.1
      simp [this, initRamp_zero hδ]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [e0, eT, VectorMeasure.integral_zero] at hs
  linarith

/-- **The terminal face, two-sided.** If `sup_n |τ'ₙ|((T - δ, ∞) × ℝᴺ) → 0` as `δ → 0`, and `τ'ₙ →
σ` weakly-star on the closed cylinder, the limit measure `σ` does not charge `{T} × ℝᴺ`: `F_T f
= 0` for every continuous `f`. -/
theorem faceT_eq_zero_of_small (hT : 0 < T) (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0)
    (hc : ∀ n, (τ' n).variation (closedBoxCylinder a b T)ᶜ = 0)
    (hw : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
      Tendsto (fun n => ∫ᵛ z, f z ∂•(τ' n)) atTop (𝓝 (∫ᵛ z, f z ∂•σ)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n, (τ' n).variation.real (Ioi (T - δ) ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hfM : ∀ y ∈ Icc a b, |f y| ≤ max M 0 := fun y hy => by
    have h1 := hM y hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hμ : τv.variation {z : ℝ × (Fin N → ℝ) | T ≤ z.1} = 0 := variation_termSet_eq_zero hv
  have hcv : τv.variation (closedBoxCylinder a b T)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 boxCylinder_subset_closed) hv.variation_compl_eq_zero
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
  have hm1 : 0 < max M 0 + 1 := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (max M 0 + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hη (by linarith)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hsmall ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_termLayer_small hμ hε
  set δ : ℝ := min (min δ₁ δ₂) T with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hT
  have hδT : δ ≤ T := min_le_right _ _
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => termRamp T δ z.1 * f z.2 :=
    ((continuous_termRamp T δ).comp continuous_fst).mul (hf.comp continuous_snd)
  have hχm : Measurable (termRamp T δ) := (continuous_termRamp T δ).measurable
  have hχ1 : ∀ t, |termRamp T δ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (termRamp_mem T δ t).1]; exact (termRamp_mem T δ t).2
  have hχ0 : ∀ t, t ∉ Ioi (T - δ) → termRamp T δ t = 0 := fun t ht =>
    termRamp_eq_zero hδ (not_lt.1 ht)
  have hfm : Measurable f := hf.measurable
  have hA : |∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•σ| ≤ max M 0 * ε := by
    refine le_of_tendsto ((hw _ hρ).abs) (Eventually.of_forall fun n => ?_)
    refine (abs_integral_cutoff_le (hc n) measurableSet_Ioi hχm hχ1 hχ0 hfm hM0
      hfM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact (measureReal_mono (termLayer_mono hδ1) (measure_ne_top _ _)).trans (h₁ n)
  have hB : |∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•τv| ≤ max M 0 * ε := by
    refine (abs_integral_cutoff_le hcv measurableSet_Ioi hχm hχ1 hχ0 hfm hM0
      hfM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact (measureReal_mono (termLayer_mono hδ2) (measure_ne_top _ _)).trans h₂
  rw [faceT_identity hT hv hid hσ hf hδ hδT]
  have hηε : 2 * (max M 0 * ε) ≤ η := by
    rw [hεdef]
    rw [show 2 * (max M 0 * (η / (2 * (max M 0 + 1)))) = η * (max M 0 / (max M 0 + 1)) by
      field_simp]
    have : max M 0 / (max M 0 + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
    nlinarith
  calc |(∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•σ) - ∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•τv|
      ≤ |∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•σ| + |∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•τv| :=
        abs_sub _ _
    _ ≤ 0 + η := by linarith

/-- **The terminal face, lower bound.** If the negative parts `τ'ₙ⁻((T - δ, ∞) × ℝᴺ)` are uniformly
small as `δ → 0` (no uniform negative concentration at the face), then `F_T f ≥ 0` for every
continuous `f` that is nonnegative on the closed box. -/
theorem faceT_nonneg_of_negPart_small (hT : 0 < T)
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0)
    (hc : ∀ n, (τ' n).variation (closedBoxCylinder a b T)ᶜ = 0)
    (hw : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
      Tendsto (fun n => ∫ᵛ z, f z ∂•(τ' n)) atTop (𝓝 (∫ᵛ z, f z ∂•σ)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ A : Set (ℝ × (Fin N → ℝ)),
      MeasurableSet A → A ⊆ Ioi (T - δ) ×ˢ (univ : Set (Fin N → ℝ)) → -ε ≤ τ' n A)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ y ∈ Icc a b, 0 ≤ f y) :
    0 ≤ ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hfM : ∀ y ∈ Icc a b, |f y| ≤ max M 0 := fun y hy => by
    have h1 := hM y hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hfM' : ∀ y ∈ Icc a b, f y ≤ max M 0 := fun y hy => (le_abs_self _).trans (hfM y hy)
  have hμ : τv.variation {z : ℝ × (Fin N → ℝ) | T ≤ z.1} = 0 := variation_termSet_eq_zero hv
  have hcv : τv.variation (closedBoxCylinder a b T)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 boxCylinder_subset_closed) hv.variation_compl_eq_zero
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hm1 : 0 < max M 0 + 1 := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (max M 0 + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hη (by linarith)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hsmall ε hε
  have h₁' : ∀ n, (τ' n).toJordanDecomposition.negPart.real
      (Ioi (T - δ₁) ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε := fun n =>
    negPart_real_le (measurableSet_termLayer T δ₁) (h₁ n)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_termLayer_small hμ hε
  set δ : ℝ := min (min δ₁ δ₂) T with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hT
  have hδT : δ ≤ T := min_le_right _ _
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => termRamp T δ z.1 * f z.2 :=
    ((continuous_termRamp T δ).comp continuous_fst).mul (hf.comp continuous_snd)
  have hχm : Measurable (termRamp T δ) := (continuous_termRamp T δ).measurable
  have hχ1 : ∀ t, |termRamp T δ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (termRamp_mem T δ t).1]; exact (termRamp_mem T δ t).2
  have hχ0 : ∀ t, t ∉ Ioi (T - δ) → termRamp T δ t = 0 := fun t ht =>
    termRamp_eq_zero hδ (not_lt.1 ht)
  have hfm : Measurable f := hf.measurable
  have hA : -(max M 0 * ε) ≤ ∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•σ := by
    refine ge_of_tendsto (hw _ hρ) (Eventually.of_forall fun n => ?_)
    have := (integral_cutoff_bounds (hc n) measurableSet_Ioi hχm
      (fun t => (termRamp_mem T δ t).1) (fun t => (termRamp_mem T δ t).2) hχ0 hfm hM0 hf0 hfM').1
    refine le_trans ?_ this
    have h4 : (τ' n).toJordanDecomposition.negPart.real
        (Ioi (T - δ) ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε :=
      le_trans (measureReal_mono (termLayer_mono hδ1) (measure_ne_top _ _)) (h₁' n)
    exact neg_le_neg (mul_le_mul_of_nonneg_left h4 hM0)
  have hB : |∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•τv| ≤ max M 0 * ε := by
    refine (abs_integral_cutoff_le hcv measurableSet_Ioi hχm hχ1 hχ0 hfm hM0
      hfM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact (measureReal_mono (termLayer_mono hδ2) (measure_ne_top _ _)).trans h₂
  rw [faceT_identity hT hv hid hσ hf hδ hδT]
  have hηε : 2 * (max M 0 * ε) ≤ η := by
    rw [hεdef]
    rw [show 2 * (max M 0 * (η / (2 * (max M 0 + 1)))) = η * (max M 0 / (max M 0 + 1)) by
      field_simp]
    have : max M 0 / (max M 0 + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
    nlinarith
  have := (abs_le.1 hB).2
  linarith

/-- **The terminal face, upper bound.** If the positive parts `τ'ₙ⁺((T - δ, ∞) × ℝᴺ)` are uniformly
small as `δ → 0` (no uniform positive concentration at the face), then `F_T f ≤ 0` for every
continuous `f` that is nonnegative on the closed box. -/
theorem faceT_nonpos_of_posPart_small (hT : 0 < T)
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0)
    (hc : ∀ n, (τ' n).variation (closedBoxCylinder a b T)ᶜ = 0)
    (hw : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
      Tendsto (fun n => ∫ᵛ z, f z ∂•(τ' n)) atTop (𝓝 (∫ᵛ z, f z ∂•σ)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ A : Set (ℝ × (Fin N → ℝ)),
      MeasurableSet A → A ⊆ Ioi (T - δ) ×ˢ (univ : Set (Fin N → ℝ)) → τ' n A ≤ ε)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ y ∈ Icc a b, 0 ≤ f y) :
    ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ ≤ 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hfM : ∀ y ∈ Icc a b, |f y| ≤ max M 0 := fun y hy => by
    have h1 := hM y hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hfM' : ∀ y ∈ Icc a b, f y ≤ max M 0 := fun y hy => (le_abs_self _).trans (hfM y hy)
  have hμ : τv.variation {z : ℝ × (Fin N → ℝ) | T ≤ z.1} = 0 := variation_termSet_eq_zero hv
  have hcv : τv.variation (closedBoxCylinder a b T)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 boxCylinder_subset_closed) hv.variation_compl_eq_zero
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hm1 : 0 < max M 0 + 1 := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (max M 0 + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hη (by linarith)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hsmall ε hε
  have h₁' : ∀ n, (τ' n).toJordanDecomposition.posPart.real
      (Ioi (T - δ₁) ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε := fun n =>
    posPart_real_le (measurableSet_termLayer T δ₁) (h₁ n)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_termLayer_small hμ hε
  set δ : ℝ := min (min δ₁ δ₂) T with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hT
  have hδT : δ ≤ T := min_le_right _ _
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => termRamp T δ z.1 * f z.2 :=
    ((continuous_termRamp T δ).comp continuous_fst).mul (hf.comp continuous_snd)
  have hχm : Measurable (termRamp T δ) := (continuous_termRamp T δ).measurable
  have hχ1 : ∀ t, |termRamp T δ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (termRamp_mem T δ t).1]; exact (termRamp_mem T δ t).2
  have hχ0 : ∀ t, t ∉ Ioi (T - δ) → termRamp T δ t = 0 := fun t ht =>
    termRamp_eq_zero hδ (not_lt.1 ht)
  have hfm : Measurable f := hf.measurable
  have hA : ∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•σ ≤ max M 0 * ε := by
    refine le_of_tendsto (hw _ hρ) (Eventually.of_forall fun n => ?_)
    have := (integral_cutoff_bounds (hc n) measurableSet_Ioi hχm
      (fun t => (termRamp_mem T δ t).1) (fun t => (termRamp_mem T δ t).2) hχ0 hfm hM0 hf0 hfM').2
    refine le_trans this ?_
    have h4 : (τ' n).toJordanDecomposition.posPart.real
        (Ioi (T - δ) ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε :=
      le_trans (measureReal_mono (termLayer_mono hδ1) (measure_ne_top _ _)) (h₁' n)
    exact le_trans (mul_le_mul_of_nonneg_left h4 hM0) le_rfl
  have hB : |∫ᵛ z, termRamp T δ z.1 * f z.2 ∂•τv| ≤ max M 0 * ε := by
    refine (abs_integral_cutoff_le hcv measurableSet_Ioi hχm hχ1 hχ0 hfm hM0
      hfM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact (measureReal_mono (termLayer_mono hδ2) (measure_ne_top _ _)).trans h₂
  rw [faceT_identity hT hv hid hσ hf hδ hδT]
  have hηε : 2 * (max M 0 * ε) ≤ η := by
    rw [hεdef]
    rw [show 2 * (max M 0 * (η / (2 * (max M 0 + 1)))) = η * (max M 0 / (max M 0 + 1)) by
      field_simp]
    have : max M 0 / (max M 0 + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
    nlinarith
  have := (abs_le.1 hB).1
  linarith

/-- **The initial face, two-sided.** If `sup_n |τ'ₙ|((-∞, δ) × ℝᴺ) → 0` as `δ → 0`, and `τ'ₙ → σ`
weakly-star on the closed cylinder, the limit measure `σ` does not charge `{0} × ℝᴺ`: `F_0 f =
0` for every continuous `f`. -/
theorem face0_eq_zero_of_small (hT : 0 < T) (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0)
    (hc : ∀ n, (τ' n).variation (closedBoxCylinder a b T)ᶜ = 0)
    (hw : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
      Tendsto (fun n => ∫ᵛ z, f z ∂•(τ' n)) atTop (𝓝 (∫ᵛ z, f z ∂•σ)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n, (τ' n).variation.real (Iio δ ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    ∫ᵛ z, ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hfM : ∀ y ∈ Icc a b, |f y| ≤ max M 0 := fun y hy => by
    have h1 := hM y hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hμ : τv.variation {z : ℝ × (Fin N → ℝ) | z.1 ≤ 0} = 0 := variation_initSet_eq_zero hv
  have hcv : τv.variation (closedBoxCylinder a b T)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 boxCylinder_subset_closed) hv.variation_compl_eq_zero
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
  have hm1 : 0 < max M 0 + 1 := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (max M 0 + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hη (by linarith)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hsmall ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_initLayer_small hμ hε
  set δ : ℝ := min (min δ₁ δ₂) T with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hT
  have hδT : δ ≤ T := min_le_right _ _
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => initRamp δ z.1 * f z.2 :=
    ((continuous_initRamp δ).comp continuous_fst).mul (hf.comp continuous_snd)
  have hχm : Measurable (initRamp δ) := (continuous_initRamp δ).measurable
  have hχ1 : ∀ t, |initRamp δ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (initRamp_mem δ t).1]; exact (initRamp_mem δ t).2
  have hχ0 : ∀ t, t ∉ Iio δ → initRamp δ t = 0 := fun t ht =>
    initRamp_eq_zero hδ (not_lt.1 ht)
  have hfm : Measurable f := hf.measurable
  have hA : |∫ᵛ z, initRamp δ z.1 * f z.2 ∂•σ| ≤ max M 0 * ε := by
    refine le_of_tendsto ((hw _ hρ).abs) (Eventually.of_forall fun n => ?_)
    refine (abs_integral_cutoff_le (hc n) measurableSet_Iio hχm hχ1 hχ0 hfm hM0
      hfM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact (measureReal_mono (initLayer_mono hδ1) (measure_ne_top _ _)).trans (h₁ n)
  have hB : |∫ᵛ z, initRamp δ z.1 * f z.2 ∂•τv| ≤ max M 0 * ε := by
    refine (abs_integral_cutoff_le hcv measurableSet_Iio hχm hχ1 hχ0 hfm hM0
      hfM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact (measureReal_mono (initLayer_mono hδ2) (measure_ne_top _ _)).trans h₂
  rw [face0_identity hT hv hid hσ hf hδ hδT]
  have hηε : 2 * (max M 0 * ε) ≤ η := by
    rw [hεdef]
    rw [show 2 * (max M 0 * (η / (2 * (max M 0 + 1)))) = η * (max M 0 / (max M 0 + 1)) by
      field_simp]
    have : max M 0 / (max M 0 + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
    nlinarith
  calc |(∫ᵛ z, initRamp δ z.1 * f z.2 ∂•σ) - ∫ᵛ z, initRamp δ z.1 * f z.2 ∂•τv|
      ≤ |∫ᵛ z, initRamp δ z.1 * f z.2 ∂•σ| + |∫ᵛ z, initRamp δ z.1 * f z.2 ∂•τv| :=
        abs_sub _ _
    _ ≤ 0 + η := by linarith

/-- **The initial face, lower bound.** If the negative parts `τ'ₙ⁻((-∞, δ) × ℝᴺ)` are uniformly
small as `δ → 0` (no uniform negative concentration at the face), then `F_0 f ≥ 0` for every
continuous `f` that is nonnegative on the closed box. -/
theorem face0_nonneg_of_negPart_small (hT : 0 < T)
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0)
    (hc : ∀ n, (τ' n).variation (closedBoxCylinder a b T)ᶜ = 0)
    (hw : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
      Tendsto (fun n => ∫ᵛ z, f z ∂•(τ' n)) atTop (𝓝 (∫ᵛ z, f z ∂•σ)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ A : Set (ℝ × (Fin N → ℝ)),
      MeasurableSet A → A ⊆ Iio δ ×ˢ (univ : Set (Fin N → ℝ)) → -ε ≤ τ' n A)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ y ∈ Icc a b, 0 ≤ f y) :
    0 ≤ ∫ᵛ z, ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hfM : ∀ y ∈ Icc a b, |f y| ≤ max M 0 := fun y hy => by
    have h1 := hM y hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hfM' : ∀ y ∈ Icc a b, f y ≤ max M 0 := fun y hy => (le_abs_self _).trans (hfM y hy)
  have hμ : τv.variation {z : ℝ × (Fin N → ℝ) | z.1 ≤ 0} = 0 := variation_initSet_eq_zero hv
  have hcv : τv.variation (closedBoxCylinder a b T)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 boxCylinder_subset_closed) hv.variation_compl_eq_zero
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hm1 : 0 < max M 0 + 1 := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (max M 0 + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hη (by linarith)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hsmall ε hε
  have h₁' : ∀ n, (τ' n).toJordanDecomposition.negPart.real
      (Iio δ₁ ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε := fun n =>
    negPart_real_le (measurableSet_initLayer δ₁) (h₁ n)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_initLayer_small hμ hε
  set δ : ℝ := min (min δ₁ δ₂) T with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hT
  have hδT : δ ≤ T := min_le_right _ _
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => initRamp δ z.1 * f z.2 :=
    ((continuous_initRamp δ).comp continuous_fst).mul (hf.comp continuous_snd)
  have hχm : Measurable (initRamp δ) := (continuous_initRamp δ).measurable
  have hχ1 : ∀ t, |initRamp δ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (initRamp_mem δ t).1]; exact (initRamp_mem δ t).2
  have hχ0 : ∀ t, t ∉ Iio δ → initRamp δ t = 0 := fun t ht =>
    initRamp_eq_zero hδ (not_lt.1 ht)
  have hfm : Measurable f := hf.measurable
  have hA : -(max M 0 * ε) ≤ ∫ᵛ z, initRamp δ z.1 * f z.2 ∂•σ := by
    refine ge_of_tendsto (hw _ hρ) (Eventually.of_forall fun n => ?_)
    have := (integral_cutoff_bounds (hc n) measurableSet_Iio hχm
      (fun t => (initRamp_mem δ t).1) (fun t => (initRamp_mem δ t).2) hχ0 hfm hM0 hf0 hfM').1
    refine le_trans ?_ this
    have h4 : (τ' n).toJordanDecomposition.negPart.real
        (Iio δ ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε :=
      le_trans (measureReal_mono (initLayer_mono hδ1) (measure_ne_top _ _)) (h₁' n)
    exact neg_le_neg (mul_le_mul_of_nonneg_left h4 hM0)
  have hB : |∫ᵛ z, initRamp δ z.1 * f z.2 ∂•τv| ≤ max M 0 * ε := by
    refine (abs_integral_cutoff_le hcv measurableSet_Iio hχm hχ1 hχ0 hfm hM0
      hfM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact (measureReal_mono (initLayer_mono hδ2) (measure_ne_top _ _)).trans h₂
  rw [face0_identity hT hv hid hσ hf hδ hδT]
  have hηε : 2 * (max M 0 * ε) ≤ η := by
    rw [hεdef]
    rw [show 2 * (max M 0 * (η / (2 * (max M 0 + 1)))) = η * (max M 0 / (max M 0 + 1)) by
      field_simp]
    have : max M 0 / (max M 0 + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
    nlinarith
  have := (abs_le.1 hB).2
  linarith

/-- **The initial face, upper bound.** If the positive parts `τ'ₙ⁺((-∞, δ) × ℝᴺ)` are uniformly
small as `δ → 0` (no uniform positive concentration at the face), then `F_0 f ≤ 0` for every
continuous `f` that is nonnegative on the closed box. -/
theorem face0_nonpos_of_posPart_small (hT : 0 < T)
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0)
    (hc : ∀ n, (τ' n).variation (closedBoxCylinder a b T)ᶜ = 0)
    (hw : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
      Tendsto (fun n => ∫ᵛ z, f z ∂•(τ' n)) atTop (𝓝 (∫ᵛ z, f z ∂•σ)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ A : Set (ℝ × (Fin N → ℝ)),
      MeasurableSet A → A ⊆ Iio δ ×ˢ (univ : Set (Fin N → ℝ)) → τ' n A ≤ ε)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ y ∈ Icc a b, 0 ≤ f y) :
    ∫ᵛ z, ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ ≤ 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hfM : ∀ y ∈ Icc a b, |f y| ≤ max M 0 := fun y hy => by
    have h1 := hM y hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hfM' : ∀ y ∈ Icc a b, f y ≤ max M 0 := fun y hy => (le_abs_self _).trans (hfM y hy)
  have hμ : τv.variation {z : ℝ × (Fin N → ℝ) | z.1 ≤ 0} = 0 := variation_initSet_eq_zero hv
  have hcv : τv.variation (closedBoxCylinder a b T)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 boxCylinder_subset_closed) hv.variation_compl_eq_zero
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hm1 : 0 < max M 0 + 1 := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (max M 0 + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hη (by linarith)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hsmall ε hε
  have h₁' : ∀ n, (τ' n).toJordanDecomposition.posPart.real
      (Iio δ₁ ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε := fun n =>
    posPart_real_le (measurableSet_initLayer δ₁) (h₁ n)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_initLayer_small hμ hε
  set δ : ℝ := min (min δ₁ δ₂) T with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hT
  have hδT : δ ≤ T := min_le_right _ _
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => initRamp δ z.1 * f z.2 :=
    ((continuous_initRamp δ).comp continuous_fst).mul (hf.comp continuous_snd)
  have hχm : Measurable (initRamp δ) := (continuous_initRamp δ).measurable
  have hχ1 : ∀ t, |initRamp δ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (initRamp_mem δ t).1]; exact (initRamp_mem δ t).2
  have hχ0 : ∀ t, t ∉ Iio δ → initRamp δ t = 0 := fun t ht =>
    initRamp_eq_zero hδ (not_lt.1 ht)
  have hfm : Measurable f := hf.measurable
  have hA : ∫ᵛ z, initRamp δ z.1 * f z.2 ∂•σ ≤ max M 0 * ε := by
    refine le_of_tendsto (hw _ hρ) (Eventually.of_forall fun n => ?_)
    have := (integral_cutoff_bounds (hc n) measurableSet_Iio hχm
      (fun t => (initRamp_mem δ t).1) (fun t => (initRamp_mem δ t).2) hχ0 hfm hM0 hf0 hfM').2
    refine le_trans this ?_
    have h4 : (τ' n).toJordanDecomposition.posPart.real
        (Iio δ ×ˢ (univ : Set (Fin N → ℝ))) ≤ ε :=
      le_trans (measureReal_mono (initLayer_mono hδ1) (measure_ne_top _ _)) (h₁' n)
    exact le_trans (mul_le_mul_of_nonneg_left h4 hM0) le_rfl
  have hB : |∫ᵛ z, initRamp δ z.1 * f z.2 ∂•τv| ≤ max M 0 * ε := by
    refine (abs_integral_cutoff_le hcv measurableSet_Iio hχm hχ1 hχ0 hfm hM0
      hfM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact (measureReal_mono (initLayer_mono hδ2) (measure_ne_top _ _)).trans h₂
  rw [face0_identity hT hv hid hσ hf hδ hδT]
  have hηε : 2 * (max M 0 * ε) ≤ η := by
    rw [hεdef]
    rw [show 2 * (max M 0 * (η / (2 * (max M 0 + 1)))) = η * (max M 0 / (max M 0 + 1)) by
      field_simp]
    have : max M 0 / (max M 0 + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
    nlinarith
  have := (abs_le.1 hB).1
  linarith

end Consequences

end Faces

end

end AnalysisBase.BoundedVariation
