/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxFold
import AnalysisBase.Sobolev.BoxFoldSobolev

/-!
# The periodic even extension of a Sobolev function on a box: weak derivatives

For `a < b` the even reflection of `Ω = ∏ (aᵢ, bᵢ)` across both faces of each coordinate gives a
function `f ∘ boxFold` which is periodic of period `2 (bᵢ - aᵢ)` in the coordinate `xᵢ`. A
fundamental domain is `periodDomain a b = ∏ [aᵢ, 2bᵢ - aᵢ)`, made of the `2^N` cells with signs
`0` or `1` (no left reflection). This file proves, for `f ∈ W^{1,p}(Ω)`, the weak equation of
`f ∘ boxFold` on this fundamental domain against smooth test functions `φ` that are periodic in
the direction `xᵢ`:

`∫_D σᵢ (gᵢ ∘ fold) φ = - ∫_D (f ∘ fold) ∂ᵢφ`.

The proof reuses `BoxFoldSobolev.weak_deriv_of_vanishing_faces`: the sum of the `2^N` reflected
copies of `φ`, weighted by the signs, is smooth on `ℝ^N` and vanishes on `xᵢ = aᵢ` and `xᵢ = bᵢ`;
on `xᵢ = bᵢ` because the central cell and the right cell are mirror images, and on `xᵢ = aᵢ`
because the right cell is the mirror image translated by the period `2 (bᵢ - aᵢ)`.

* `periodDomain a b`, `rightSigns`, `restrict_periodDomain_eq_sum`: the measure of the domain as
  a sum of `2^N` transported box measures; `integral_periodDomain_eq_sum`.
* `halfTest`, `halfTest_eq_zero`, `fderiv_halfTest_single`.
* `weak_deriv_periodDomain`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.BoxSobolev AnalysisBase.Sobolev.BoxFoldSobolev

namespace AnalysisBase.Sobolev.BoxSobolevPeriodic

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ}

/-- The fundamental domain `∏ [aᵢ, 2bᵢ - aᵢ)` of the periodic even extension, of side
`2 (bᵢ - aᵢ)`. -/
def periodDomain (a b : Fin N → ℝ) : Set (Fin N → ℝ) :=
  Set.pi univ fun i => Ico (a i) (2 * b i - a i)

/-- The sign patterns of the `2^N` cells of the fundamental domain: no coordinate is reflected in
the left face. -/
def rightSigns (N : ℕ) : Finset (Fin N → SignType) :=
  open scoped Classical in Finset.univ.filter fun s => ∀ j, s j ≠ SignType.neg

theorem mem_rightSigns {s : Fin N → SignType} : s ∈ rightSigns N ↔ ∀ j, s j ≠ SignType.neg := by
  classical
  simp [rightSigns]

theorem measurableSet_periodDomain : MeasurableSet (periodDomain a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem periodDomain_subset_expandedBox (hlt : ∀ i, a i < b i) :
    periodDomain a b ⊆ expandedBox a b := fun x hx => by
  rw [expandedBox, mem_boxOpen]
  intro i
  have h := mem_univ_pi.1 hx i
  have := hlt i
  exact ⟨by linarith [h.1], h.2⟩

/-- A reflection with only `0`/`1` signs sends the box into the fundamental domain. -/
theorem boxOpen_subset_preimage_periodDomain {s : Fin N → SignType} (hs : s ∈ rightSigns N) :
    boxOpen a b ⊆ boxCellMap a b s ⁻¹' periodDomain a b := fun y hy => by
  have hyi := (mem_boxOpen a b).1 hy
  refine mem_univ_pi.2 fun i => ?_
  have h1 := hyi i
  have h2 := (mem_rightSigns.1 hs) i
  simp only [boxCellMap]
  cases hsi : s i
  · simp only [cellMap1D]; exact ⟨h1.1.le, by linarith [h1.1, h1.2]⟩
  · exact absurd hsi h2
  · simp only [cellMap1D]; exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩

/-- A reflection with a left face sends the box outside the fundamental domain. -/
theorem boxOpen_inter_preimage_periodDomain_eq_empty {s : Fin N → SignType}
    (hs : s ∉ rightSigns N) :
    boxCellMap a b s ⁻¹' periodDomain a b ∩ boxOpen a b = ∅ := by
  rw [mem_rightSigns] at hs
  push_neg at hs
  obtain ⟨j, hj⟩ := hs
  refine eq_empty_of_forall_notMem fun y ⟨hy1, hy2⟩ => ?_
  have h1 := mem_univ_pi.1 hy1 j
  have h2 := (mem_boxOpen a b).1 hy2 j
  simp only [boxCellMap, hj, cellMap1D] at h1
  linarith [h1.1, h2.1, h2.2]

/-- **The fundamental domain as `2^N` transported boxes.** -/
theorem restrict_periodDomain_eq_sum (hlt : ∀ i, a i < b i) :
    volume.restrict (periodDomain a b) =
      ∑ s ∈ rightSigns N, (boxMeasure a b).map (boxCellMap a b s) := by
  classical
  have hab : a ≤ b := fun i => (hlt i).le
  have h1 : volume.restrict (periodDomain a b) =
      (volume.restrict (expandedBox a b)).restrict (periodDomain a b) := by
    rw [Measure.restrict_restrict measurableSet_periodDomain,
      inter_eq_left.2 (periodDomain_subset_expandedBox hlt)]
  have hsumr : ∀ (μ : (Fin N → SignType) → Measure (Fin N → ℝ)),
      (∑ s, μ s).restrict (periodDomain a b) = ∑ s, (μ s).restrict (periodDomain a b) := by
    intro μ
    ext t ht
    simp only [Measure.restrict_apply ht, Measure.coe_finsetSum, Finset.sum_apply]
  rw [h1, restrict_expandedBox_eq_sum hab, hsumr]
  have hrw : ∀ s : Fin N → SignType,
      ((boxMeasure a b).map (boxCellMap a b s)).restrict (periodDomain a b) =
        if s ∈ rightSigns N then (boxMeasure a b).map (boxCellMap a b s) else 0 := by
    intro s
    rw [Measure.restrict_map (measurable_boxCellMap s) measurableSet_periodDomain,
      Measure.restrict_restrict ((measurableSet_periodDomain).preimage (measurable_boxCellMap s))]
    split_ifs with hs
    · rw [inter_eq_right.2 (boxOpen_subset_preimage_periodDomain hs)]
    · rw [boxOpen_inter_preimage_periodDomain_eq_empty hs]
      simp
  simp only [hrw]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp

theorem integrableOn_periodDomain_iff (hlt : ∀ i, a i < b i) {F : (Fin N → ℝ) → ℝ} :
    IntegrableOn F (periodDomain a b) ↔
      ∀ s ∈ rightSigns N, Integrable (fun y => F (boxCellMap a b s y)) (boxMeasure a b) := by
  rw [IntegrableOn, restrict_periodDomain_eq_sum hlt, integrable_finsetSum_measure]
  exact forall_congr' fun s => imp_congr_right fun _ =>
    (measurableEmbedding_boxCellMap (a := a) (b := b) s).integrable_map_iff

/-- **Change of variables over the `2^N` cells of the fundamental domain.** -/
theorem integral_periodDomain_eq_sum (hlt : ∀ i, a i < b i) {F : (Fin N → ℝ) → ℝ}
    (hF : IntegrableOn F (periodDomain a b)) :
    ∫ x in periodDomain a b, F x =
      ∑ s ∈ rightSigns N, ∫ y, F (boxCellMap a b s y) ∂boxMeasure a b := by
  have hF' := hF
  rw [IntegrableOn, restrict_periodDomain_eq_sum hlt, integrable_finsetSum_measure] at hF'
  rw [restrict_periodDomain_eq_sum hlt, integral_finsetSum_measure hF']
  exact Finset.sum_congr rfl fun s _ =>
    (measurableEmbedding_boxCellMap (a := a) (b := b) s).integral_map F

/-- An integrable function times a continuous function composed with a reflection is integrable
on the box. -/
theorem integrable_mul_comp_boxCellMap' {g : (Fin N → ℝ) → ℝ}
    (hg : Integrable g (boxMeasure a b)) {φ : (Fin N → ℝ) → ℝ} (hφ : Continuous φ)
    (s : Fin N → SignType) :
    Integrable (fun y => g y * φ (boxCellMap a b s y)) (boxMeasure a b) := by
  have hc : Continuous fun y => φ (boxCellMap a b s y) :=
    hφ.comp (contDiff_boxCellMap s).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine hg.mul_bdd (c := C) hc.aestronglyMeasurable ?_
  rw [boxMeasure, ae_restrict_iff' (measurableSet_boxOpen a b)]
  exact Eventually.of_forall fun y hy => hC y (boxOpen_subset_Icc a b hy)

/-! ### The folded test function over the half cells -/

/-- The test function `ψᵢ = ∑ₛ σᵢˢ · φ ∘ Φₛ` over the `2^N` cells of the fundamental domain. -/
def halfTest (a b : Fin N → ℝ) (φ : (Fin N → ℝ) → ℝ) (i : Fin N) (y : Fin N → ℝ) : ℝ :=
  ∑ s ∈ rightSigns N, boxCellSign s i * φ (boxCellMap a b s y)

theorem contDiff_halfTest {φ : (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin N) :
    ContDiff ℝ ∞ (halfTest a b φ i) :=
  ContDiff.sum fun s _ => contDiff_const.mul (hφ.comp (contDiff_boxCellMap s))

/-- The derivative of the half-cell test function: the signs cancel. -/
theorem fderiv_halfTest_single {φ : (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin N)
    (y : Fin N → ℝ) : fderiv ℝ (halfTest a b φ i) y (Pi.single i 1) =
      ∑ s ∈ rightSigns N, fderiv ℝ φ (boxCellMap a b s y) (Pi.single i 1) := by
  have hdiff : ∀ s ∈ rightSigns N,
      DifferentiableAt ℝ (fun y => boxCellSign s i * φ (boxCellMap a b s y)) y :=
    fun s _ => (contDiff_const.mul (hφ.comp (contDiff_boxCellMap s))).differentiable
      (by simp) y
  unfold halfTest
  rw [fderiv_fun_sum hdiff, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hd : DifferentiableAt ℝ (fun y => φ (boxCellMap a b s y)) y :=
    (hφ.comp (contDiff_boxCellMap s)).differentiable (by simp) y
  rw [fderiv_const_mul hd]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_comp_boxCellMap_single hφ, ← mul_assoc, boxCellSign_mul_self, one_mul]

/-- The reflection of the cell `s`, and of the cell obtained by toggling the `i`-th sign between
`0` and `1`, agree on the two faces `yᵢ = aᵢ`, `yᵢ = bᵢ`, up to a translation by `0` or `±` the
period. -/
theorem boxCellMap_toggle {i : Fin N} {y : Fin N → ℝ} (hy : y i = a i ∨ y i = b i)
    {s : Fin N → SignType} (hs : s i ≠ SignType.neg) :
    ∃ t : ℝ, (t = 0 ∨ t = 2 * (b i - a i) ∨ t = -(2 * (b i - a i))) ∧
      boxCellMap a b (Function.update s i (toggleRight (s i))) y =
        boxCellMap a b s y + t • Pi.single i 1 := by
  have hk : ∀ t : ℝ, (∀ k, k ≠ i → boxCellMap a b (Function.update s i (toggleRight (s i))) y k =
      boxCellMap a b s y k) →
      boxCellMap a b (Function.update s i (toggleRight (s i))) y i =
        boxCellMap a b s y i + t →
      boxCellMap a b (Function.update s i (toggleRight (s i))) y =
        boxCellMap a b s y + t • Pi.single i 1 := by
    intro t h1 h2
    funext k
    by_cases hki : k = i
    · subst hki; simp [h2]
    · simp [h1 k hki, hki]
  have hne : ∀ k, k ≠ i → boxCellMap a b (Function.update s i (toggleRight (s i))) y k =
      boxCellMap a b s y k := by
    intro k hki
    simp [boxCellMap, hki]
  cases hsi : s i
  · rw [hsi] at hk hne
    rcases hy with hy | hy
    · refine ⟨2 * (b i - a i), Or.inr (Or.inl rfl), hk _ hne ?_⟩
      simp [boxCellMap, hsi, toggleRight, cellMap1D, hy]; ring
    · refine ⟨0, Or.inl rfl, hk _ hne ?_⟩
      simp [boxCellMap, hsi, toggleRight, cellMap1D, hy]; ring
  · exact absurd hsi hs
  · rw [hsi] at hk hne
    rcases hy with hy | hy
    · refine ⟨-(2 * (b i - a i)), Or.inr (Or.inr rfl), hk _ hne ?_⟩
      simp [boxCellMap, hsi, toggleRight, cellMap1D, hy]; ring
    · refine ⟨0, Or.inl rfl, hk _ hne ?_⟩
      simp [boxCellMap, hsi, toggleRight, cellMap1D, hy]; ring

/-- **The half-cell test function vanishes on the faces perpendicular to `eᵢ`**, for a test
function `φ` periodic of period `2 (bᵢ - aᵢ)` in the direction `eᵢ`. -/
theorem halfTest_eq_zero {φ : (Fin N → ℝ) → ℝ} (i : Fin N)
    (hper : ∀ x, φ (x + (2 * (b i - a i)) • Pi.single i 1) = φ x) {y : Fin N → ℝ}
    (hy : y i = a i ∨ y i = b i) : halfTest a b φ i y = 0 := by
  classical
  have hper' : ∀ x t, (t = 0 ∨ t = 2 * (b i - a i) ∨ t = -(2 * (b i - a i))) →
      φ (x + t • Pi.single i 1) = φ x := by
    intro x t ht
    rcases ht with rfl | rfl | rfl
    · simp
    · exact hper x
    · have := hper (x + (-(2 * (b i - a i))) • Pi.single i 1)
      rw [add_assoc, ← add_smul] at this
      simpa using this.symm
  unfold halfTest
  refine Finset.sum_involution (fun s _ => Function.update s i (toggleRight (s i)))
    (fun s hs => ?_) (fun s hs _ hss => ?_) (fun s hs => ?_) (fun s _ => ?_)
  · have hsi : s i ≠ SignType.neg := mem_rightSigns.1 hs i
    obtain ⟨t, ht, hmap⟩ := boxCellMap_toggle (a := a) (b := b) hy hsi
    rw [hmap, hper' _ _ ht]
    have : boxCellSign (Function.update s i (toggleRight (s i))) i = - boxCellSign s i := by
      cases h : s i <;> simp_all [boxCellSign, toggleRight, cellSign1D]
    rw [this]; ring
  · have := congrFun hss i
    have hsi : s i ≠ SignType.neg := mem_rightSigns.1 hs i
    simp only [Function.update_self] at this
    cases h : s i <;> simp_all [toggleRight]
  · rw [mem_rightSigns] at hs ⊢
    intro j
    by_cases hj : j = i
    · subst hj
      have := hs j
      simp only [Function.update_self]
      cases h : s j <;> simp_all [toggleRight]
    · simpa [Function.update_of_ne hj] using hs j
  · funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      cases h : s j <;> simp [toggleRight]
    · simp [Function.update_of_ne hj]

/-! ### The weak equation on the fundamental domain -/

/-- **The weak equation of the folded function on the fundamental domain.** If `∂ᵢ f = g` weakly
on the box and `φ` is smooth on `ℝ^N` with period `2 (bᵢ - aᵢ)` in the direction `eᵢ`, then
`∫_D σᵢ (g ∘ fold) φ = - ∫_D (f ∘ fold) ∂ᵢφ` on `D = periodDomain a b`. -/
theorem weak_deriv_periodDomain (hlt : ∀ i, a i < b i) {i : Fin N} {f g : (Fin N → ℝ) → ℝ}
    (h : HasBoxWeakDeriv a b i f g) {φ : (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ x, φ (x + (2 * (b i - a i)) • Pi.single i 1) = φ x) :
    ∫ x in periodDomain a b, boxFoldSign a b x i * g (boxFold a b x) * φ x =
      -∫ x in periodDomain a b, f (boxFold a b x) * fderiv ℝ φ x (Pi.single i 1) := by
  have hab : a ≤ b := fun i => (hlt i).le
  have hper' : ∀ (G : (Fin N → ℝ) → ℝ) (s : Fin N → SignType), ∀ᵐ y ∂boxMeasure a b,
      G (boxFold a b (boxCellMap a b s y)) = G y := fun G s => by
    filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
    rw [boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hy)]
  have hsign : ∀ s : Fin N → SignType, ∀ᵐ y ∂boxMeasure a b,
      boxFoldSign a b (boxCellMap a b s y) i = boxCellSign s i := fun s => by
    filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
    rw [boxFoldSign_eq_boxCellSign hab (boxCellMap_mem_boxCell hy)]
  have hφc : Continuous φ := hφ.continuous
  have hL : ∫ x in periodDomain a b, boxFoldSign a b x i * g (boxFold a b x) * φ x =
      ∫ y, g y * halfTest a b φ i y ∂boxMeasure a b := by
    have hterm : ∀ s : Fin N → SignType, ∀ᵐ y ∂boxMeasure a b,
        boxFoldSign a b (boxCellMap a b s y) i * g (boxFold a b (boxCellMap a b s y)) *
          φ (boxCellMap a b s y) = boxCellSign s i * (g y * φ (boxCellMap a b s y)) :=
      fun s => by
        filter_upwards [hper' g s, hsign s] with y hy1 hy2
        rw [hy1, hy2]; ring
    have hint_s : ∀ s : Fin N → SignType, Integrable
        (fun y => boxCellSign s i * (g y * φ (boxCellMap a b s y))) (boxMeasure a b) :=
      fun s => (integrable_mul_comp_boxCellMap' h.2.1 hφc s).const_mul _
    have hintU : IntegrableOn (fun x => boxFoldSign a b x i * g (boxFold a b x) * φ x)
        (periodDomain a b) := by
      rw [integrableOn_periodDomain_iff hlt]
      exact fun s _ => (hint_s s).congr (by filter_upwards [hterm s] with y hy using hy.symm)
    rw [integral_periodDomain_eq_sum hlt hintU,
      Finset.sum_congr rfl fun s _ => integral_congr_ae (hterm s),
      ← integral_finsetSum _ fun s _ => hint_s s]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [halfTest, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hR : ∫ x in periodDomain a b, f (boxFold a b x) * fderiv ℝ φ x (Pi.single i 1) =
      ∫ y, f y * fderiv ℝ (halfTest a b φ i) y (Pi.single i 1) ∂boxMeasure a b := by
    have hdφ : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hterm : ∀ s : Fin N → SignType, ∀ᵐ y ∂boxMeasure a b,
        f (boxFold a b (boxCellMap a b s y)) * fderiv ℝ φ (boxCellMap a b s y) (Pi.single i 1) =
          f y * fderiv ℝ φ (boxCellMap a b s y) (Pi.single i 1) := fun s => by
      filter_upwards [hper' f s] with y hy
      rw [hy]
    have hint_s : ∀ s : Fin N → SignType, Integrable
        (fun y => f y * fderiv ℝ φ (boxCellMap a b s y) (Pi.single i 1)) (boxMeasure a b) :=
      fun s => integrable_mul_comp_boxCellMap' h.1 hdφ s
    have hintU : IntegrableOn (fun x => f (boxFold a b x) * fderiv ℝ φ x (Pi.single i 1))
        (periodDomain a b) := by
      rw [integrableOn_periodDomain_iff hlt]
      exact fun s _ => (hint_s s).congr (by filter_upwards [hterm s] with y hy using hy.symm)
    rw [integral_periodDomain_eq_sum hlt hintU,
      Finset.sum_congr rfl fun s _ => integral_congr_ae (hterm s),
      ← integral_finsetSum _ fun s _ => hint_s s]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [fderiv_halfTest_single hφ, Finset.mul_sum]
  rw [hL, hR]
  exact weak_deriv_of_vanishing_faces h (contDiff_halfTest hφ i)
    fun y hy => halfTest_eq_zero i hper hy

end

end AnalysisBase.Sobolev.BoxSobolevPeriodic
