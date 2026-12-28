/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.GeometricMeasure.AreaFormula
import AnalysisBase.GeometricMeasure.InjectiveDerivativeDecomposition
import AnalysisBase.GeometricMeasure.LipschitzMultiplicity
import AnalysisBase.GeometricMeasure.AreaFormulaMultiplicityCase2

/-!
# The area formula with multiplicity

Solution of the challenge `Challenges.AnalysisBase.GeometricMeasure.AreaFormulaMultiplicity`:
Evans–Gariepy, Theorem 3.8 (printed p. 119, proof pp. 119 to 122).

The proof is the book's. Step 1 reduces to a Borel set `A` of points where `Df` exists, and splits
it into `A ∩ {Jf > 0}` and `A ∩ {Jf = 0}`. Case 1 (`Jf > 0`, steps 2 to 4) uses the Borel
decomposition of Lemma 3.3, on whose pieces `f` is injective. Case 2 (`Jf = 0`, steps 5 to 7) is
`AreaFormulaMultiplicityCase2`: `Hⁿ(f(A)) = 0`.

Deviations from the book. (1) In Case 1 the book's chain `t^{-2n} Hⁿ(f(F)) ≤ ∫_F Jf ≤
t^{2n} Hⁿ(f(F))` and the limit `t → 1` are replaced by the interface lemma
`lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`, which is the equality
`∫_F Jf = Hⁿ(f(F))` for a measurable `F` on which `f` is injective, differentiable, with injective
derivative (TauCeti's proof of that chain). (2) Since `f` is injective on each piece of Lemma 3.3,
a fibre meets each piece in at most one point, so the book's cubes in Case 1 are not needed and the
multiplicity function is exactly `∑_k 1_{f(F_k)}`. (3) Case 2 is as in
`AreaFormulaMultiplicityCase2`.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- The multiplicity function of a null set of `ℝⁿ` vanishes `Hⁿ`-almost everywhere
(Lemma 3.2(iii) for a null set). -/
theorem ae_multiplicity_eq_zero_of_volume_eq_zero {n m : ℕ} (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m}
    {K : ℝ≥0} (hf : LipschitzWith K f) {B : Set (𝔼 n)} (hB : volume B = 0) :
    ∀ᵐ y ∂(μHE[n] : Measure (𝔼 m)), (μHE[0] : Measure (𝔼 n)) (B ∩ f ⁻¹' {y}) = 0 := by
  have hBn : NullMeasurableSet B volume := NullMeasurableSet.of_null hB
  have h := lintegral_euclideanHausdorffMeasure_zero_inter_preimage_singleton_le hnm hf hBn
  rw [hB, mul_zero, nonpos_iff_eq_zero] at h
  exact (lintegral_eq_zero_iff'
    (aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz hnm hf
      hBn)).1 h

/-- The multiplicity function does not change, `Hⁿ`-almost everywhere, if the set changes by a
null set. -/
theorem ae_multiplicity_eq_of_ae_eq {n m : ℕ} (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A A' : Set (𝔼 n)} (h : A =ᵐ[volume] A') :
    ∀ᵐ y ∂(μHE[n] : Measure (𝔼 m)),
      (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) = (μHE[0] : Measure (𝔼 n)) (A' ∩ f ⁻¹' {y}) := by
  have h1 := ae_multiplicity_eq_zero_of_volume_eq_zero hnm hf (ae_eq_set.1 h).1
  have h2 := ae_multiplicity_eq_zero_of_volume_eq_zero hnm hf (ae_eq_set.1 h).2
  filter_upwards [h1, h2] with y hy1 hy2
  refine le_antisymm ?_ ?_
  · calc (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y})
        ≤ (μHE[0] : Measure (𝔼 n)) ((A' ∩ f ⁻¹' {y}) ∪ ((A \ A') ∩ f ⁻¹' {y})) :=
          measure_mono fun x hx => by
            by_cases hxA' : x ∈ A'
            · exact Or.inl ⟨hxA', hx.2⟩
            · exact Or.inr ⟨⟨hx.1, hxA'⟩, hx.2⟩
      _ ≤ (μHE[0] : Measure (𝔼 n)) (A' ∩ f ⁻¹' {y}) +
          (μHE[0] : Measure (𝔼 n)) ((A \ A') ∩ f ⁻¹' {y}) := measure_union_le _ _
      _ = _ := by rw [hy1, add_zero]
  · calc (μHE[0] : Measure (𝔼 n)) (A' ∩ f ⁻¹' {y})
        ≤ (μHE[0] : Measure (𝔼 n)) ((A ∩ f ⁻¹' {y}) ∪ ((A' \ A) ∩ f ⁻¹' {y})) :=
          measure_mono fun x hx => by
            by_cases hxA : x ∈ A
            · exact Or.inl ⟨hxA, hx.2⟩
            · exact Or.inr ⟨⟨hx.1, hxA⟩, hx.2⟩
      _ ≤ (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) +
          (μHE[0] : Measure (𝔼 n)) ((A' \ A) ∩ f ⁻¹' {y}) := measure_union_le _ _
      _ = _ := by rw [hy2, add_zero]

/-- A fibre of a continuous map is closed, and so is its trace on a measurable set measurable. -/
theorem measurableSet_inter_preimage_singleton {n m : ℕ} {f : 𝔼 n → 𝔼 m} (hf : Continuous f)
    {A : Set (𝔼 n)} (hA : MeasurableSet A) (y : 𝔼 m) : MeasurableSet (A ∩ f ⁻¹' {y}) :=
  hA.inter (hf.measurable (measurableSet_singleton y))

/-- **Case 1 of Theorem 3.8** (Evans–Gariepy, steps 2 to 4, pp. 119 to 121): the area formula for
a measurable set of points where `Df` exists and `Jf > 0`. -/
theorem lintegral_normDet_eq_lintegral_multiplicity_of_normDet_pos {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)} (hA : MeasurableSet A)
    (hP : ∀ x ∈ A, DifferentiableAt ℝ f x ∧
      0 < (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet) :
    ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
      ∫⁻ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) ∂(μHE[n] : Measure (𝔼 m)) := by
  obtain ⟨E, T, hEm, hEd, hEcov, hEinj, -⟩ :=
    exists_borel_decomposition_injective_deriv hnm hf (t := 2) (by norm_num)
  set F : ℕ → Set (𝔼 n) := fun k => A ∩ E k with hFdef
  have hFm : ∀ k, MeasurableSet (F k) := fun k => hA.inter (hEm k)
  have hFd : Pairwise (Function.onFun Disjoint F) := fun i j hij =>
    ((hEd hij).mono inter_subset_right inter_subset_right)
  have hFU : (⋃ k, F k) = A := by
    ext x
    simp only [mem_iUnion, hFdef, mem_inter_iff]
    constructor
    · rintro ⟨k, hxA, -⟩; exact hxA
    · intro hx
      have : x ∈ ⋃ k, E k := hEcov ▸ hP x hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨k, hx, hk⟩
  have hFinj : ∀ k, InjOn f (F k) := fun k => (hEinj k).mono inter_subset_right
  have hFim : ∀ k, ∫⁻ x in F k, ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet =
      (μHE[n] : Measure (𝔼 m)) (f '' F k) := by
    intro k
    have h := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image (hFm k)
      (fun x hx => (hP x hx.1).1) (fun x hx => ?_) (hFinj k)
    · rwa [finrank_euclideanSpace_fin] at h
    · have hpos := (hP x hx.1).2
      have hker : (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).ker = ⊥ := by
        by_contra hne
        exact hpos.ne' (LinearMap.normDet_eq_zero_iff_ker_ne_bot.2 hne)
      exact LinearMap.ker_eq_bot.1 hker
  have hN : ∀ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) =
      ∑' k, (f '' F k).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    have e : A ∩ f ⁻¹' {y} = ⋃ k, F k ∩ f ⁻¹' {y} := by
      rw [← iUnion_inter, hFU]
    rw [e, measure_iUnion (fun i j hij => (hFd hij).mono inter_subset_left inter_subset_left)
      (fun k => measurableSet_inter_preimage_singleton hf.continuous (hFm k) y)]
    refine tsum_congr fun k => ?_
    by_cases hy : y ∈ f '' F k
    · obtain ⟨x, hx, rfl⟩ := hy
      have e1 : F k ∩ f ⁻¹' {f x} = {x} := by
        ext z
        constructor
        · rintro ⟨hz, hfz⟩
          exact hFinj k hz hx hfz
        · rintro rfl; exact ⟨hx, rfl⟩
      rw [e1, indicator_of_mem (mem_image_of_mem f hx), euclideanHausdorffMeasure_zero_apply]
      simp
    · rw [indicator_of_notMem hy]
      have e1 : F k ∩ f ⁻¹' {y} = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => hy ⟨z, hz.1, hz.2⟩
      rw [e1]
      simp
  have hind : ∀ k, NullMeasurableSet (f '' F k) (μHE[n] : Measure (𝔼 m)) := fun k =>
    nullMeasurableSet_image_of_lipschitz hnm hf (hFm k).nullMeasurableSet
  simp_rw [hN]
  rw [lintegral_tsum fun k => aemeasurable_const.indicator₀ (hind k)]
  simp_rw [lintegral_indicator_const₀ (hind _), one_mul, ← hFim]
  rw [← lintegral_iUnion hFm hFd, hFU]

/-- **Case 2 of Theorem 3.8**: both sides vanish on a measurable set of points where `Df` exists and
`Jf = 0`. -/
theorem lintegral_normDet_eq_lintegral_multiplicity_of_normDet_eq_zero {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)} (hA : MeasurableSet A)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (hJ : ∀ x ∈ A, (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet = 0) :
    ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
      ∫⁻ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) ∂(μHE[n] : Measure (𝔼 m)) := by
  have hz := euclideanHausdorffMeasure_image_eq_zero_of_normDet_eq_zero hf hA hd hJ
  have hae : ∀ᵐ y ∂(μHE[n] : Measure (𝔼 m)), y ∉ f '' A := measure_eq_zero_iff_ae_notMem.1 hz
  have hR : ∫⁻ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) ∂(μHE[n] : Measure (𝔼 m)) = 0 := by
    rw [lintegral_eq_zero_iff' ?_]
    · filter_upwards [hae] with y hy
      have : A ∩ f ⁻¹' {y} = ∅ :=
        eq_empty_of_forall_notMem fun z hz => hy ⟨z, hz.1, hz.2⟩
      simp [this]
    · exact aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz hnm
        hf hA.nullMeasurableSet
  rw [hR]
  rw [setLIntegral_congr_fun hA (g := fun _ => 0) fun x hx => by simp [hJ x hx]]
  simp

/-- The area formula for a measurable set of points where `Df` exists (the book's step 1 and the
split `A = (A ∩ {Jf > 0}) ∪ (A ∩ {Jf = 0})`). -/
theorem lintegral_normDet_eq_lintegral_multiplicity_of_measurableSet {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)} (hA : MeasurableSet A)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ f x) :
    ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
      ∫⁻ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) ∂(μHE[n] : Measure (𝔼 m)) := by
  set P : Set (𝔼 n) := {x | DifferentiableAt ℝ f x ∧
    0 < (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet} with hPdef
  have hPm : MeasurableSet P := measurableSet_differentiable_normDet_pos f
  have hA1 : MeasurableSet (A ∩ P) := hA.inter hPm
  have hA2 : MeasurableSet (A \ P) := hA.diff hPm
  have hU : A = (A ∩ P) ∪ (A \ P) := (inter_union_sdiff A P).symm
  have hdisj : Disjoint (A ∩ P) (A \ P) :=
    disjoint_of_subset_right (fun x hx => hx) (disjoint_sdiff_right.mono_left inter_subset_right)
  have h1 := lintegral_normDet_eq_lintegral_multiplicity_of_normDet_pos hnm hf hA1
    (fun x hx => hx.2)
  have h2 := lintegral_normDet_eq_lintegral_multiplicity_of_normDet_eq_zero hnm hf hA2
    (fun x hx => hd x hx.1) (fun x hx => by
      have := LinearMap.normDet_nonneg (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)
      by_contra hne
      exact hx.2 ⟨hd x hx.1, lt_of_le_of_ne this (Ne.symm hne)⟩)
  have hN : ∀ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) =
      (μHE[0] : Measure (𝔼 n)) ((A ∩ P) ∩ f ⁻¹' {y}) +
        (μHE[0] : Measure (𝔼 n)) ((A \ P) ∩ f ⁻¹' {y}) := by
    intro y
    rw [← measure_union (hdisj.mono inter_subset_left inter_subset_left)
      (measurableSet_inter_preimage_singleton hf.continuous hA2 y), ← union_inter_distrib_right,
      ← hU]
  conv_lhs => rw [hU]
  rw [lintegral_union hA2 hdisj, h1, h2]
  simp_rw [hN]
  rw [lintegral_add_left'
    (aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz hnm hf
      hA1.nullMeasurableSet)]

/-- **The area formula** (Evans–Gariepy, Theorem 3.8, p. 119): for `f : ℝ^n → ℝ^m` Lipschitz,
`n ≤ m`, and every `ℒⁿ`-measurable `A ⊆ ℝ^n`,
`∫_A Jf dx = ∫_{ℝ^m} H⁰(A ∩ f⁻¹{y}) dHⁿ(y)`, both sides in `[0, ∞]`. The book's `Hⁿ` on `ℝ^m` is
`μHE[n]` (not `σ`-finite when `n < m`) and `H⁰` is counting measure, `μHE[0]`. The Jacobian is
`Jf(x) = [[Df(x)]] = |det S|` for `Df(x) = O ∘ S` (Evans–Gariepy, Section 3.2.1, for
`dim ℝ^n ≤ dim ℝ^m`), which is Mathlib's `LinearMap.normDet`, the convention of
`exists_borel_decomposition_injective_deriv` (Lemma 3.3). Where `f` is not differentiable `fderiv`
is `0`, which only changes the integrand on an `ℒⁿ`-null set (Rademacher's theorem), so the formula
is unaffected. The right-hand integrand is `AEMeasurable` by Lemma 3.2(ii) (see
`aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz`). -/
theorem area_formula_with_multiplicity {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
      ∫⁻ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) ∂(μHE[n] : Measure (𝔼 m)) := by
  obtain ⟨M, hMA, hMm, hMeq⟩ := hA.exists_measurable_subset_ae_eq
  have hD : ∀ᵐ x ∂(volume : Measure (𝔼 n)), DifferentiableAt ℝ f x := hf.ae_differentiableAt
  set A' : Set (𝔼 n) := M ∩ {x | DifferentiableAt ℝ f x} with hA'
  have hA'm : MeasurableSet A' := hMm.inter (measurableSet_of_differentiableAt ℝ f)
  have hAA' : A =ᵐ[volume] A' := by
    refine hMeq.symm.trans ?_
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hD] with x hx
    simp [hA', hx]
  rw [setLIntegral_congr hAA']
  rw [lintegral_normDet_eq_lintegral_multiplicity_of_measurableSet hnm hf hA'm
    (fun x hx => hx.2)]
  exact lintegral_congr_ae ((ae_multiplicity_eq_of_ae_eq hnm hf hAA').mono fun y hy => hy.symm)

end AnalysisBase.GeometricMeasure
