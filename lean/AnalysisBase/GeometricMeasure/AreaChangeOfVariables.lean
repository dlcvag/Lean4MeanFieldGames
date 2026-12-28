/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DecompositionNonnegative
import AnalysisBase.GeometricMeasure.NormDetBounds
import AnalysisBase.GeometricMeasure.AreaFormulaMultiplicity

/-!
# Change of variables for Lipschitz maps with multiplicity

Solution of the challenge `Challenges.AnalysisBase.GeometricMeasure.AreaChangeOfVariables`:
Evans–Gariepy, Theorem 3.9 (printed p. 122, proof pp. 122 to 123).

The proof is the book's. Case 1 (nonnegative `g`) writes `g = ∑_k (1/k) χ_{A_k}` by Theorem 1.12
and applies the area formula (Theorem 3.8) to each `A_k`, summing with the monotone convergence
theorem. Case 2 (`g` summable) writes `g = g⁺ - g⁻` and applies Case 1 to each part.

Points the book leaves implicit. The Jacobian satisfies `Jf ≤ Kⁿ` at every point
(`ofReal_normDet_fderiv_le`), so `∫ g^± Jf ≤ Kⁿ ∫ g^± < ∞`, and then `∑_{x ∈ f⁻¹{y}} g^±(x) < ∞`
for `Hⁿ`-a.e. `y`; this is the summability of `g` on the fibre. Case 1 is proved first for a Borel
function, then for an `ℒⁿ`-measurable one, since changing `g` on a null set changes the fibre sum
only on an `Hⁿ`-null set of `y` (Lemma 3.2(iii) for the null set).
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- The Jacobian `x ↦ [[Df(x)]]` is measurable. -/
theorem measurable_ofReal_normDet_fderiv {n m : ℕ} (f : 𝔼 n → 𝔼 m) :
    Measurable fun x => ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet :=
  ENNReal.measurable_ofReal.comp
    (continuous_normDet.measurable.comp (measurable_fderiv ℝ f))

/-- `Jf ≤ Kⁿ` at every point (where `f` is not differentiable `Jf` is `0` or `1`, and `1 ≤ Kⁿ`
only matters for `n = 0`, where `Kⁿ = 1`). -/
theorem normDet_fderiv_le {n m : ℕ} {K : ℝ≥0} {f : 𝔼 n → 𝔼 m} (hf : LipschitzWith K f) (x : 𝔼 n) :
    (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ≤ (K : ℝ) ^ n := by
  have h := normDet_le_pow_of_norm_le (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) (c := K) fun v =>
    ((fderiv ℝ f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))
  simpa [finrank_euclideanSpace_fin] using h

theorem ofReal_normDet_fderiv_le {n m : ℕ} {K : ℝ≥0} {f : 𝔼 n → 𝔼 m} (hf : LipschitzWith K f)
    (x : 𝔼 n) :
    ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ≤ (K : ℝ≥0∞) ^ n := by
  calc ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet
      ≤ ENNReal.ofReal ((K : ℝ) ^ n) := ENNReal.ofReal_le_ofReal (normDet_fderiv_le hf x)
    _ = (K : ℝ≥0∞) ^ n := by rw [ENNReal.ofReal_pow K.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The sum over a fibre of a function supported on `A` with constant value `c` is `c` times the
number of points of the fibre in `A`. -/
theorem tsum_preimage_indicator_const {n m : ℕ} (f : 𝔼 n → 𝔼 m) (A : Set (𝔼 n)) (c : ℝ≥0∞)
    (y : 𝔼 m) :
    ∑' x : f ⁻¹' {y}, A.indicator (fun _ => c) x =
      c * (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) := by
  rw [euclideanHausdorffMeasure_zero_apply, ← ENNReal.tsum_set_one, ← ENNReal.tsum_mul_left]
  rw [tsum_subtype (f ⁻¹' {y}) (fun x => A.indicator (fun _ => c) x),
    tsum_subtype (A ∩ f ⁻¹' {y}) (fun _ => c * 1)]
  refine tsum_congr fun x => ?_
  by_cases hxA : x ∈ A <;> by_cases hxf : x ∈ f ⁻¹' {y} <;> simp [indicator, hxA, hxf]

/-- Two functions that agree almost everywhere have fibre sums that agree for `Hⁿ`-a.e. `y`. -/
theorem ae_tsum_preimage_eq {n m : ℕ} (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {g g' : 𝔼 n → ℝ≥0∞} (h : g =ᵐ[volume] g') :
    ∀ᵐ y ∂(μHE[n] : Measure (𝔼 m)),
      ∑' x : f ⁻¹' {y}, g x = ∑' x : f ⁻¹' {y}, g' x := by
  have hZ : volume {x | g x ≠ g' x} = 0 := ae_iff.1 h
  filter_upwards [ae_multiplicity_eq_zero_of_volume_eq_zero hnm hf hZ] with y hy
  refine tsum_congr fun x => ?_
  by_contra hne
  have hx : ({x.1} : Set (𝔼 n)) ⊆ {x | g x ≠ g' x} ∩ f ⁻¹' {y} := by
    rintro _ rfl
    exact ⟨hne, x.2⟩
  have := measure_mono (μ := (μHE[0] : Measure (𝔼 n))) hx
  rw [hy, euclideanHausdorffMeasure_zero_apply] at this
  simp at this

/-- **Case 1 of Theorem 3.9 for a measurable function.** -/
theorem lintegral_mul_normDet_eq_of_measurable {n m : ℕ} (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m}
    {K : ℝ≥0} (hf : LipschitzWith K f) {g : 𝔼 n → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun y : 𝔼 m => ∑' x : f ⁻¹' {y}, g x) (μHE[n] : Measure (𝔼 m)) ∧
      ∫⁻ x, g x * ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
        ∫⁻ y : 𝔼 m, (∑' x : f ⁻¹' {y}, g x) ∂(μHE[n] : Measure (𝔼 m)) := by
  obtain ⟨A, hAm, hAg⟩ := AnalysisBase.Lp.exists_measurableSet_eq_tsum_indicator hg
  set c : ℕ → ℝ≥0∞ := fun k => ((k : ℝ≥0∞) + 1)⁻¹ with hc
  set J : 𝔼 n → ℝ≥0∞ := fun x => ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet with hJ
  have hJm : Measurable J := measurable_ofReal_normDet_fderiv f
  have hS : ∀ y : 𝔼 m, ∑' x : f ⁻¹' {y}, g x =
      ∑' k, c k * (μHE[0] : Measure (𝔼 n)) (A k ∩ f ⁻¹' {y}) := by
    intro y
    simp_rw [hAg]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun k => tsum_preimage_indicator_const f (A k) (c k) y
  have hae : ∀ k, AEMeasurable (fun y : 𝔼 m => c k * (μHE[0] : Measure (𝔼 n)) (A k ∩ f ⁻¹' {y}))
      (μHE[n] : Measure (𝔼 m)) := fun k =>
    (aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz hnm hf
      (hAm k).nullMeasurableSet).const_mul _
  refine ⟨?_, ?_⟩
  · simp_rw [hS]
    exact AEMeasurable.tsum hae
  · simp_rw [hS]
    rw [lintegral_tsum hae]
    have hL : ∀ x, g x * ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet =
        ∑' k, (A k).indicator (fun x => c k * J x) x := by
      intro x
      rw [hAg x, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun k => ?_
      by_cases hx : x ∈ A k <;> simp [indicator, hx, hc, hJ]
    simp_rw [hL]
    rw [lintegral_tsum (μ := volume) (f := fun k x => (A k).indicator (fun x => c k * J x) x)
      fun k => ((measurable_const.mul hJm).indicator (hAm k)).aemeasurable]
    refine tsum_congr fun k => ?_
    rw [lintegral_indicator (hAm k), lintegral_const_mul _ hJm,
      lintegral_const_mul'' _
        (aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz hnm hf
          (hAm k).nullMeasurableSet),
      area_formula_with_multiplicity hnm hf (hAm k).nullMeasurableSet]

/-- **Change of variables, nonnegative case** (Evans–Gariepy, Theorem 3.9, p. 122, Case 1 of the
proof). For `f : ℝ^n → ℝ^m` Lipschitz, `n ≤ m`, and `g : ℝ^n → [0, ∞]` `ℒⁿ`-measurable
(`AEMeasurable g volume`), the function `y ↦ ∑_{x ∈ f⁻¹{y}} g x` is `Hⁿ`-measurable on `ℝ^m`
(`AEMeasurable` for `μHE[n]`) and `∫ g Jf dx = ∫ (∑_{x ∈ f⁻¹{y}} g x) dHⁿ(y)`. The sum over the
fibre is a `tsum` over the subtype `f ⁻¹' {y}` in `[0, ∞]`, so no value is junk (it is
`∫_{f⁻¹{y}} g dH⁰`). The Jacobian is as in `area_formula_with_multiplicity`. -/
theorem lintegral_mul_normDet_eq_lintegral_tsum_preimage_singleton {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {g : 𝔼 n → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    AEMeasurable (fun y : 𝔼 m => ∑' x : f ⁻¹' {y}, g x) (μHE[n] : Measure (𝔼 m)) ∧
      ∫⁻ x, g x * ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
        ∫⁻ y : 𝔼 m, (∑' x : f ⁻¹' {y}, g x) ∂(μHE[n] : Measure (𝔼 m)) := by
  have h := lintegral_mul_normDet_eq_of_measurable hnm hf hg.measurable_mk
  have hS := ae_tsum_preimage_eq hnm hf hg.ae_eq_mk
  refine ⟨h.1.congr (hS.mono fun y hy => hy.symm), ?_⟩
  rw [lintegral_congr_ae (hg.ae_eq_mk.mono fun x hx => by rw [hx]), h.2]
  exact lintegral_congr_ae (hS.mono fun y hy => hy.symm)

/-- **Change of variables** (Evans–Gariepy, Theorem 3.9, p. 122): for `f : ℝ^n → ℝ^m` Lipschitz,
`n ≤ m`, and `g : ℝ^n → ℝ` `ℒⁿ`-summable, `∫ g Jf dx = ∫ (∑_{x ∈ f⁻¹{y}} g x) dHⁿ(y)`. The book
leaves implicit that the sum over the fibre makes sense for `Hⁿ`-a.e. `y` only, and that both sides
are integrals of summable functions. Since a `tsum` of a family that is not summable is `0` and a
Bochner integral of a non-integrable function is `0`, the conclusion says all of this: the family
`g|f⁻¹{y}` is summable for `Hⁿ`-a.e. `y`, `g Jf` is `ℒⁿ`-integrable, `y ↦ ∑_{x ∈ f⁻¹{y}} g x` is
`Hⁿ`-integrable, and the two integrals are equal. The book's proof gives each (`Jf ≤ K^n`
almost everywhere, and Case 1 for `g⁺` and `g⁻`). -/
theorem integrable_and_integral_mul_normDet_eq_integral_tsum_preimage_singleton {n m : ℕ}
    (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {g : 𝔼 n → ℝ}
    (hg : Integrable g volume) :
    (∀ᵐ y ∂(μHE[n] : Measure (𝔼 m)), Summable (fun x : f ⁻¹' {y} => g x)) ∧
      Integrable (fun x => g x * (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet) volume ∧
      Integrable (fun y : 𝔼 m => ∑' x : f ⁻¹' {y}, g x) (μHE[n] : Measure (𝔼 m)) ∧
      ∫ x, g x * (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
        ∫ y : 𝔼 m, (∑' x : f ⁻¹' {y}, g x) ∂(μHE[n] : Measure (𝔼 m)) := by
  set gp : 𝔼 n → ℝ≥0∞ := fun x => ENNReal.ofReal (g x) with hgp
  set gm : 𝔼 n → ℝ≥0∞ := fun x => ENNReal.ofReal (-g x) with hgm
  have hgpm : AEMeasurable gp volume := hg.aemeasurable.ennreal_ofReal
  have hgmm : AEMeasurable gm volume := hg.neg.aemeasurable.ennreal_ofReal
  have hgpf : ∫⁻ x, gp x < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm _) hg.hasFiniteIntegral
  have hgmf : ∫⁻ x, gm x < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm _) hg.neg.hasFiniteIntegral
  set J : 𝔼 n → ℝ≥0∞ := fun x => ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet with hJ
  have hJm : Measurable J := measurable_ofReal_normDet_fderiv f
  have key : ∀ φ : 𝔼 n → ℝ≥0∞, AEMeasurable φ volume → ∫⁻ x, φ x < ∞ → ∫⁻ x, φ x * J x < ∞ := by
    intro φ hφ hφf
    calc ∫⁻ x, φ x * J x ≤ ∫⁻ x, φ x * (K : ℝ≥0∞) ^ n :=
          lintegral_mono fun x => mul_le_mul_right (ofReal_normDet_fderiv_le hf x) _
      _ = (∫⁻ x, φ x) * (K : ℝ≥0∞) ^ n := lintegral_mul_const'' _ hφ
      _ < ∞ := ENNReal.mul_lt_top hφf (ENNReal.pow_lt_top ENNReal.coe_lt_top)
  obtain ⟨hSp, hIp⟩ := lintegral_mul_normDet_eq_lintegral_tsum_preimage_singleton hnm hf hgpm
  obtain ⟨hSm, hIm⟩ := lintegral_mul_normDet_eq_lintegral_tsum_preimage_singleton hnm hf hgmm
  have hpJ : ∫⁻ x, gp x * J x ≠ ∞ := (key gp hgpm hgpf).ne
  have hmJ : ∫⁻ x, gm x * J x ≠ ∞ := (key gm hgmm hgmf).ne
  have hpS : ∫⁻ y : 𝔼 m, (∑' x : f ⁻¹' {y}, gp x) ∂(μHE[n] : Measure (𝔼 m)) ≠ ∞ := by
    rw [← hIp]; exact hpJ
  have hmS : ∫⁻ y : 𝔼 m, (∑' x : f ⁻¹' {y}, gm x) ∂(μHE[n] : Measure (𝔼 m)) ≠ ∞ := by
    rw [← hIm]; exact hmJ
  have hpae := ae_lt_top' hSp hpS
  have hmae := ae_lt_top' hSm hmS
  have hpJm : AEMeasurable (fun x => gp x * J x) volume := hgpm.mul hJm.aemeasurable
  have hmJm : AEMeasurable (fun x => gm x * J x) volume := hgmm.mul hJm.aemeasurable
  have hsplit : ∀ x, g x = (gp x).toReal - (gm x).toReal := by
    intro x
    simp only [hgp, hgm, ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]
  have hpt : ∀ x, g x * (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet =
      (gp x * J x).toReal - (gm x * J x).toReal := by
    intro x
    have hnn := LinearMap.normDet_nonneg (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)
    simp only [hJ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ← sub_mul]
    rw [← hsplit x]
  have hfib : ∀ᵐ y ∂(μHE[n] : Measure (𝔼 m)), Summable (fun x : f ⁻¹' {y} => g x) := by
    filter_upwards [hpae, hmae] with y hp hm
    have h1 := ENNReal.summable_toReal hp.ne
    have h2 := ENNReal.summable_toReal hm.ne
    simp_rw [hsplit]
    exact h1.sub h2
  have hfibeq : ∀ᵐ y ∂(μHE[n] : Measure (𝔼 m)), ∑' x : f ⁻¹' {y}, g x =
      (∑' x : f ⁻¹' {y}, gp x).toReal - (∑' x : f ⁻¹' {y}, gm x).toReal := by
    filter_upwards [hpae, hmae] with y hp hm
    have h1 := ENNReal.summable_toReal hp.ne
    have h2 := ENNReal.summable_toReal hm.ne
    rw [ENNReal.tsum_toReal_eq fun x => ENNReal.ofReal_ne_top,
      ENNReal.tsum_toReal_eq fun x => ENNReal.ofReal_ne_top, ← h1.tsum_sub h2]
    exact tsum_congr fun x => hsplit x
  have hI1 : Integrable (fun x => (gp x * J x).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hpJm hpJ
  have hI2 : Integrable (fun x => (gm x * J x).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hmJm hmJ
  have hI3 : Integrable (fun y : 𝔼 m => (∑' x : f ⁻¹' {y}, gp x).toReal)
      (μHE[n] : Measure (𝔼 m)) := integrable_toReal_of_lintegral_ne_top hSp hpS
  have hI4 : Integrable (fun y : 𝔼 m => (∑' x : f ⁻¹' {y}, gm x).toReal)
      (μHE[n] : Measure (𝔼 m)) := integrable_toReal_of_lintegral_ne_top hSm hmS
  have hfun : (fun x => g x * (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet) =
      fun x => (gp x * J x).toReal - (gm x * J x).toReal := funext hpt
  refine ⟨hfib, ?_, ?_, ?_⟩
  · rw [hfun]; exact hI1.sub hI2
  · exact (hI3.sub hI4).congr (hfibeq.mono fun y hy => hy.symm)
  · rw [hfun, integral_sub hI1 hI2, integral_congr_ae hfibeq, integral_sub hI3 hI4,
      integral_toReal hpJm (ae_lt_top' hpJm hpJ), integral_toReal hmJm (ae_lt_top' hmJm hmJ),
      integral_toReal hSp hpae, integral_toReal hSm hmae, hIp, hIm]

end AnalysisBase.GeometricMeasure

