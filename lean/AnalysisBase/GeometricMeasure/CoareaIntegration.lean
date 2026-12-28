/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.Coarea
import AnalysisBase.GeometricMeasure.CoareaTransport

/-!
# Integration over the level sets of a Lipschitz map

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.11 (printed p. 139): if `f : ℝⁿ → ℝᵐ` is Lipschitz, `n ≥ m`, and `g` is `ℒⁿ`-summable,
then `g|f⁻¹{y}` is `H^{n-m}`-summable for a.e. `y` and `∫ g Jf dx = ∫ (∫_{f⁻¹{y}} g dH^{n-m}) dy`.

The book proves first the case `g ≥ 0` measurable, by approximating `g` from below by simple
functions and using Theorem 3.10 for each level set, and then the signed case by `g = g⁺ - g⁻`.
Here the first case uses `Measurable.ennreal_induction` (indicator, sum, monotone supremum) in
place of the explicit series `g = ∑ (1/k) 1_{A_k}`; this is the same argument, with the monotone
convergence theorem on both sides. A function that is only a.e. equal to a Borel function is
reduced to it because the slices of a null set are `H^{n-m}`-null for a.e. `y`.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

section Nonneg

variable {n m : ℕ}

/-- The Jacobian as an extended nonnegative real is measurable. -/
theorem measurable_ofReal_jacGE_fderiv (f : 𝔼 n → 𝔼 m) :
    Measurable fun x => ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) :=
  (measurable_jacGE_fderiv f).ennreal_ofReal

/-- The case of a Borel function in Theorem 3.11 (nonnegative case). -/
theorem lintegral_mul_jacobian_eq_of_measurable (hmn : m ≤ n) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {g : 𝔼 n → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun y : 𝔼 m =>
        ∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) volume ∧
      ∫⁻ x, g x * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) ∂volume =
        ∫⁻ y : 𝔼 m, (∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) ∂volume := by
  have hJ := measurable_ofReal_jacGE_fderiv (n := n) (m := m) f
  refine Measurable.ennreal_induction (motive := fun g => AEMeasurable (fun y : 𝔼 m =>
        ∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) volume ∧
      ∫⁻ x, g x * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) ∂volume =
        ∫⁻ y : 𝔼 m, (∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) ∂volume)
    ?_ ?_ ?_ hg
  · intro c s hs
    have h1 : ∀ y : 𝔼 m, ∫⁻ x in f ⁻¹' {y}, s.indicator (fun _ => c) x
        ∂(μHE[n - m] : Measure (𝔼 n)) = c * μHE[n - m] (s ∩ f ⁻¹' {y}) := by
      intro y
      rw [lintegral_indicator_const hs, Measure.restrict_apply hs]
    simp only [h1]
    have hmeas := aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_of_lipschitz
      hmn hf hs.nullMeasurableSet
    refine ⟨hmeas.const_mul c, ?_⟩
    rw [lintegral_const_mul'' c hmeas]
    have h2 := coarea_formula hmn hf hs.nullMeasurableSet
    change ∫⁻ x in s, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) ∂volume = _ at h2
    rw [← h2, ← lintegral_const_mul _ hJ, ← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s <;> simp [hx]
  · intro g₁ g₂ _ hg₁ hg₂ ih₁ ih₂
    have hS : ∀ y : 𝔼 m, ∫⁻ x in f ⁻¹' {y}, (g₁ + g₂) x ∂(μHE[n - m] : Measure (𝔼 n)) =
        ∫⁻ x in f ⁻¹' {y}, g₁ x ∂(μHE[n - m] : Measure (𝔼 n)) +
          ∫⁻ x in f ⁻¹' {y}, g₂ x ∂(μHE[n - m] : Measure (𝔼 n)) := fun y =>
      lintegral_add_left hg₁ _
    simp only [hS]
    refine ⟨ih₁.1.add ih₂.1, ?_⟩
    calc ∫⁻ x, (g₁ + g₂) x * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) ∂volume
        = ∫⁻ x, g₁ x * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) ∂volume +
          ∫⁻ x, g₂ x * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) ∂volume := by
          simp_rw [Pi.add_apply, add_mul]
          exact lintegral_add_left (hg₁.mul hJ) _
      _ = _ := by rw [ih₁.2, ih₂.2, lintegral_add_left' ih₁.1]
  · intro g hgm hmono ih
    have hS : ∀ y : 𝔼 m, ∫⁻ x in f ⁻¹' {y}, (⨆ n, g n x) ∂(μHE[n - m] : Measure (𝔼 n)) =
        ⨆ k, ∫⁻ x in f ⁻¹' {y}, g k x ∂(μHE[n - m] : Measure (𝔼 n)) := fun y =>
      lintegral_iSup hgm hmono
    simp only [hS]
    refine ⟨AEMeasurable.iSup fun k => (ih k).1, ?_⟩
    simp_rw [ENNReal.iSup_mul]
    rw [lintegral_iSup (f := fun k x =>
        g k x * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)))
      (fun k => (hgm k).mul hJ) (fun a b hab x => by
        simp only; gcongr; exact hmono hab x),
      lintegral_iSup' (fun k => (ih k).1) (ae_of_all _ fun y a b hab =>
        lintegral_mono fun x => hmono hab x)]
    exact iSup_congr fun k => (ih k).2

/-- Two a.e. equal functions are `H^{n-m}`-a.e. equal on `f⁻¹{y}` for a.e. `y`, since a null set
meets almost every level set in an `H^{n-m}`-null set (Lemma 3.5 (iii)). -/
theorem ae_slice_ae_eq_of_ae_eq {β : Type*} (hmn : m ≤ n) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {g g' : 𝔼 n → β} (hae : g =ᵐ[volume] g') :
    ∀ᵐ y : 𝔼 m, g =ᵐ[(μHE[n - m] : Measure (𝔼 n)).restrict (f ⁻¹' {y})] g' := by
  set N : Set (𝔼 n) := {x | ¬ g x = g' x} with hNdef
  have hN0 : volume N = 0 := ae_iff.1 hae
  have h0 := lintegral_slice_eq_zero_of_volume_eq_zero hmn hf hN0
  have hmeas := aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_of_lipschitz
    hmn hf (NullMeasurableSet.of_null hN0)
  have hN : ∀ᵐ y : 𝔼 m, μHE[n - m] (N ∩ f ⁻¹' {y}) = 0 := (lintegral_eq_zero_iff' hmeas).1 h0
  filter_upwards [hN] with y hy
  have hcl : MeasurableSet (f ⁻¹' {y}) := hf.continuous.measurable (measurableSet_singleton y)
  refine (ae_restrict_iff' hcl).2 ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hy
  simp only [mem_ofPred_eq, not_imp] at hx
  exact ⟨hx.2, hx.1⟩

/-- The slice integrals of two a.e. equal functions agree for a.e. `y`. -/
theorem ae_lintegral_slice_eq_of_ae_eq (hmn : m ≤ n) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {g g' : 𝔼 n → ℝ≥0∞} (hae : g =ᵐ[volume] g') :
    ∀ᵐ y : 𝔼 m, ∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n)) =
      ∫⁻ x in f ⁻¹' {y}, g' x ∂(μHE[n - m] : Measure (𝔼 n)) :=
  (ae_slice_ae_eq_of_ae_eq hmn hf hae).mono fun _ hy => lintegral_congr_ae hy

/-- **Theorem 3.11, nonnegative case** (Evans–Gariepy, p. 139, Case 1). -/
theorem lintegral_mul_jacobian_eq_lintegral_lintegral_preimage_singleton {n m : ℕ} (hmn : m ≤ n)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {g : 𝔼 n → ℝ≥0∞} (hg : AEMeasurable g volume) :
    AEMeasurable (fun y : 𝔼 m =>
        ∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) volume ∧
      ∫⁻ x, g x * ENNReal.ofReal (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)))) ∂volume =
        ∫⁻ y : 𝔼 m,
          (∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) ∂volume := by
  have key := lintegral_mul_jacobian_eq_of_measurable hmn hf hg.measurable_mk
  have hae := hg.ae_eq_mk
  have hs := ae_lintegral_slice_eq_of_ae_eq hmn hf hae
  refine ⟨key.1.congr (hs.mono fun y hy => hy.symm), ?_⟩
  have h1 : ∫⁻ x, g x * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) ∂volume =
      ∫⁻ x, hg.mk g x * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) ∂volume :=
    lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
  exact h1.trans (key.2.trans (lintegral_congr_ae (hs.mono fun y hy => hy.symm)))

end Nonneg

section Signed

variable {n m : ℕ}

/-- **Theorem 3.11** (Evans–Gariepy, p. 139): integration of a summable function over the level
sets of a Lipschitz map. The book's proof (`g = g⁺ - g⁻`, the nonnegative case for each part, and
`Jf ≤ K^m`) is followed. -/
theorem integrable_and_integral_mul_jacobian_eq {n m : ℕ} (hmn : m ≤ n)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    (∀ᵐ y ∂(volume : Measure (𝔼 m)),
        Integrable g ((μHE[n - m] : Measure (𝔼 n)).restrict (f ⁻¹' {y}))) ∧
      Integrable (fun x => g x * (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m))))) volume ∧
      Integrable (fun y : 𝔼 m =>
        ∫ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) volume ∧
      ∫ x, g x * (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)))) ∂volume =
        ∫ y : 𝔼 m,
          (∫ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) ∂volume := by
  set μ : Measure (𝔼 n) := μHE[n - m] with hμ
  set J : 𝔼 n → ℝ := fun x => jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) with hJdef
  have hJm : Measurable J := measurable_jacGE_fderiv f
  have hJ0 : ∀ x, 0 ≤ J x := fun x => jacGE_nonneg _
  have hJK : ∀ x, J x ≤ (K : ℝ) ^ m := fun x => jacGE_fderiv_le_pow hf x
  change (∀ᵐ y ∂(volume : Measure (𝔼 m)), Integrable g (μ.restrict (f ⁻¹' {y}))) ∧
    Integrable (fun x => g x * J x) volume ∧
    Integrable (fun y : 𝔼 m => ∫ x in f ⁻¹' {y}, g x ∂μ) volume ∧
    ∫ x, g x * J x ∂volume = ∫ y : 𝔼 m, (∫ x in f ⁻¹' {y}, g x ∂μ) ∂volume
  -- the two parts
  have hgm : AEMeasurable g volume := hg.aemeasurable
  have hP := lintegral_mul_jacobian_eq_lintegral_lintegral_preimage_singleton hmn hf
    (g := fun x => ENNReal.ofReal (g x)) hgm.ennreal_ofReal
  have hM := lintegral_mul_jacobian_eq_lintegral_lintegral_preimage_singleton hmn hf
    (g := fun x => ENNReal.ofReal (-g x)) hgm.neg.ennreal_ofReal
  change AEMeasurable _ volume ∧ ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (J x) ∂volume = _
    at hP
  change AEMeasurable _ volume ∧ ∫⁻ x, ENNReal.ofReal (-g x) * ENNReal.ofReal (J x) ∂volume = _
    at hM
  set C : ℝ≥0∞ := ENNReal.ofReal ((K : ℝ) ^ m) with hC
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin : ∫⁻ x, ‖g x‖ₑ ∂volume ≠ ⊤ := hg.hasFiniteIntegral.ne
  have hbd : ∀ q : 𝔼 n → ℝ, (∀ x, ENNReal.ofReal (q x) ≤ ‖g x‖ₑ) →
      ∫⁻ x, ENNReal.ofReal (q x) * ENNReal.ofReal (J x) ∂volume ≠ ⊤ := by
    intro q hq
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin hCt) ?_
    rw [← lintegral_mul_const' _ _ hCt]
    refine lintegral_mono fun x => ?_
    gcongr
    · exact hq x
    · exact ENNReal.ofReal_le_ofReal (hJK x)
  have hP' := hbd (fun x => g x) fun x => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hM' := hbd (fun x => -g x) fun x => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact neg_le_abs _)
  set Sp : 𝔼 m → ℝ≥0∞ := fun y => ∫⁻ x in f ⁻¹' {y}, ENNReal.ofReal (g x) ∂μ with hSp
  set Sm : 𝔼 m → ℝ≥0∞ := fun y => ∫⁻ x in f ⁻¹' {y}, ENNReal.ofReal (-g x) ∂μ with hSm
  have hPfin : ∫⁻ y, Sp y ∂volume ≠ ⊤ := hP.2 ▸ hP'
  have hMfin : ∫⁻ y, Sm y ∂volume ≠ ⊤ := hM.2 ▸ hM'
  have hSpt : ∀ᵐ y ∂(volume : Measure (𝔼 m)), Sp y < ⊤ := ae_lt_top' hP.1 hPfin
  have hSmt : ∀ᵐ y ∂(volume : Measure (𝔼 m)), Sm y < ⊤ := ae_lt_top' hM.1 hMfin
  have hene : ∀ a : ℝ, ‖a‖ₑ ≤ ENNReal.ofReal a + ENNReal.ofReal (-a) := by
    intro a
    rcases le_total 0 a with h | h
    · have : ‖a‖ₑ = ENNReal.ofReal a := by rw [← ofReal_norm, Real.norm_of_nonneg h]
      simp [this]
    · have : ‖a‖ₑ = ENNReal.ofReal (-a) := by
        rw [← ofReal_norm, Real.norm_of_nonpos h]
      simp [this]
  have hsl : ∀ᵐ y ∂(volume : Measure (𝔼 m)), Integrable g (μ.restrict (f ⁻¹' {y})) := by
    filter_upwards [hSpt, hSmt, ae_slice_ae_eq_of_ae_eq hmn hf hg.1.ae_eq_mk] with y h1 h2 h3
    have hasm : AEStronglyMeasurable g (μ.restrict (f ⁻¹' {y})) :=
      ⟨hg.1.mk g, hg.1.stronglyMeasurable_mk, h3⟩
    refine ⟨hasm, ?_⟩
    have hm1 : AEMeasurable (fun x => ENNReal.ofReal (g x)) (μ.restrict (f ⁻¹' {y})) :=
      hasm.aemeasurable.ennreal_ofReal
    calc ∫⁻ x, ‖g x‖ₑ ∂μ.restrict (f ⁻¹' {y})
        ≤ ∫⁻ x, (ENNReal.ofReal (g x) + ENNReal.ofReal (-g x)) ∂μ.restrict (f ⁻¹' {y}) :=
          lintegral_mono fun x => hene (g x)
      _ = Sp y + Sm y := lintegral_add_left' hm1 _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h1, h2⟩
  have hgJ : Integrable (fun x => g x * J x) volume := by
    refine Integrable.mono' (hg.norm.mul_const ((K : ℝ) ^ m))
      (hg.1.mul hJm.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hJ0 x)]
    exact mul_le_mul_of_nonneg_left (hJK x) (norm_nonneg _)
  have hI : ∀ᵐ y ∂(volume : Measure (𝔼 m)),
      ∫ x in f ⁻¹' {y}, g x ∂μ = (Sp y).toReal - (Sm y).toReal := by
    filter_upwards [hsl] with y hy
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hy
  have hIp : Integrable (fun y => (Sp y).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hP.1 hPfin
  have hIm : Integrable (fun y => (Sm y).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hM.1 hMfin
  have hIint : Integrable (fun y : 𝔼 m => ∫ x in f ⁻¹' {y}, g x ∂μ) volume :=
    (hIp.sub hIm).congr (hI.mono fun y hy => hy.symm)
  refine ⟨hsl, hgJ, hIint, ?_⟩
  rw [integral_congr_ae hI, integral_sub hIp hIm, integral_toReal hP.1 hSpt,
    integral_toReal hM.1 hSmt, ← hP.2, ← hM.2,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgJ]
  congr 2
  · refine lintegral_congr fun x => ?_
    exact ENNReal.ofReal_mul' (hJ0 x)
  · refine lintegral_congr fun x => ?_
    rw [← neg_mul]; exact ENNReal.ofReal_mul' (hJ0 x)

end Signed

end AnalysisBase.GeometricMeasure
