/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVCompactnessTraces
import AnalysisBase.BoundedVariation.BoxBVCompactnessLateral
import AnalysisBase.BoundedVariation.BoxBVUnique

/-!
# Compactness on the box: the limit measure lives on the time faces

Let `uₖ` be `HasBoxBV`, with total variation of the time measures bounded, converging in `L¹` to a
function `v` which has the box structure with time measure `τv`. Let `σ` be a weak-star limit of the
time measures on the closed cylinder (`exists_subseq_boxMeasure_limit`). Then

* `σ` restricted to the open cylinder is `τv` (`signedRestrict_boxCylinder_eq`), by the uniqueness
  of a time measure (`boxBV_signed_eq_of_smooth_tests`) and the time identity of both;
* `σ` does not charge the lateral boundary (`boxBV_time_limit_lateral`);
* hence `σ = τv + σ|_{t=0} + σ|_{t=T}`, with `σ|_{t=0}`, `σ|_{t=T}` the parts of `σ` on the time
  faces `{0} × ℝᴺ` and `{T} × ℝᴺ` (`integral_split_faces`);
* **the endpoint defect** (`boxBV_endpoint_defect_faces`): for every `C¹` function `f` of the space
  variable, the weak limit of the terminal traces is `∫ vEnd f + ∫ f dσ|_{t=T}` and that of the
  initial traces is `∫ v0 f - ∫ f dσ|_{t=0}`.

So the limit of the terminal traces is the terminal trace of `v` exactly when `σ` does not charge
the terminal face `{T} × Ω̄`. Compactness alone does not say that (`gap:terminal-trace`).
The hypothesis that the limit `v` has the box structure is **not derived here**.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Restrict

variable {X : Type*} [MeasurableSpace X]

/-- The restriction of a finite signed measure to a set, through the Jordan parts. -/
def signedRestrict (S : Set X) (σ : SignedMeasure X) : SignedMeasure X :=
  diffSigned (σ.toJordanDecomposition.posPart.restrict S)
    (σ.toJordanDecomposition.negPart.restrict S)

theorem signedRestrict_apply (S : Set X) (σ : SignedMeasure X) {A : Set X} (hA : MeasurableSet A) :
    signedRestrict S σ A = (σ.toJordanDecomposition.posPart (A ∩ S)).toReal -
      (σ.toJordanDecomposition.negPart (A ∩ S)).toReal := by
  unfold signedRestrict diffSigned
  rw [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, measureReal_def, measureReal_def,
    Measure.restrict_apply hA, Measure.restrict_apply hA]

theorem signedRestrict_variation_compl {S : Set X} (hS : MeasurableSet S) (σ : SignedMeasure X) :
    (signedRestrict S σ).variation Sᶜ = 0 := by
  refine boxBV_variation_eq_zero_of_forall _ hS.compl fun A hA hAS => ?_
  rw [signedRestrict_apply S σ hA]
  have : A ∩ S = ∅ := eq_empty_of_forall_notMem fun z hz => hAS hz.1 hz.2
  simp [this]

theorem integral_signedRestrict {S : Set X} (hS : MeasurableSet S) {σ : SignedMeasure X}
    {f : X → ℝ} (hf : Integrable f σ.variation) :
    ∫ᵛ x, f x ∂•(signedRestrict S σ) = ∫ᵛ x, S.indicator f x ∂•σ := by
  have hvar : σ.variation = σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hI := hf
  rw [hvar] at hI
  have hp := hI.left_of_add_measure
  have hn := hI.right_of_add_measure
  have hi : Integrable (S.indicator f) σ.variation := hf.indicator hS
  unfold signedRestrict
  rw [integral_diffSigned hp.restrict hn.restrict, integral_signed_eq_jordan σ hi,
    integral_indicator hS, integral_indicator hS]

end Restrict

section Faces

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}
  {u : ℕ → ℝ × (Fin N → ℝ) → ℝ} {g : ℕ → ℝ × (Fin N → ℝ) → Fin N → ℝ}
  {τ : ℕ → SignedMeasure (ℝ × (Fin N → ℝ))} {u0 uEnd : ℕ → (Fin N → ℝ) → ℝ}
  {uLat : ℕ → ℝ × (Fin N → ℝ) → ℝ} {v : ℝ × (Fin N → ℝ) → ℝ}
  {hg : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τv : SignedMeasure (ℝ × (Fin N → ℝ))}
  {v0 vEnd : (Fin N → ℝ) → ℝ} {vLat : ℝ × (Fin N → ℝ) → ℝ}

/-- **The restriction of the limit measure to the open cylinder is the time measure of the
limit.** -/
theorem signedRestrict_boxCylinder_eq {σ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0) :
    signedRestrict (boxCylinder a b T) σ = τv := by
  refine boxBV_signed_eq_of_smooth_tests (boxBV_isOpen_cylinder a b T)
    (signedRestrict_variation_compl (measurableSet_boxCylinder a b T) σ)
    hv.variation_compl_eq_zero fun ψ hψ hcs hts => ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hI : Integrable ψ σ.variation := by
    refine Integrable.of_bound hψ1.continuous.aestronglyMeasurable
      (Classical.choose (hψ1.continuous.bounded_above_of_compact_support hcs)) ?_
    exact Eventually.of_forall fun z =>
      Classical.choose_spec (hψ1.continuous.bounded_above_of_compact_support hcs) z
  have hind : (boxCylinder a b T).indicator ψ = ψ := by
    funext z
    by_cases hz : z ∈ boxCylinder a b T
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      exact (image_eq_zero_of_notMem_tsupport fun h => hz (hts h)).symm
  rw [integral_signedRestrict (measurableSet_boxCylinder a b T) hI, hind,
    hid ψ hψ1 (fun x => (boxBV_test_time_zero hts x).1) (fun x => (boxBV_test_time_zero hts x).2)]
  have := hv.time_weak hψ1 (fun x => (boxBV_test_time_zero hts x).1)
    (fun x => (boxBV_test_time_zero hts x).2)
  linarith

/-- The time faces `{0} × ℝᴺ` and `{T} × ℝᴺ`. -/
theorem measurableSet_face (s : ℝ) : MeasurableSet ({s} ×ˢ (univ : Set (Fin N → ℝ))) :=
  (measurableSet_singleton s).prod MeasurableSet.univ

/-- **A continuous test against a measure on the closed cylinder with no lateral mass**:
`∫ ρ dσ = ∫ ρ dτv + ∫ ρ dσ|_{t=0} + ∫ ρ dσ|_{t=T}`. -/
theorem integral_split_faces (hT : 0 < T) {σ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0)
    {ρ : ℝ × (Fin N → ℝ) → ℝ} (hρ : Continuous ρ) :
    ∫ᵛ z, ρ z ∂•σ = (∫ᵛ z, ρ z ∂•τv) +
      (∫ᵛ z, ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator ρ z ∂•σ) +
        ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator ρ z ∂•σ := by
  have hlat := boxBV_time_limit_lateral hσ hv.integrable_u hid
  obtain ⟨M, hM⟩ := (isCompact_closedBoxCylinder (a := a) (b := b)
    (T := T)).exists_bound_of_continuousOn hρ.continuousOn
  have hZ : ∀ᵐ z ∂σ.variation, z ∈ closedBoxCylinder a b T := by
    rw [ae_iff]; exact hσ
  have hE : ∀ᵐ z ∂σ.variation, z ∉ Ioo 0 T ×ˢ (boxOpen a b)ᶜ :=
    measure_eq_zero_iff_ae_notMem.mp hlat
  have hbd : ∀ f : ℝ × (Fin N → ℝ) → ℝ, AEStronglyMeasurable f σ.variation →
      (∀ z ∈ closedBoxCylinder a b T, ‖f z‖ ≤ max M 0) → Integrable f σ.variation :=
    fun f hf hb => Integrable.of_bound hf (max M 0) (hZ.mono fun z hz => hb z hz)
  have hmeas : ∀ S : Set (ℝ × (Fin N → ℝ)), MeasurableSet S →
      AEStronglyMeasurable (S.indicator ρ) σ.variation := fun S hS =>
    (hρ.measurable.indicator hS).aestronglyMeasurable
  have hbdind : ∀ S : Set (ℝ × (Fin N → ℝ)), ∀ z ∈ closedBoxCylinder a b T,
      ‖S.indicator ρ z‖ ≤ max M 0 := fun S z hz => by
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]; exact (hM z hz).trans (le_max_left _ _)
    · rw [indicator_of_notMem h]; simp
  have hQ := hbd _ (hmeas _ (measurableSet_boxCylinder a b T)) (hbdind _)
  have h0 := hbd _ (hmeas _ (measurableSet_face 0)) (hbdind _)
  have hTf := hbd _ (hmeas _ (measurableSet_face T)) (hbdind _)
  have hρI : Integrable ρ σ.variation :=
    hbd ρ hρ.aestronglyMeasurable fun z hz => (hM z hz).trans (le_max_left _ _)
  -- the pointwise decomposition, almost everywhere
  have hdec : ρ =ᵐ[σ.variation] fun z => (boxCylinder a b T).indicator ρ z +
      ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator ρ z +
        ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator ρ z := by
    filter_upwards [hZ, hE] with z hz hzE
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    by_cases ht0 : z.1 = 0
    · have hz0 : z ∈ ({0} ×ˢ (univ : Set (Fin N → ℝ))) := ⟨by simpa using ht0, mem_univ _⟩
      have hzQ : z ∉ boxCylinder a b T := fun h => by have := h.1.1; linarith
      have hzT : z ∉ ({T} ×ˢ (univ : Set (Fin N → ℝ))) := fun h => by
        have := h.1; simp at this; linarith
      simp [indicator_of_mem hz0, indicator_of_notMem hzQ, indicator_of_notMem hzT]
    · by_cases htT : z.1 = T
      · have hzT : z ∈ ({T} ×ˢ (univ : Set (Fin N → ℝ))) := ⟨by simpa using htT, mem_univ _⟩
        have hzQ : z ∉ boxCylinder a b T := fun h => by have := h.1.2; linarith
        have hz0 : z ∉ ({0} ×ˢ (univ : Set (Fin N → ℝ))) := fun h => by
          have := h.1; simp at this; linarith
        simp [indicator_of_mem hzT, indicator_of_notMem hzQ, indicator_of_notMem hz0]
      · have ht : z.1 ∈ Ioo 0 T := ⟨lt_of_le_of_ne h1 (Ne.symm ht0), lt_of_le_of_ne h2 htT⟩
        have hy : z.2 ∈ boxOpen a b := by
          by_contra hy; exact hzE ⟨ht, hy⟩
        have hzQ : z ∈ boxCylinder a b T := ⟨ht, hy⟩
        have hz0 : z ∉ ({0} ×ˢ (univ : Set (Fin N → ℝ))) := fun h => ht0 (by simpa using h.1)
        have hzT : z ∉ ({T} ×ˢ (univ : Set (Fin N → ℝ))) := fun h => htT (by simpa using h.1)
        simp [indicator_of_mem hzQ, indicator_of_notMem hz0, indicator_of_notMem hzT]
  rw [VectorMeasure.integral_congr_ae hdec, VectorMeasure.integral_fun_add (hQ.fun_add h0) hTf,
    VectorMeasure.integral_fun_add hQ h0]
  -- the open part is the time measure of the limit
  have hres := signedRestrict_boxCylinder_eq hv hid hσ
  have hρτ : Integrable ρ σ.variation := hρI
  have := integral_signedRestrict (measurableSet_boxCylinder a b T) hρτ (σ := σ)
  rw [hres] at this
  rw [← this]

/-- **The endpoint defect on the box, at the faces.** In the situation of `boxBV_endpoint_defect`
(`HasBoxBV` sequence with bounded time measures, `L¹` limit `v` with the box structure), a
subsequence of the time measures converges weakly-star on the closed cylinder to `σ`, and

* `σ` does not charge the lateral boundary,
* `σ` restricted to the open cylinder is the time measure `τv` of `v`,
* for every `C¹` function `f` of the space variable, the weak limit of the terminal traces is
  `∫ vEnd f + ∫ f dσ|_{t=T}` and that of the initial traces is `∫ v0 f - ∫ f dσ|_{t=0}`.

Thus the limit of the terminal traces is the terminal trace of `v` **exactly when `σ` does not
charge the terminal face** `{T} × Ω̄`. -/
theorem boxBV_endpoint_defect_faces (hab : a ≤ b) (hT : 0 < T)
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k)) {C : ℝ}
    (hC : ∀ k, ((τ k).variation univ).toReal ≤ C)
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hL1 : Tendsto (fun k => ∫ z, |u k z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (σ : SignedMeasure (ℝ × (Fin N → ℝ))), StrictMono k ∧
      σ.variation (closedBoxCylinder a b T)ᶜ = 0 ∧
      (∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
        Tendsto (fun n => ∫ᵛ z, f z ∂•(τ (k n))) atTop (𝓝 (∫ᵛ z, f z ∂•σ))) ∧
      σ.variation (Ioo 0 T ×ˢ (boxOpen a b)ᶜ) = 0 ∧
      signedRestrict (boxCylinder a b T) σ = τv ∧
      (∀ f : (Fin N → ℝ) → ℝ, ContDiff ℝ 1 f →
        Tendsto (fun n => ∫ x, uEnd (k n) x * f x ∂boxMeasure a b) atTop
          (𝓝 ((∫ x, vEnd x * f x ∂boxMeasure a b) +
            ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ))) ∧
      (∀ f : (Fin N → ℝ) → ℝ, ContDiff ℝ 1 f →
        Tendsto (fun n => ∫ x, u0 (k n) x * f x ∂boxMeasure a b) atTop
          (𝓝 ((∫ x, v0 x * f x ∂boxMeasure a b) -
            ∫ᵛ z, ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ))) := by
  obtain ⟨k, σ, hk, hσ, hw, hterm, hinit⟩ := boxBV_endpoint_defect hab hT h hC hv hL1
  have hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T := by
    intro φ hφ h0 hT'
    have h1 := hw φ hφ.continuous
    have hd : Continuous fun z => fderiv ℝ φ z ((1 : ℝ), (0 : Fin N → ℝ)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨M, hM⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) hd
    have h2 := tendsto_integral_mul_of_L1 (fun n => (h (k n)).integrable_u) hv.integrable_u
      hd.aestronglyMeasurable hM (hL1.comp hk.tendsto_atTop)
    have h3 : ∀ n, ∫ᵛ z, φ z ∂•(τ (k n)) =
        -∫ z, u (k n) z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T := fun n => by
      have := (h (k n)).time_weak hφ h0 hT'
      linarith
    simp only [h3] at h1
    exact tendsto_nhds_unique h1 h2.neg
  have hlat := boxBV_time_limit_lateral hσ hv.integrable_u hid
  refine ⟨k, σ, hk, hσ, hw, hlat, signedRestrict_boxCylinder_eq hv hid hσ, fun f hf => ?_,
    fun f hf => ?_⟩
  · have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => z.1 / T * f z.2 :=
      ((continuous_fst.div_const T).mul (hf.continuous.comp continuous_snd))
    have hs := integral_split_faces hT hv hid hσ hρ
    have e0 : ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator
        (fun z : ℝ × (Fin N → ℝ) => z.1 / T * f z.2) = fun _ => 0 := by
      funext z
      by_cases hz : z ∈ ({0} ×ˢ (univ : Set (Fin N → ℝ)))
      · rw [indicator_of_mem hz]
        have : z.1 = 0 := by simpa using hz.1
        simp [this]
      · rw [indicator_of_notMem hz]
    have eT : ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator
        (fun z : ℝ × (Fin N → ℝ) => z.1 / T * f z.2) =
        ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) := by
      funext z
      by_cases hz : z ∈ ({T} ×ˢ (univ : Set (Fin N → ℝ)))
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        have : z.1 = T := by simpa using hz.1
        simp [this, div_self hT.ne']
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    rw [e0, eT, VectorMeasure.integral_zero] at hs
    have key := hterm f hf
    have : (∫ᵛ z, (z.1 / T) * f z.2 ∂•σ) - ∫ᵛ z, (z.1 / T) * f z.2 ∂•τv =
        ∫ᵛ z, ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ := by
      linarith
    rw [this] at key
    exact key
  · have hρ : Continuous fun z : ℝ × (Fin N → ℝ) => (1 - z.1 / T) * f z.2 :=
      (continuous_const.sub (continuous_fst.div_const T)).mul (hf.continuous.comp continuous_snd)
    have hs := integral_split_faces hT hv hid hσ hρ
    have eT : ({T} ×ˢ (univ : Set (Fin N → ℝ))).indicator
        (fun z : ℝ × (Fin N → ℝ) => (1 - z.1 / T) * f z.2) = fun _ => 0 := by
      funext z
      by_cases hz : z ∈ ({T} ×ˢ (univ : Set (Fin N → ℝ)))
      · rw [indicator_of_mem hz]
        have : z.1 = T := by simpa using hz.1
        simp [this, div_self hT.ne']
      · rw [indicator_of_notMem hz]
    have e0 : ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator
        (fun z : ℝ × (Fin N → ℝ) => (1 - z.1 / T) * f z.2) =
        ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) := by
      funext z
      by_cases hz : z ∈ ({0} ×ˢ (univ : Set (Fin N → ℝ)))
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        have : z.1 = 0 := by simpa using hz.1
        simp [this]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    rw [e0, eT, VectorMeasure.integral_zero] at hs
    have key := hinit f hf
    have : (∫ᵛ z, (1 - z.1 / T) * f z.2 ∂•σ) - ∫ᵛ z, (1 - z.1 / T) * f z.2 ∂•τv =
        ∫ᵛ z, ({0} ×ˢ (univ : Set (Fin N → ℝ))).indicator (fun z => f z.2) z ∂•σ := by
      linarith
    rw [this] at key
    exact key

end Faces

end

end AnalysisBase.BoundedVariation
