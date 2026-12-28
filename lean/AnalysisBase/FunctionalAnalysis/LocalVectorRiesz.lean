/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.LocalVectorRieszNorm
import AnalysisBase.FunctionalAnalysis.LocalVectorRieszUnique

/-!
# The Riesz representation theorem with a polar density

Evans–Gariepy, revised edition, Theorem 1.38 and Definition 1.30, printed pp. 59–63. A linear
functional `L` on `C_c(X; ℝᵐ)` that is bounded on each compact set is `f ↦ ∫ f · σ dμ` for a
Radon measure `μ` and a measurable `σ` with `|σ| = 1` `μ`-a.e.

The proof follows the book (variation functional `λ`, its additivity, the measure, the density
from the dual of `L¹`, `|σ| = 1`) with three departures, each shorter than the book's route:

* the measure of Claims 1, 2 and the first part of Claim 4 is Mathlib's
  `NNRealRMK.rieszMeasure` of `λ`;
* the density `σ` of Claim 5 comes from a Hahn–Banach extension of the functional to `L¹` and
  the duality `(L¹)* = L^∞`, one coordinate at a time. The book says only "extend" to `L¹`, so
  this is the same step with the extension named;
* `|σ| = 1` (Claim 6) uses the density of `C_c` in `L¹(μ)` for both inequalities.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

/-- The Euclidean space `ℝ^d`. -/
local notation "𝔼 " d:max => EuclideanSpace ℝ (Fin d)

section General

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}
  (L : C_c(X, EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ)
  (hL : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(X, EuclideanSpace ℝ (Fin m)),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : X → EuclideanSpace ℝ (Fin m)) ⊆ K → L f ≤ C)

theorem integrable_nnreal {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℝ≥0)) :
    Integrable (fun x => (f x : ℝ)) μ := by
  have hc : Continuous (fun x => (f x : ℝ)) := NNReal.continuous_coe.comp f.continuous
  have hs : HasCompactSupport (fun x => (f x : ℝ)) :=
    f.hasCompactSupport.comp_left (g := fun r : ℝ≥0 => (r : ℝ)) (by simp)
  exact hc.integrable_of_hasCompactSupport hs

include hL in
/-- The lower inequality `∫ f dμ ≤ ∫ f |σ| dμ` on `C_c(X, ℝ≥0)`. -/
theorem integral_le_integral_mul_norm_cc (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (σ : X → EuclideanSpace ℝ (Fin m)) (hσm : AEStronglyMeasurable σ μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ B)
    (hrep : ∀ g : C_c(X, EuclideanSpace ℝ (Fin m)),
      Integrable (fun x => inner ℝ (g x) (σ x)) μ ∧ L g = ∫ x, inner ℝ (g x) (σ x) ∂μ)
    (hint : ∀ f : C_c(X, ℝ≥0), ∫ x, (f x : ℝ) ∂μ = lamR L (fun x => (f x : ℝ)))
    (f : C_c(X, ℝ≥0)) :
    ∫ x, (f x : ℝ) ∂μ ≤ ∫ x, (f x : ℝ) * ‖σ x‖ ∂μ := by
  rw [hint f]
  refine lamR_le L (fun g hg => ?_)
  have hfi := integrable_mul_norm hσm hB (integrable_nnreal μ f)
  rw [(hrep g).2]
  calc |∫ x, inner ℝ (g x) (σ x) ∂μ| = ‖∫ x, inner ℝ (g x) (σ x) ∂μ‖ := rfl
    _ ≤ ∫ x, ‖inner ℝ (g x) (σ x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (f x : ℝ) * ‖σ x‖ ∂μ := by
      refine integral_mono (hrep g).1.norm hfi (fun x => ?_)
      calc ‖inner ℝ (g x) (σ x)‖ ≤ ‖g x‖ * ‖σ x‖ := norm_inner_le_norm _ _
        _ ≤ (f x : ℝ) * ‖σ x‖ := mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)

include hL in
/-- `μ(V)` is the supremum of `L g` over `|g| ≤ 1`, `spt g ⊆ V`, for the Riesz measure. -/
theorem rieszMu_open (V : Set X) (hV : IsOpen V) :
    rieszMu L hL V = ⨆ g : {g : C_c(X, EuclideanSpace ℝ (Fin m)) //
        (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : X → EuclideanSpace ℝ (Fin m)) ⊆ V},
      ENNReal.ofReal (L g) := by
  haveI := rieszMu_regular L hL
  set μ := rieszMu L hL with hμ
  apply le_antisymm
  · refine le_of_forall_lt (fun r hr => ?_)
    obtain ⟨K, hKV, hK, hrK⟩ := Measure.Regular.innerRegular hV r hr
    obtain ⟨f, hf1, hfc, hfV, hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
    set S := ⨆ g : {g : C_c(X, EuclideanSpace ℝ (Fin m)) //
        (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : X → EuclideanSpace ℝ (Fin m)) ⊆ V},
      ENNReal.ofReal (L g) with hS
    let F : C_c(X, ℝ≥0) :=
      ⟨⟨fun x => (f x).toNNReal, continuous_real_toNNReal.comp f.continuous⟩,
        (show HasCompactSupport f from hfc).comp_left (g := Real.toNNReal) (by simp)⟩
    have hFx : ∀ x, (F x : ℝ) = f x := fun x => by
      show max (f x) 0 = f x
      exact max_eq_left (hf01 x).1
    have hFi := integrable_nnreal μ F
    have hKF : μ.real K ≤ ∫ x, (F x : ℝ) ∂μ := by
      calc μ.real K = ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂μ := by
            rw [integral_indicator_const _ hK.measurableSet]; simp
        _ ≤ ∫ x, (F x : ℝ) ∂μ := by
          refine integral_mono ((integrable_indicator_iff hK.measurableSet).2
            (integrableOn_const hK.measure_lt_top.ne)) hFi (fun x => ?_)
          by_cases hx : x ∈ K
          · simp only [indicator_of_mem hx, hFx, hf1 hx, Pi.one_apply]; exact le_rfl
          · simp only [indicator_of_notMem hx]; exact NNReal.coe_nonneg _
    have hlam : ENNReal.ofReal (lamR L (fun x => (F x : ℝ))) ≤ S := by
      by_cases hSt : S = ⊤
      · rw [hSt]; exact le_top
      · have : lamR L (fun x => (F x : ℝ)) ≤ S.toReal := by
          refine lamR_le L (fun g hg => ?_)
          obtain ⟨g', hg', hLg'⟩ := exists_pos_field L hg
          rw [← hLg']
          have hmem : ENNReal.ofReal (L g') ≤ S := by
            refine le_iSup (fun g : {g : C_c(X, EuclideanSpace ℝ (Fin m)) //
              (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : X → EuclideanSpace ℝ (Fin m)) ⊆ V} =>
              ENNReal.ofReal (L g)) ⟨g', fun x => ?_, ?_⟩
            · exact (hg' x).trans (by rw [hFx]; exact (hf01 x).2)
            · refine (closure_mono (fun x hx => ?_)).trans hfV
              have h1 : ‖g' x‖ ≠ 0 := by simpa using hx
              have h2 : (F x : ℝ) ≠ 0 := fun h0 => h1 (le_antisymm (h0 ▸ hg' x) (norm_nonneg _))
              rw [hFx] at h2
              exact h2
          exact (ENNReal.ofReal_le_iff_le_toReal hSt).1 hmem
        calc ENNReal.ofReal (lamR L (fun x => (F x : ℝ))) ≤ ENNReal.ofReal S.toReal :=
              ENNReal.ofReal_le_ofReal this
          _ = S := ENNReal.ofReal_toReal hSt
    calc r < μ K := hrK
      _ = ENNReal.ofReal (μ.real K) := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
      _ ≤ ENNReal.ofReal (∫ x, (F x : ℝ) ∂μ) := ENNReal.ofReal_le_ofReal hKF
      _ = ENNReal.ofReal (lamR L (fun x => (F x : ℝ))) := by rw [hμ, integral_rieszMu L hL F]
      _ ≤ S := hlam
  · refine iSup_le (fun g => ?_)
    have hsupp : ∀ x, x ∉ V → g.1 x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (g.2.2 h))
    have hle : ENNReal.ofReal (L g.1) ≤ ENNReal.ofReal (∫ x, ‖g.1 x‖ ∂μ) :=
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_L_le_integral L hL g.1))
    refine hle.trans ?_
    have hi : Integrable (fun x => ‖g.1 x‖) μ := (integrable_cc μ
      ⟨⟨fun x => ‖g.1 x‖, g.1.continuous.norm⟩, HasCompactSupport.intro g.1.hasCompactSupport
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])⟩).norm.congr (by simp)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => norm_nonneg _)]
    calc ∫⁻ x, ENNReal.ofReal ‖g.1 x‖ ∂μ ≤ ∫⁻ x, V.indicator 1 x ∂μ := by
          refine lintegral_mono (fun x => ?_)
          by_cases hx : x ∈ V
          · simp only [indicator_of_mem hx, Pi.one_apply]
            exact ENNReal.ofReal_le_one.2 (g.2.1 x)
          · simp [hsupp x hx, indicator_of_notMem hx]
      _ = μ V := by rw [lintegral_indicator_one hV.measurableSet]

end General

/-- **Riesz representation theorem on a locally compact space.** The statement of
`riesz_representation_radon` with `ℝⁿ` replaced by a second countable locally compact
Hausdorff space `X`; for `X = ↥U` with `U ⊆ ℝⁿ` open it is the form used for Theorem 5.1. -/
theorem riesz_representation_radon_locallyCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} (L : C_c(X, 𝔼 m) →ₗ[ℝ] ℝ)
    (hL : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(X, 𝔼 m),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : X → 𝔼 m) ⊆ K → L f ≤ C) :
    ∃ (μ : Measure X) (σ : X → 𝔼 m),
      μ.Regular ∧ AEStronglyMeasurable σ μ ∧ (∀ᵐ x ∂μ, ‖σ x‖ = 1) ∧
      (∀ f : C_c(X, 𝔼 m),
        Integrable (fun x => inner ℝ (f x) (σ x)) μ ∧
          L f = ∫ x, inner ℝ (f x) (σ x) ∂μ) ∧
      ∀ V : Set X, IsOpen V →
        μ V = ⨆ g : {g : C_c(X, 𝔼 m) // (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : X → 𝔼 m) ⊆ V},
          ENNReal.ofReal (L g) := by
  haveI := rieszMu_regular L hL
  set μ := rieszMu L hL with hμ
  have hb := abs_L_le_integral L hL
  obtain ⟨σ, hσm, hσB, hσ⟩ := exists_riesz_density L μ hb
  have hB0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb' : ∀ g : C_c(X, 𝔼 m), |∫ x, inner ℝ (g x) (σ x) ∂μ| ≤ ∫ x, ‖g x‖ ∂μ :=
    fun g => by rw [← (hσ g).2]; exact hb g
  have hf := integral_le_integral_mul_norm_cc L hL μ σ hσm hσB hσ (integral_rieszMu L hL)
  have hlow : ∀ s : Set X, MeasurableSet s → μ s < ⊤ → μ.real s ≤ ∫ x in s, ‖σ x‖ ∂μ := by
    intro s hs hμs
    have hφ : Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
      (integrable_indicator_iff hs).2 (integrableOn_const hμs.ne)
    have := integral_le_integral_mul_norm hσm hB0 hσB hf hφ (fun x => by
      by_cases hx : x ∈ s <;> simp [hx])
    have h1 : ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real s := by
      rw [integral_indicator_const _ hs]; simp
    have h2 : ∫ x, s.indicator (fun _ => (1 : ℝ)) x * ‖σ x‖ ∂μ = ∫ x in s, ‖σ x‖ ∂μ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ s <;> simp [hx]
    rwa [h1, h2] at this
  have hone : ∀ᵐ x ∂μ, ‖σ x‖ = 1 := by
    have hz : (fun x => ‖σ x‖ - 1) =ᵐ[μ] 0 := by
      refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hμs => ?_)
        (fun s hs hμs => ?_)
      · refine IntegrableOn.sub ?_ (integrableOn_const hμs.ne)
        refine Measure.integrableOn_of_bounded (M := m) hμs.ne hσm.norm ?_
        exact ae_restrict_of_ae (by filter_upwards [hσB] with x hx; simpa using hx)
      · have hi : IntegrableOn (fun x => ‖σ x‖) s μ := by
          refine Measure.integrableOn_of_bounded (M := m) hμs.ne hσm.norm ?_
          exact ae_restrict_of_ae (by filter_upwards [hσB] with x hx; simpa using hx)
        rw [integral_sub hi (integrableOn_const hμs.ne), setIntegral_const]
        have := le_antisymm (integral_norm_le_measure hσm hB0 hσB hb' hs hμs) (hlow s hs hμs)
        simp [this]
    filter_upwards [hz] with x hx
    simpa [sub_eq_zero] using hx
  exact ⟨μ, σ, inferInstance, hσm, hone, hσ, rieszMu_open L hL⟩

/-- **Riesz representation theorem** (Evans–Gariepy, Theorem 1.38 and Definition 1.30,
pp. 59–60). Let `L : C_c(ℝⁿ; ℝᵐ) → ℝ` be linear with `sup {L f | |f| ≤ 1, spt f ⊆ K} < ∞`
for each compact `K`. Then there are a Radon measure `μ` and a `μ`-measurable `σ` with
`|σ| = 1` `μ`-a.e. such that `L f = ∫ f · σ dμ` for all `f`, and `μ V` is the supremum of
`L g` over `g` with `|g| ≤ 1` and `spt g ⊆ V` for every open `V`. -/
theorem riesz_representation_radon {n m : ℕ} (L : C_c(𝔼 n, 𝔼 m) →ₗ[ℝ] ℝ)
    (hL : ∀ K : Set (𝔼 n), IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(𝔼 n, 𝔼 m),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : 𝔼 n → 𝔼 m) ⊆ K → L f ≤ C) :
    ∃ (μ : Measure (𝔼 n)) (σ : 𝔼 n → 𝔼 m),
      μ.Regular ∧ AEStronglyMeasurable σ μ ∧ (∀ᵐ x ∂μ, ‖σ x‖ = 1) ∧
      (∀ f : C_c(𝔼 n, 𝔼 m),
        Integrable (fun x => inner ℝ (f x) (σ x)) μ ∧
          L f = ∫ x, inner ℝ (f x) (σ x) ∂μ) ∧
      ∀ V : Set (𝔼 n), IsOpen V →
        μ V = ⨆ g : {g : C_c(𝔼 n, 𝔼 m) // (∀ x, ‖g x‖ ≤ 1) ∧ tsupport (g : 𝔼 n → 𝔼 m) ⊆ V},
          ENNReal.ofReal (L g) :=
  riesz_representation_radon_locallyCompact L hL

/-- **Uniqueness in the Riesz representation theorem.** If `(μ, σ)` and `(μ', σ')` both
represent `L` as in Theorem 1.38, with `μ, μ'` finite on compact sets and `|σ| = 1`
`μ`-a.e., `|σ'| = 1` `μ'`-a.e., then `μ = μ'` and `σ = σ'` `μ`-a.e. No local bound on `L` is
assumed: it follows from the representation. -/
theorem riesz_representation_unique {n m : ℕ} (L : C_c(𝔼 n, 𝔼 m) →ₗ[ℝ] ℝ)
    {μ μ' : Measure (𝔼 n)} {σ σ' : 𝔼 n → 𝔼 m}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts μ']
    (hσ : AEStronglyMeasurable σ μ) (hσ1 : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hL : ∀ f : C_c(𝔼 n, 𝔼 m), L f = ∫ x, inner ℝ (f x) (σ x) ∂μ)
    (hσ' : AEStronglyMeasurable σ' μ') (hσ1' : ∀ᵐ x ∂μ', ‖σ' x‖ = 1)
    (hL' : ∀ f : C_c(𝔼 n, 𝔼 m), L f = ∫ x, inner ℝ (f x) (σ' x) ∂μ') :
    μ = μ' ∧ σ =ᵐ[μ] σ' :=
  riesz_unique_general L hσ hσ1 hL hσ' hσ1' hL'

end AnalysisBase.FunctionalAnalysis
