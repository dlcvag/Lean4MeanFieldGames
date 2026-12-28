/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.CollarStripLimit

/-!
# The collar surface measure of a `C²` domain

For a bounded `C²` domain `Ω` with collar `C2Collar Ω δ U`, the strip limit
`L φ = lim_{ε → 0⁺} ε⁻¹ ∫_{S_ε} φ dμ` (`stripLimit`) is a positive linear functional on `C_c(E, ℝ)`.
By the Riesz–Markov–Kakutani theorem it is integration against a (regular) measure, the
*collar surface measure* `collarSurfaceMeasure Ω μ`.

This is a Minkowski-type surface measure, defined without Hausdorff measure and without the area
formula.  Identifying it with Hausdorff measure `ℋ^{n-1}` on the frontier is a separate matter.

* `collarSurfaceMeasure`: the measure (`0` if `Ω` is not a bounded set with a `C²` collar).
* `integral_collarSurfaceMeasure`: `∫ φ dσ = L φ` for every continuous `φ`.
* `collarSurfaceMeasure_compl_frontier`: `σ (frontier Ω)ᶜ = 0`.
* `isFiniteMeasure_collarSurfaceMeasure`, `real_collarSurfaceMeasure_univ`:
  `σ` is finite and `σ(E) = L 1 = lim ε⁻¹ μ(S_ε)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff CompactlySupported

namespace AnalysisBase.Domains

set_option linter.unusedSectionVars false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- A smooth cutoff with values in `[0, 1]`, equal to `1` on a compact set `K`, with compact
support inside an open `V`. -/
theorem exists_cutoff_icc {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : E → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      (∀ x ∈ K, χ x = 1) ∧ ∀ x, 0 ≤ χ x := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hV hKV
  obtain ⟨χ, hχ, hrange, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_thickening hK.isClosed (self_subset_thickening hr K)
  have hts : tsupport χ ⊆ cthickening r K := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening _ _
  exact ⟨χ, hχ.continuous, hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hts,
    hts.trans hsub, fun x hx => (h1 x).1 hx, fun x => (hrange ⟨x, rfl⟩).1⟩

section Collar

variable [Nontrivial E] {δ : ℝ} {U : Set E} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The strip limit as a positive linear functional on `C_c(E, ℝ)`. -/
def stripFunctional (μ : Measure E) [μ.IsAddHaarMeasure] (h : C2Collar Ω δ U)
    (hbdd : Bornology.IsBounded Ω) : C_c(E, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => stripLimit Ω μ f
      map_add' := fun f g => stripLimit_add h hbdd f.continuous g.continuous
      map_smul' := fun c f => by
        change stripLimit Ω μ (fun x => c * f x) = c * stripLimit Ω μ f
        exact stripLimit_smul h hbdd c f.continuous }
    (fun f hf => stripLimit_nonneg h hbdd f.continuous fun x => hf x)

theorem stripFunctional_apply (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (f : C_c(E, ℝ)) : stripFunctional μ h hbdd f = stripLimit Ω μ f := rfl

open Classical in
/-- The **collar surface measure** of `Ω`: the Riesz–Markov–Kakutani measure of the strip limit
`φ ↦ lim_{ε → 0⁺} ε⁻¹ ∫_{S_ε} φ dμ`.  It is `0` unless `Ω` is a bounded set with a `C²` collar. -/
def collarSurfaceMeasure (Ω : Set E) (μ : Measure E) [μ.IsAddHaarMeasure] : Measure E :=
  if H : Bornology.IsBounded Ω ∧ ∃ (δ : ℝ) (U : Set E), C2Collar Ω δ U then
    RealRMK.rieszMeasure (stripFunctional μ H.2.choose_spec.choose_spec H.1)
  else 0

theorem collarSurfaceMeasure_eq (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    collarSurfaceMeasure Ω μ = RealRMK.rieszMeasure (stripFunctional μ h hbdd) := by
  have H : Bornology.IsBounded Ω ∧ ∃ (δ : ℝ) (U : Set E), C2Collar Ω δ U := ⟨hbdd, δ, U, h⟩
  rw [collarSurfaceMeasure, dif_pos H]
  congr 1

/-- **Representation.**  `∫ φ dσ = L φ` for `φ` continuous with compact support. -/
theorem integral_collarSurfaceMeasure_of_compactSupport (h : C2Collar Ω δ U)
    (hbdd : Bornology.IsBounded Ω) (f : C_c(E, ℝ)) :
    ∫ x, f x ∂(collarSurfaceMeasure Ω μ) = stripLimit Ω μ f := by
  rw [collarSurfaceMeasure_eq h hbdd, RealRMK.integral_rieszMeasure]
  rfl

/-- **Support on the boundary.**  `σ (frontier Ω)ᶜ = 0`. -/
theorem collarSurfaceMeasure_compl_frontier (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    collarSurfaceMeasure Ω μ (frontier Ω)ᶜ = 0 := by
  rw [collarSurfaceMeasure_eq h hbdd]
  set σ := RealRMK.rieszMeasure (stripFunctional μ h hbdd)
  have hV : IsOpen (frontier Ω)ᶜ := isClosed_frontier.isOpen_compl
  rw [(Measure.Regular.innerRegular (μ := σ)).measure_eq_iSup hV]
  refine le_antisymm (iSup₂_le fun K hKV => iSup_le fun hK => ?_) bot_le
  obtain ⟨χ, hχc, hχk, hχs, hχ1, hχ0⟩ := exists_cutoff_icc hK hV hKV
  let f : C_c(E, ℝ) := ⟨⟨χ, hχc⟩, hχk⟩
  have hf0 : stripLimit Ω μ f = 0 := by
    refine stripLimit_eq_zero_of_eqOn_frontier h hbdd hχc fun x hx => ?_
    by_contra hne
    exact (hχs (subset_tsupport _ hne)) hx
  have := RealRMK.rieszMeasure_le_of_eq_one (stripFunctional μ h hbdd) (f := f) hχ0 hK hχ1
  rw [stripFunctional_apply, hf0] at this
  simpa using this

/-- A continuous function agrees on `closure Ω` with a compactly supported one, and the strip
limits coincide. -/
theorem stripLimit_eq_of_eqOn_closure (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {φ ψ : E → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (hEq : ∀ x ∈ closure Ω, φ x = ψ x) :
    stripLimit Ω μ φ = stripLimit Ω μ ψ := by
  refine tendsto_nhds_unique (tendsto_stripLimit h hbdd hφ) ?_
  refine (tendsto_stripLimit (μ := μ) h hbdd hψ).congr' ?_
  filter_upwards with ε
  unfold stripAvg
  congr 1
  exact (setIntegral_congr_fun (isOpen_innerStrip Ω ε).measurableSet fun x hx =>
    (hEq x (subset_closure (innerStrip_subset h ε hx)))).symm

/-- `σ` is a finite measure. -/
theorem isFiniteMeasure_collarSurfaceMeasure (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    IsFiniteMeasure (collarSurfaceMeasure Ω μ) := by
  rw [collarSurfaceMeasure_eq h hbdd]
  set σ := RealRMK.rieszMeasure (stripFunctional μ h hbdd)
  refine ⟨?_⟩
  have h1 := collarSurfaceMeasure_compl_frontier (μ := μ) h hbdd
  rw [collarSurfaceMeasure_eq h hbdd] at h1
  have : σ univ ≤ σ (frontier Ω) + σ (frontier Ω)ᶜ := by
    calc σ univ = σ (frontier Ω ∪ (frontier Ω)ᶜ) := by rw [union_compl_self]
      _ ≤ _ := measure_union_le _ _
  rw [h1, add_zero] at this
  exact this.trans_lt h.isCompact_frontier.measure_lt_top

/-- **Representation for continuous functions.**  For every continuous `φ`,
`∫ φ dσ = L φ`. -/
theorem integral_collarSurfaceMeasure (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂(collarSurfaceMeasure Ω μ) = stripLimit Ω μ φ := by
  obtain ⟨φ', hφ'c, hφ'k, hφ'eq⟩ := exists_hasCompactSupport_eqOn hbdd hφ
  let f : C_c(E, ℝ) := ⟨⟨φ', hφ'c⟩, hφ'k⟩
  have h1 := integral_collarSurfaceMeasure_of_compactSupport (μ := μ) h hbdd f
  have h2 : ∀ᵐ x ∂(collarSurfaceMeasure Ω μ), x ∈ frontier Ω := by
    have := collarSurfaceMeasure_compl_frontier (μ := μ) h hbdd
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun x hx => by simpa using hx
  have h3 : ∫ x, φ x ∂(collarSurfaceMeasure Ω μ) = ∫ x, f x ∂(collarSurfaceMeasure Ω μ) := by
    refine integral_congr_ae (h2.mono fun x hx => ?_)
    exact (hφ'eq x (frontier_subset_closure hx)).symm
  rw [h3, h1]
  exact stripLimit_eq_of_eqOn_closure h hbdd hφ'c hφ hφ'eq

/-- **Total mass.**  `σ(E) = L 1 = lim_{ε → 0⁺} ε⁻¹ μ(S_ε)`. -/
theorem real_collarSurfaceMeasure_univ (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    (collarSurfaceMeasure Ω μ).real univ = stripLimit Ω μ (fun _ => 1) := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := μ) h hbdd
  have := integral_collarSurfaceMeasure (μ := μ) h hbdd (continuous_const (y := (1 : ℝ)))
  simpa using this

/-- The mass `ε⁻¹ μ(S_ε)` of the strips converges to the total mass of `σ`. -/
theorem tendsto_strip_measure (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    Tendsto (fun ε : ℝ => ε⁻¹ * μ.real (innerStrip Ω ε)) (𝓝[>] 0)
      (𝓝 ((collarSurfaceMeasure Ω μ).real univ)) := by
  rw [real_collarSurfaceMeasure_univ h hbdd]
  refine (tendsto_stripLimit (μ := μ) h hbdd (continuous_const (y := (1 : ℝ)))).congr' ?_
  filter_upwards with ε
  simp [stripAvg]

end Collar

end

end AnalysisBase.Domains
