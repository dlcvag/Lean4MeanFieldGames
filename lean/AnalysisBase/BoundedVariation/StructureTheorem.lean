/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.StructureDensity
import AnalysisBase.BoundedVariation.CompactExhaustion
import AnalysisBase.BoundedVariation.StructureMeasure
import AnalysisBase.BoundedVariation.StructureUnique

/-!
# The structure theorem for `BV_loc`

Evans–Gariepy, revised edition, Section 5.1, Definition 5.2, Theorem 5.1, printed pp. 194–197.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

/-- **`BV_loc` in the library's terms** (Evans–Gariepy, Definition 5.2(i), p. 194): `f` is
locally integrable in `U` and has finite supremum `sup ∫_V f div φ` on each open `V ⊂⊂ U` if
and only if `MemBV V f` for each open `V` with compact closure inside `U`. -/
theorem bvLoc_iff_memBV {d : ℕ} {U : Set (E d)} (hU : IsOpen U) (f : E d → ℝ) :
    (LocallyIntegrableOn f U volume ∧
      ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∃ C : ℝ, ∀ φ : UnitField d V, ∫ x in V, f x * div φ.val x ≤ C) ↔
    ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U → MemBV V f := by
  constructor
  · rintro ⟨hloc, hbd⟩ V hV hVc hVU
    refine ⟨(hloc.integrableOn_compact_subset hVU hVc).mono_set subset_closure, ?_⟩
    obtain ⟨C, hC⟩ := hbd V hV hVc hVU
    refine lt_of_le_of_lt (iSup_le fun φ => ENNReal.ofReal_le_ofReal (hC φ)) ?_
    exact ENNReal.ofReal_lt_top
  · intro h
    refine ⟨fun x hx => ?_, fun V hV hVc hVU => ?_⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
      have hr : (0 : ℝ) < ε / 2 := by positivity
      have hcl : closure (Metric.ball x (ε / 2)) ⊆ U :=
        (Metric.closure_ball_subset_closedBall).trans
          ((Metric.closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball)
      have hcc : IsCompact (closure (Metric.ball x (ε / 2))) :=
        (isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure
          Metric.closure_ball_subset_closedBall
      refine ⟨Metric.ball x (ε / 2), ?_, (h _ Metric.isOpen_ball hcc hcl).1⟩
      exact mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)
    · obtain ⟨-, hvar⟩ := h V hV hVc hVU
      refine ⟨(variation V f).toReal, fun φ => ?_⟩
      have : ENNReal.ofReal (∫ x in V, f x * div φ.val x) ≤ variation V f :=
        le_iSup (fun φ : UnitField d V => ENNReal.ofReal (∫ x in V, f x * div φ.val x)) φ
      exact (ENNReal.ofReal_le_iff_le_toReal hvar.ne).1 this

/-- **Structure theorem for `BV_loc` functions** (Evans–Gariepy, Theorem 5.1, p. 194, with
Remark (iii), p. 197). If `f ∈ BV_loc(U)` there are a Radon measure `μ` on `U` and a
`μ`-measurable `σ` with `|σ| = 1` `μ`-a.e. such that
`∫_U f div φ = -∫ φ · σ dμ` for all `φ ∈ C¹_c(U; ℝⁿ)`, and `μ V` is the variation of `f`
on `V` for every open `V ⊆ U`. The printed remark has `V ⊂⊂ U`; the supremum formula holds
for all open `V ⊆ U` (Definition 1.30 with the density of `C¹_c` in `C_c`). -/
theorem bvLoc_structure {d : ℕ} {U : Set (E d)} (hU : IsOpen U) {f : E d → ℝ}
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U → MemBV V f) :
    ∃ (μ : Measure (E d)) (σ : E d → E d),
      μ Uᶜ = 0 ∧ (∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤) ∧
      AEStronglyMeasurable σ μ ∧ (∀ᵐ x ∂μ, ‖σ x‖ = 1) ∧
      (∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        Integrable (fun x => inner ℝ (φ x) (σ x)) μ ∧
          (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ) ∧
      ∀ V : Set (E d), IsOpen V → V ⊆ U → μ V = variation V f :=
  exists_structure hU ((bvLoc_iff_memBV hU f).2 hf).1
    (fun V hV hVc hVU => (hf V hV hVc hVU).2)

/-- **Agreement with the library's finite BV derivative.** If `(μ, σ)` satisfies the
integration by parts formula of Theorem 5.1 on `U`, then on every open `V ⊆ U` with
`μ V < ∞` and `f` integrable on `V` (for instance `V` bounded with closure in `U`, when
`f ∈ BV_loc(U)`), the finite vector measure `σ μ` restricted to `V` is the `HasBVGradient`
of `f` on `V`, and its total variation is `μ V`. -/
theorem bvLoc_hasBVGradient {d : ℕ} {U : Set (E d)} {f : E d → ℝ}
    {μ : Measure (E d)} {σ : E d → E d}
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    {V : Set (E d)} (hV : IsOpen V) (hVU : V ⊆ U) (hμV : μ V < ⊤)
    (hfV : Integrable f (volume.restrict V)) :
    HasBVGradient V f ((μ.restrict V).withDensityᵥ σ) ∧
      ((μ.restrict V).withDensityᵥ σ).variation univ = μ V := by
  classical
  set ν : Measure (E d) := μ.restrict V with hν
  haveI : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact hμV⟩
  have hσν : ∀ᵐ x ∂ν, ‖σ x‖ = 1 := ae_restrict_of_ae hσ
  have hσmν : AEStronglyMeasurable σ ν := hσm.restrict
  have hσi : Integrable σ ν := Integrable.of_bound hσmν 1 (by
    filter_upwards [hσν] with x hx; exact hx.le)
  have hvar : (ν.withDensityᵥ σ).variation = ν := by
    rw [Measure.variation_withDensityᵥ hσi]
    have : (fun x => ‖σ x‖ₑ) =ᵐ[ν] fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [hσν] with x hx
      rw [← ofReal_norm, hx]; simp
    rw [withDensity_congr_ae this]
    simp
  have hνV : ν univ = μ V := by rw [hν, Measure.restrict_apply_univ]
  refine ⟨⟨hfV, ?_, ?_, fun φ => ?_⟩, ?_⟩
  · rw [hvar, hνV]; exact hμV
  · rw [hvar, hν, Measure.restrict_apply hV.measurableSet.compl]; simp
  · have hφc : Continuous φ.val := φ.regular.continuous
    refine ⟨?_, fun i => ?_⟩
    · change Integrable φ.val (ν.withDensityᵥ σ).variation
      rw [hvar]
      exact hφc.integrable_of_hasCompactSupport φ.compact
    · set Φ : E d → E d := fun x => φ.val x • EuclideanSpace.single i (1 : ℝ) with hΦ
      have hdc : Continuous (fun x => coordDeriv φ.val i x) :=
        (φ.regular.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hdk : HasCompactSupport (fun x => coordDeriv φ.val i x) :=
        φ.compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
      obtain ⟨Cd, hCd⟩ := hdc.bounded_above_of_compact_support hdk
      have hint : Integrable (fun x => f x * coordDeriv φ.val i x) (volume.restrict V) :=
        hfV.mul_bdd hdc.aestronglyMeasurable (Filter.Eventually.of_forall hCd)
      refine ⟨hint, ?_⟩
      have hΦd : ContDiff ℝ 1 Φ := φ.regular.smul contDiff_const
      have hΦk : HasCompactSupport Φ := φ.compact.smul_right
      have hΦs : tsupport Φ ⊆ V :=
        (tsupport_smul_subset_left φ.val (fun _ => EuclideanSpace.single i (1 : ℝ))).trans
          φ.inside
      have hdiv : ∀ x, div Φ x = coordDeriv φ.val i x := by
        intro x
        have e : ∀ j y, Φ y j = if j = i then φ.val y else 0 := by
          intro j y
          simp only [hΦ, PiLp.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Pi.single_apply]
        unfold div
        rw [Finset.sum_eq_single i]
        · have : (fun y => Φ y i) = φ.val := by funext y; rw [e]; simp
          rw [this]
        · intro j _ hj
          have : (fun y => Φ y j) = fun _ => (0 : ℝ) := by funext y; rw [e]; simp [hj]
          rw [this]; simp [coordDeriv]
        · simp
      have hoff : ∀ x, x ∉ V → coordDeriv φ.val i x = 0 := by
        intro x hx
        have hx' : x ∉ tsupport φ.val := fun h => hx (φ.inside h)
        have : fderiv ℝ φ.val x = 0 := by
          by_contra hne
          exact hx' (support_fderiv_subset ℝ hne)
        simp [coordDeriv, this]
      have h1 := hrep Φ hΦd hΦk (hΦs.trans hVU)
      have hL : (∫ x in U, f x * div Φ x) = ∫ x in V, f x * coordDeriv φ.val i x := by
        simp only [hdiv]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
              rw [hoff x (fun h => hx (hVU h)), mul_zero]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (fun x hx => by
              rw [hoff x hx, mul_zero])]
      have hR : (∫ x, inner ℝ (Φ x) (σ x) ∂μ) = ∫ x, φ.val x * σ x i ∂ν := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp [hΦ, inner_smul_left, EuclideanSpace.inner_single_left]
        · intro x hx
          have : φ.val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (φ.inside h))
          simp [hΦ, this]
      have hφb : ∃ C : ℝ, ∀ x, ‖φ.val x‖ ≤ C := hφc.bounded_above_of_compact_support φ.compact
      have hvec := integral_withDensityᵥ_vector ν σ hσi hvar.le φ.val hφc.measurable hφb
      have hcomp : (∫ x, φ.val x • σ x ∂ν) i = ∫ x, φ.val x * σ x i ∂ν := by
        have hi : Integrable (fun x => φ.val x • σ x) ν := by
          obtain ⟨C, hC⟩ := hφb
          exact hσi.bdd_smul C hφc.aestronglyMeasurable (Filter.Eventually.of_forall hC)
        have := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).integral_comp_comm hi
        simpa using this.symm
      rw [hvec, hcomp, ← hL, h1, hR]
  · rw [hvar, hνV]

/-- **Uniqueness in the structure theorem.** For a locally integrable `f`, two pairs
`(μ, σ)` and `(μ', σ')` as in Theorem 5.1 have `μ = μ'` and `σ = σ'` `μ`-a.e. (so the
variation measure `‖Df‖` and the polar density are determined by `f`). -/
theorem bvLoc_structure_unique {d : ℕ} {U : Set (E d)} (hU : IsOpen U) {f : E d → ℝ}
    (hf : LocallyIntegrableOn f U volume)
    {μ μ' : Measure (E d)} {σ σ' : E d → E d}
    (hμ : μ Uᶜ = 0) (hμK : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hμ' : μ' Uᶜ = 0) (hμK' : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ' K < ⊤)
    (hσm' : AEStronglyMeasurable σ' μ') (hσ' : ∀ᵐ x ∂μ', ‖σ' x‖ = 1)
    (hrep' : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ' x) ∂μ') :
    μ = μ' ∧ σ =ᵐ[μ] σ' :=
  structure_unique_core hU hμ hμK hσm hσ hrep hμ' hμK' hσm' hσ' hrep'

/-- **Lebesgue decomposition of `[Df]`** (Evans–Gariepy, "More notation", pp. 196–197, with
Theorem 1.31). Let `μ` be a Radon measure on the open set `U` and `σ` a `μ`-measurable function with
`|σ| = 1` `μ`-a.e. There are a Lebesgue-null Borel set `N` and `g ∈ L¹_loc(U; ℝⁿ)` such that
`μ` restricted to `Nᶜ` is absolutely continuous with respect to Lebesgue measure and
`∫_{A ∩ Nᶜ} σ dμ = ∫_A g dx` for every measurable `A` inside a compact subset of `U`. So
`σ μ = ℒⁿ g + σ (μ restricted to N)` is the decomposition into an absolutely continuous and a
singular vector measure, and `g` is the printed `Df`. -/
theorem bvLoc_lebesgue_decomposition {d : ℕ} {U : Set (E d)} (hU : IsOpen U)
    {μ : Measure (E d)} {σ : E d → E d} (hμ : μ Uᶜ = 0)
    (hμK : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1) :
    ∃ (g : E d → E d) (N : Set (E d)), MeasurableSet N ∧ volume N = 0 ∧
      LocallyIntegrableOn g U volume ∧ μ.restrict Nᶜ ≪ volume ∧
      ∀ K : Set (E d), IsCompact K → K ⊆ U → ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
        (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x := by
  classical
  haveI hsf : SigmaFinite μ :=
    ⟨⟨{ set := fun n => openExhaustion U n ∪ Uᶜ
        set_mem := fun _ => trivial
        finite := fun n => by
          refine lt_of_le_of_lt (measure_union_le _ _) ?_
          rw [hμ, add_zero]
          exact hμK _ (isCompact_openExhaustion U n) (openExhaustion_subset U n)
        spanning := by
          rw [← iUnion_union, iUnion_openExhaustion hU, union_compl_self] }⟩⟩
  obtain ⟨σ', hσ'm, hσσ'⟩ := hσm
  set ρ := μ.rnDeriv volume with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  obtain ⟨S, hSm, hS0, hSv⟩ := Measure.mutuallySingular_singularPart μ volume
  have hres : μ.restrict S = (volume.withDensity ρ).restrict S := by
    have h := congrArg (fun m : Measure (E d) => m.restrict S)
      (Measure.haveLebesgueDecomposition_add μ volume)
    simp only [Measure.restrict_add, Measure.restrict_eq_zero.2 hS0, zero_add] at h
    exact h
  have hT : MeasurableSet {x | 1 < ‖σ' x‖} :=
    measurableSet_lt measurable_const hσ'm.measurable.norm
  have hbig : ∀ᵐ x ∂(volume : Measure (E d)), 1 < ‖σ' x‖ → ρ x = 0 := by
    have hμT : μ {x | 1 < ‖σ' x‖} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hσ, hσσ'] with x h1 h2
      simp [← h2, h1]
    have h0 : ∫⁻ x in {x | 1 < ‖σ' x‖}, ρ x ∂volume = 0 :=
      le_antisymm ((Measure.setLIntegral_rnDeriv_le _).trans hμT.le) bot_le
    have := (lintegral_eq_zero_iff hρm).1 h0
    exact (ae_restrict_iff' hT).1 this
  set g : E d → E d := fun x => S.indicator (fun x => (ρ x).toReal • σ' x) x with hg
  have hgm : StronglyMeasurable g :=
    (hρm.ennreal_toReal.stronglyMeasurable.smul hσ'm).indicator hSm
  have hnorm : ∀ᵐ x ∂(volume : Measure (E d)), ‖g x‖ ≤ (ρ x).toReal := by
    filter_upwards [hbig] with x hx
    by_cases hxS : x ∈ S
    · simp only [hg, indicator_of_mem hxS, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases h1 : 1 < ‖σ' x‖
      · rw [hx h1]; simp
      · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (not_lt.1 h1)
    · simp [hg, indicator_of_notMem hxS]
  refine ⟨g, Sᶜ, hSm.compl, ?_, ?_, ?_, ?_⟩
  · exact hSv
  · refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 (fun K hKU hK => ?_)
    have hfin : ∫⁻ x in K, ρ x ∂volume ≠ ⊤ :=
      ((Measure.setLIntegral_rnDeriv_le K).trans_lt (hμK K hK hKU)).ne
    have hρi : IntegrableOn (fun x => (ρ x).toReal) K volume :=
      integrable_toReal_of_lintegral_ne_top hρm.aemeasurable hfin
    exact Integrable.mono' hρi hgm.aestronglyMeasurable (ae_restrict_of_ae hnorm)
  · rw [compl_compl, hres]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      (withDensity_absolutelyContinuous _ _)
  · intro K hK hKU A hA hAK
    rw [compl_compl]
    have hlt : ∀ᵐ x ∂(volume.restrict (A ∩ S)), ρ x < ⊤ :=
      ae_restrict_of_ae (Measure.rnDeriv_lt_top μ volume)
    have hmeas : μ.restrict (A ∩ S) = (volume.restrict (A ∩ S)).withDensity ρ := by
      rw [← Measure.restrict_restrict hA, hres, Measure.restrict_restrict hA,
        restrict_withDensity (hA.inter hSm)]
    calc ∫ x in A ∩ S, σ x ∂μ = ∫ x in A ∩ S, σ' x ∂μ :=
          integral_congr_ae (ae_restrict_of_ae hσσ')
      _ = ∫ x, σ' x ∂((volume.restrict (A ∩ S)).withDensity ρ) := by rw [← hmeas]
      _ = ∫ x in A ∩ S, (ρ x).toReal • σ' x ∂volume :=
          integral_withDensity_eq_integral_toReal_smul hρm hlt σ'
      _ = ∫ x in A, g x := by
          rw [hg, setIntegral_indicator hSm]

end AnalysisBase.BoundedVariation
