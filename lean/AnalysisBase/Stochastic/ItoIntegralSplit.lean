/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.ItoClass

/-!
# Additivity and linearity of the Itô integral (Øksendal, Theorem 3.2.1 (i), (ii))

For a real Brownian motion `B` for a filtration `ℱ` and a process `f ∈ V(0, T)`, the Itô integral
of Øksendal, *Stochastic Differential Equations*, Definition 3.1.6, is additive over intervals,
`∫_S^T f dB = ∫_S^U f dB + ∫_U^T f dB` for `0 ≤ S < U < T` (Theorem 3.2.1 (i)), and linear,
`∫_S^T (c f + g) dB = c ∫_S^T f dB + ∫_S^T g dB` (Theorem 3.2.1 (ii)).

Both need the classes of `f` and `g` to lie in the closure of the elementary processes, the domain
of `itoIntegralCLM`: that is the density theorem (Øksendal's Steps 1–3). Here it is a hypothesis,
`hdense : ∀ a b, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b`, so these theorems do not wait for
it.

Linearity is then the linearity of `itoIntegralCLM`. For additivity, the restriction of a class in
`L²(dt ⊗ P)` on `[S, T] × Ω` to `[S, U] × Ω` and to `[U, T] × Ω` is a continuous linear map
(`restrictL2`). It maps `V(S, T)` into `V(S, U)` and `V(U, T)`, so, given density, it maps the
closure of the elementary processes on `[S, T]` into the closures on `[S, U]` and `[U, T]`. A
generator `e 1_{[a, b)}` on `[S, T]` splits at `U` into the generator `e' 1_{[a ∧ U, b ∧ U)}` on
`[S, U]`, with `e' = e` if `a ≤ U` and `e' = 0` otherwise, and the generator `e 1_{[a ∨ U, b ∨ U)}`
on `[U, T]`. These are the restrictions of the generator, up to the null set `{U} × Ω`, and their
integrals add up to `e (B_b - B_a)`. So the Itô integral on `[S, T]` and the sum of the integrals of
the two restrictions are continuous linear maps on the closure that agree on the elementary
processes, and hence everywhere.

## Main results

* `AnalysisBase.Stochastic.itoIntegralCLM_eq_add`: the Itô integral of a class in the closure of
  the elementary processes on `[S, T]` is the sum of the integrals of its restrictions to `[S, U]`
  and `[U, T]`.
* `AnalysisBase.Stochastic.itoIntegral_add_itoIntegral_of_dense`: additivity over intervals
  (Øksendal, Theorem 3.2.1 (i)), given the density of the elementary processes.
* `AnalysisBase.Stochastic.itoIntegral_const_mul_add_of_dense`: linearity (Øksendal,
  Theorem 3.2.1 (ii)), given the density of the elementary processes.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-! ### Restriction of `L²` classes to a smaller measure -/

section Restriction

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

/-- The class in `L²(ν)` of a class in `L²(μ)`, for `ν ≤ μ`: the restriction to the smaller
measure, a continuous linear map of norm at most `1`. -/
noncomputable def restrictL2 (h : ν ≤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ ((Lp.memLp X).mono_measure h).toLp X
      map_add' := fun X Y ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (X + Y)).mono_measure h).coeFn_toLp,
          ae_mono h (Lp.coeFn_add X Y),
          Lp.coeFn_add (((Lp.memLp X).mono_measure h).toLp X)
            (((Lp.memLp Y).mono_measure h).toLp Y),
          ((Lp.memLp X).mono_measure h).coeFn_toLp, ((Lp.memLp Y).mono_measure h).coeFn_toLp]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun c X ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (c • X)).mono_measure h).coeFn_toLp,
          ae_mono h (Lp.coeFn_smul c X),
          Lp.coeFn_smul c (((Lp.memLp X).mono_measure h).toLp X),
          ((Lp.memLp X).mono_measure h).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4] }
    1 fun X ↦ by
      change ‖((Lp.memLp X).mono_measure h).toLp X‖ ≤ 1 * ‖X‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top X) (eLpNorm_mono_measure _ h)

/-- The restriction of a class to a smaller measure is the same function almost everywhere. -/
lemma restrictL2_ae_eq (h : ν ≤ μ) (X : Lp ℝ 2 μ) : restrictL2 h X =ᵐ[ν] X :=
  ((Lp.memLp X).mono_measure h).coeFn_toLp

/-- The restriction of the class of a function is the class of the same function. -/
lemma restrictL2_toLp (h : ν ≤ μ) {f : α → ℝ} (hf : MemLp f 2 μ) (hf' : MemLp f 2 ν) :
    restrictL2 h (hf.toLp f) = hf'.toLp f := by
  refine Lp.ext ?_
  filter_upwards [restrictL2_ae_eq h (hf.toLp f), ae_mono h hf.coeFn_toLp, hf'.coeFn_toLp]
    with x h1 h2 h3
  rw [h1, h2, h3]

end Restriction

/-! ### Lebesgue measure on subintervals -/

/-- Lebesgue measure on `[S, T] ⊆ [S', T']` is the restriction of Lebesgue measure on
`[S', T']`. -/
lemma timeVolume_eq_restrict {S T S' T' : ℝ≥0} (hS : S' ≤ S) (hT : T ≤ T') :
    timeVolume S T = (timeVolume S' T').restrict (Set.Icc S T) := by
  rw [timeVolume, timeVolume, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.2 (Set.Icc_subset_Icc hS hT)]

/-- On `[S, T] × Ω ⊆ [S', T'] × Ω`, the product of Lebesgue measure and `P` is at most that on
`[S', T'] × Ω`. -/
lemma timeVolume_prod_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {S T S' T' : ℝ≥0} (hS : S' ≤ S) (hT : T ≤ T') :
    (timeVolume S T).prod P ≤ (timeVolume S' T').prod P := by
  have h : (timeVolume S T).prod P =
      ((timeVolume S' T').prod P).restrict (Set.Icc S T ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, ← timeVolume_eq_restrict hS hT]
  rw [h]
  exact Measure.restrict_le_self

/-- A point is null for Lebesgue measure on `[S, T]`. -/
lemma timeVolume_singleton (S T x : ℝ≥0) : timeVolume S T {x} = 0 := by
  rw [timeVolume, Measure.restrict_apply (measurableSet_singleton x),
    measurableEmbedding_coe_nnreal'.comap_apply]
  refine measure_mono_null (Set.image_mono Set.inter_subset_left) ?_
  rw [Set.image_singleton]
  exact Real.volume_singleton

/-- Almost every point of `[S, U] × Ω` has time `t < U`. -/
lemma ae_lt_of_timeVolume_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (S U : ℝ≥0) : ∀ᵐ z ∂((timeVolume S U).prod P), z.1 < U := by
  have h1 : ∀ᵐ t ∂(timeVolume S U), t ∈ Set.Icc S U := ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ t ∂(timeVolume S U), t ∉ ({U} : Set ℝ≥0) :=
    measure_eq_zero_iff_ae_notMem.1 (timeVolume_singleton S U U)
  have h3 : ∀ᵐ t ∂(timeVolume S U), t < U := by
    filter_upwards [h1, h2] with t ht1 ht2
    exact lt_of_le_of_ne ht1.2 ht2
  exact Measure.quasiMeasurePreserving_fst.ae h3

/-- Every point of `[U, T] × Ω`, up to a null set, has time `U ≤ t`. -/
lemma ae_le_of_timeVolume_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (U T : ℝ≥0) : ∀ᵐ z ∂((timeVolume U T).prod P), U ≤ z.1 :=
  Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦ ht.1 : ∀ᵐ t ∂(timeVolume U T), U ≤ t)

/-! ### Splitting a generator at an intermediate time -/

namespace ElementaryGen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0}

/-- The part on `[S, U]` of a generator `e 1_{[a, b)}` on `[S, T]`: the generator
`e' 1_{[a ∧ U, b ∧ U)}`, with `e' = e` if `a ≤ U` and `e' = 0` otherwise. -/
noncomputable def splitLeft (g : ElementaryGen ℱ S T) (U : ℝ≥0) (hSU : S ≤ U) :
    ElementaryGen ℱ S U where
  a := min g.a U
  b := min g.b U
  e := if g.a ≤ U then g.e else 0
  le_a := le_min g.le_a hSU
  a_le_b := min_le_min g.a_le_b le_rfl
  b_le := min_le_right _ _
  measurable_e := by
    split_ifs with h
    · rw [min_eq_left h]
      exact g.measurable_e
    · exact measurable_const
  bounded_e := by
    split_ifs
    · exact g.bounded_e
    · exact ⟨0, fun ω ↦ by simp⟩

/-- The part on `[U, T]` of a generator `e 1_{[a, b)}` on `[S, T]`: the generator
`e 1_{[a ∨ U, b ∨ U)}`. -/
noncomputable def splitRight (g : ElementaryGen ℱ S T) (U : ℝ≥0) (hUT : U ≤ T) :
    ElementaryGen ℱ U T where
  a := max g.a U
  b := max g.b U
  e := g.e
  le_a := le_max_right _ _
  a_le_b := max_le_max g.a_le_b le_rfl
  b_le := max_le g.b_le hUT
  measurable_e := g.measurable_e.mono (ℱ.mono (le_max_left _ _)) le_rfl
  bounded_e := g.bounded_e

/-- Before `U`, the part on `[S, U]` of a generator is the generator. -/
lemma splitLeft_process (g : ElementaryGen ℱ S T) {U : ℝ≥0} (hSU : S ≤ U) {t : ℝ≥0}
    (ht : t < U) (ω : Ω) : (g.splitLeft U hSU).process t ω = g.process t ω := by
  change (Set.Ico (min g.a U) (min g.b U)).indicator 1 t * (if g.a ≤ U then g.e else 0) ω =
    (Set.Ico g.a g.b).indicator 1 t * g.e ω
  by_cases h : g.a ≤ U
  · have hmem : t ∈ Set.Ico (min g.a U) (min g.b U) ↔ t ∈ Set.Ico g.a g.b := by
      rw [min_eq_left h, Set.mem_Ico, Set.mem_Ico, lt_min_iff]
      exact ⟨fun h' ↦ ⟨h'.1, h'.2.1⟩, fun h' ↦ ⟨h'.1, h'.2, ht⟩⟩
    rw [ite_eq_left h]
    simp only [Set.indicator_apply, hmem]
  · have h1 : t ∉ Set.Ico g.a g.b := fun hm ↦ h (hm.1.trans ht.le)
    rw [ite_eq_right h, Set.indicator_of_notMem h1, Pi.zero_apply, mul_zero, zero_mul]

/-- From `U` on, the part on `[U, T]` of a generator is the generator. -/
lemma splitRight_process (g : ElementaryGen ℱ S T) {U : ℝ≥0} (hUT : U ≤ T) {t : ℝ≥0}
    (ht : U ≤ t) (ω : Ω) : (g.splitRight U hUT).process t ω = g.process t ω := by
  change (Set.Ico (max g.a U) (max g.b U)).indicator 1 t * g.e ω =
    (Set.Ico g.a g.b).indicator 1 t * g.e ω
  have hmem : t ∈ Set.Ico (max g.a U) (max g.b U) ↔ t ∈ Set.Ico g.a g.b := by
    rw [Set.mem_Ico, Set.mem_Ico, max_le_iff, lt_max_iff]
    exact ⟨fun h' ↦ ⟨h'.1.1, h'.2.resolve_right (not_lt.2 ht)⟩,
      fun h' ↦ ⟨⟨h'.1, ht⟩, Or.inl h'.2⟩⟩
  simp only [Set.indicator_apply, hmem]

/-- The integrals of the two parts of a generator add up to its integral:
`e (B_b - B_a) = e' (B_{b ∧ U} - B_{a ∧ U}) + e (B_{b ∨ U} - B_{a ∨ U})`. -/
lemma integral_eq_add {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (g : ElementaryGen ℱ S T) {U : ℝ≥0} (hSU : S ≤ U) (hUT : U ≤ T) :
    g.integral B P = (g.splitLeft U hSU).integral B P + (g.splitRight U hUT).integral B P := by
  refine Lp.ext ?_
  filter_upwards [g.integral_ae_eq hB, (g.splitLeft U hSU).integral_ae_eq hB,
    (g.splitRight U hUT).integral_ae_eq hB,
    Lp.coeFn_add ((g.splitLeft U hSU).integral B P) ((g.splitRight U hUT).integral B P)]
    with ω h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  change g.e ω * (B g.b ω - B g.a ω) =
    (if g.a ≤ U then g.e else 0) ω * (B (min g.b U) ω - B (min g.a U) ω) +
      g.e ω * (B (max g.b U) ω - B (max g.a U) ω)
  by_cases h : g.a ≤ U
  · rw [ite_eq_left h, min_eq_left h, max_eq_right h]
    rcases le_total g.b U with hb | hb
    · rw [min_eq_left hb, max_eq_right hb]
      ring
    · rw [min_eq_right hb, max_eq_left hb]
      ring
  · have h' : U ≤ g.a := (not_le.1 h).le
    rw [ite_eq_right h, max_eq_left h', max_eq_left (h'.trans g.a_le_b), Pi.zero_apply, zero_mul,
      zero_add]

/-- The restriction to `[S, U] × Ω` of the class of a generator on `[S, T]` is the class of its
part on `[S, U]`. -/
lemma restrictL2_toLp_splitLeft {P : Measure Ω} [IsFiniteMeasure P] (g : ElementaryGen ℱ S T)
    {U : ℝ≥0} (hSU : S ≤ U) (hUT : U ≤ T) :
    restrictL2 (timeVolume_prod_le le_rfl hUT) (g.toLp P) = (g.splitLeft U hSU).toLp P := by
  refine Lp.ext ?_
  filter_upwards [restrictL2_ae_eq (timeVolume_prod_le le_rfl hUT) (g.toLp P),
    ae_mono (timeVolume_prod_le le_rfl hUT) (g.toLp_ae_eq P), (g.splitLeft U hSU).toLp_ae_eq P,
    ae_lt_of_timeVolume_prod S U] with z h1 h2 h3 h4
  rw [h1, h2, h3]
  exact (g.splitLeft_process hSU h4 z.2).symm

/-- The restriction to `[U, T] × Ω` of the class of a generator on `[S, T]` is the class of its
part on `[U, T]`. -/
lemma restrictL2_toLp_splitRight {P : Measure Ω} [IsFiniteMeasure P] (g : ElementaryGen ℱ S T)
    {U : ℝ≥0} (hSU : S ≤ U) (hUT : U ≤ T) :
    restrictL2 (timeVolume_prod_le hSU le_rfl) (g.toLp P) = (g.splitRight U hUT).toLp P := by
  refine Lp.ext ?_
  filter_upwards [restrictL2_ae_eq (timeVolume_prod_le hSU le_rfl) (g.toLp P),
    ae_mono (timeVolume_prod_le hSU le_rfl) (g.toLp_ae_eq P), (g.splitRight U hUT).toLp_ae_eq P,
    ae_le_of_timeVolume_prod U T] with z h1 h2 h3 h4
  rw [h1, h2, h3]
  exact (g.splitRight_process hUT h4 z.2).symm

end ElementaryGen

/-! ### The integral on `[S, T]` is the sum of the integrals on `[S, U]` and `[U, T]` -/

section Split

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- Given density, the restriction to `[S, T] × Ω` of a class in the closure of the elementary
processes on `[S', T']` lies in the closure of the elementary processes on `[S, T]`. -/
lemma restrictL2_mem_elementaryClosure [SFinite P]
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b) {S T S' T' : ℝ≥0}
    (hS : S' ≤ S) (hT : T ≤ T') {X : Lp ℝ 2 ((timeVolume S' T').prod P)}
    (hX : X ∈ elementaryClosure ℱ P S' T') :
    restrictL2 (timeVolume_prod_le hS hT) X ∈ elementaryClosure ℱ P S T := by
  obtain ⟨f, hfm, hfa, hXf⟩ := mem_itoClass.1 (elementaryClosure_le_itoClass ℱ P S' T' hX)
  exact hdense S T (mem_itoClass.2 ⟨f, hfm, hfa,
    (restrictL2_ae_eq _ X).trans (ae_mono (timeVolume_prod_le hS hT) hXf)⟩)

/-- Given density, the Itô integral on `[S, T]` of the restriction to `[S, T] × Ω` of a class in
the closure of the elementary processes on `[S', T']`: a continuous linear map. -/
noncomputable def itoIntegralRestrict (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [SFinite P] (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b)
    {S T S' T' : ℝ≥0} (hS : S' ≤ S) (hT : T ≤ T') :
    elementaryClosure ℱ P S' T' →L[ℝ] Lp ℝ 2 P :=
  (itoIntegralCLM B ℱ P S T).comp
    (((restrictL2 (timeVolume_prod_le hS hT)).comp
      (elementaryClosure ℱ P S' T').subtypeL).codRestrict
        (elementaryClosure ℱ P S T) fun X ↦ restrictL2_mem_elementaryClosure hdense hS hT X.2)

/-- `itoIntegralCLM` at a class equal to an elementary process is its elementary integral. -/
private lemma itoIntegralCLM_of_eq (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    {X : Lp ℝ 2 ((timeVolume S T).prod P)} (hX : X ∈ elementaryClosure ℱ P S T)
    {φ : ElementaryGen ℱ S T →₀ ℝ} (h : X = elementaryEmbedding ℱ P S T φ) :
    itoIntegralCLM B ℱ P S T ⟨X, hX⟩ = elementaryIntegral B ℱ P S T φ := by
  subst h
  exact itoIntegralCLM_elementaryEmbedding hB φ

/-- **The Itô integral on `[S, T]` splits at `U`**, given density: for a class `X` in the closure
of the elementary processes on `[S, T]` and `S ≤ U ≤ T`, the integral of `X` is the sum of the
integrals of its restrictions to `[S, U] × Ω` and `[U, T] × Ω`. -/
theorem itoIntegralCLM_eq_add [IsFiniteMeasure P] (hB : IsFilteredPreBrownianReal B ℱ P)
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b) {S U T : ℝ≥0}
    (hSU : S ≤ U) (hUT : U ≤ T) (X : elementaryClosure ℱ P S T) :
    itoIntegralCLM B ℱ P S T X =
      itoIntegralCLM B ℱ P S U ⟨restrictL2 (timeVolume_prod_le le_rfl hUT) X,
          restrictL2_mem_elementaryClosure hdense le_rfl hUT X.2⟩ +
        itoIntegralCLM B ℱ P U T ⟨restrictL2 (timeVolume_prod_le hSU le_rfl) X,
          restrictL2_mem_elementaryClosure hdense hSU le_rfl X.2⟩ := by
  have key : ⇑(itoIntegralCLM B ℱ P S T) =
      ⇑(itoIntegralRestrict B ℱ P hdense (le_refl S) hUT +
        itoIntegralRestrict B ℱ P hdense hSU (le_refl T)) := by
    refine (denseRange_elementaryEmbedding_codRestrict ℱ P S T).equalizer
      (itoIntegralCLM B ℱ P S T).continuous (ContinuousLinearMap.continuous _) ?_
    funext φ
    simp only [Function.comp_apply]
    induction φ using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add φ ψ hφ hψ => simp only [map_add, hφ, hψ]
    | single g c =>
      have hE : elementaryEmbedding ℱ P S T (Finsupp.single g c) = c • g.toLp P := by
        rw [elementaryEmbedding, Finsupp.linearCombination_single]
      have h1 : restrictL2 (timeVolume_prod_le le_rfl hUT)
          (elementaryEmbedding ℱ P S T (Finsupp.single g c)) =
          elementaryEmbedding ℱ P S U (Finsupp.single (g.splitLeft U hSU) c) := by
        rw [hE, map_smul, g.restrictL2_toLp_splitLeft hSU hUT, elementaryEmbedding,
          Finsupp.linearCombination_single]
      have h2 : restrictL2 (timeVolume_prod_le hSU le_rfl)
          (elementaryEmbedding ℱ P S T (Finsupp.single g c)) =
          elementaryEmbedding ℱ P U T (Finsupp.single (g.splitRight U hUT) c) := by
        rw [hE, map_smul, g.restrictL2_toLp_splitRight hSU hUT, elementaryEmbedding,
          Finsupp.linearCombination_single]
      have hsplit : elementaryIntegral B ℱ P S T (Finsupp.single g c) =
          elementaryIntegral B ℱ P S U (Finsupp.single (g.splitLeft U hSU) c) +
            elementaryIntegral B ℱ P U T (Finsupp.single (g.splitRight U hUT) c) := by
        simp only [elementaryIntegral, Finsupp.linearCombination_single]
        rw [g.integral_eq_add hB hSU hUT, smul_add]
      exact (itoIntegralCLM_elementaryEmbedding hB _).trans (hsplit.trans
        (congrArg₂ (· + ·) (itoIntegralCLM_of_eq hB _ h1).symm (itoIntegralCLM_of_eq hB _ h2).symm))
  exact congrFun key X

end Split

/-- With density, the Itô integral of `f ∈ V(S, T)` is `itoIntegralCLM` at its class. -/
private lemma itoIntegral_eq_of_dense {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b) {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (h : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    itoIntegral B ℱ P S T f = itoIntegralCLM B ℱ P S T
      ⟨h.toLp _, hdense S T (mem_itoClass.2 ⟨f, hfm, hfa, h.coeFn_toLp⟩)⟩ := by
  rw [itoIntegral, dite_eq_left h,
    dite_eq_left (hdense S T (mem_itoClass.2 ⟨f, hfm, hfa, h.coeFn_toLp⟩))]

/-- **Additivity over intervals** (Øksendal, Theorem 3.2.1 (i)), given the density of the
elementary processes in `V(a, b)` for all `a, b`: for `f ∈ V(0, T)` and `0 ≤ S < U < T`,
`∫_S^T f dB = ∫_S^U f dB + ∫_U^T f dB` for almost all `ω`. -/
theorem itoIntegral_add_itoIntegral_of_dense {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P)
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b)
    {S U T : ℝ≥0} (hSU : S < U) (hUT : U < T) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    itoIntegral B ℱ P S T f = itoIntegral B ℱ P S U f + itoIntegral B ℱ P U T f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hST : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P) :=
    hf.mono_measure (timeVolume_prod_le zero_le le_rfl)
  have hSU' : MemLp (Function.uncurry f) 2 ((timeVolume S U).prod P) :=
    hST.mono_measure (timeVolume_prod_le le_rfl hUT.le)
  have hUT' : MemLp (Function.uncurry f) 2 ((timeVolume U T).prod P) :=
    hST.mono_measure (timeVolume_prod_le hSU.le le_rfl)
  rw [itoIntegral_eq_of_dense hdense hfm hfa hST, itoIntegral_eq_of_dense hdense hfm hfa hSU',
    itoIntegral_eq_of_dense hdense hfm hfa hUT', itoIntegralCLM_eq_add hB hdense hSU.le hUT.le]
  congr 1
  · congr 1
    exact Subtype.ext (restrictL2_toLp _ hST hSU')
  · congr 1
    exact Subtype.ext (restrictL2_toLp _ hST hUT')

/-- **Linearity** (Øksendal, Theorem 3.2.1 (ii)), given the density of the elementary processes in
`V(a, b)` for all `a, b`: for `f, g ∈ V(0, T)` and a constant `c`,
`∫_S^T (c f + g) dB = c ∫_S^T f dB + ∫_S^T g dB` for almost all `ω`. -/
theorem itoIntegral_const_mul_add_of_dense {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P)
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b)
    {S T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P))
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : MemLp (Function.uncurry g) 2 ((timeVolume 0 T).prod P)) (c : ℝ) :
    itoIntegral B ℱ P S T (fun t ω ↦ c * f t ω + g t ω) =
      c • itoIntegral B ℱ P S T f + itoIntegral B ℱ P S T g := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hle : (timeVolume S T).prod P ≤ (timeVolume 0 T).prod P :=
    timeVolume_prod_le zero_le le_rfl
  have hf' := hf.mono_measure hle
  have hg' := hg.mono_measure hle
  have hfg' : MemLp (Function.uncurry fun t ω ↦ c * f t ω + g t ω) 2 ((timeVolume S T).prod P) :=
    (hf'.const_mul c).add hg'
  have hfgm : Measurable (Function.uncurry fun t ω ↦ c * f t ω + g t ω) :=
    (hfm.const_mul c).add hgm
  have hfga : Adapted ℱ fun t ω ↦ c * f t ω + g t ω := fun t ↦ ((hfa t).const_mul c).add (hga t)
  rw [itoIntegral_eq_of_dense hdense hfgm hfga hfg', itoIntegral_eq_of_dense hdense hfm hfa hf',
    itoIntegral_eq_of_dense hdense hgm hga hg', ← map_smul, ← map_add]
  refine congrArg (itoIntegralCLM B ℱ P S T) (Subtype.ext ?_)
  rw [Submodule.coe_add, Submodule.coe_smul]
  refine Lp.ext ?_
  filter_upwards [hfg'.coeFn_toLp, Lp.coeFn_add (c • hf'.toLp _) (hg'.toLp _),
    Lp.coeFn_smul c (hf'.toLp _), hf'.coeFn_toLp, hg'.coeFn_toLp] with z h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
  rfl

end AnalysisBase.Stochastic
