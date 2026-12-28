/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# An integrable representer for functionals on a finite-measure `Lᵖ` space

Evaluate a continuous linear functional on indicators, construct the resulting signed measure,
and apply Mathlib's Radon–Nikodym theorem. The resulting density represents the functional on
simple functions. Countable additivity follows directly from convergence of the net of finite
unions in `Lp`; no separate bounded-variation estimate is needed.

The construction refactors `LpSpaces/LpDualityRNConstruction.lean` to an arbitrary finite measure.

Source: `LpSpaces/LpSpaces/LpDualityRNConstruction.lean` (Diogo Gomes, Apache 2.0). This file is
modified from it (refactored to an arbitrary finite measure onto Mathlib). Source commit: `LpSpaces`
commit `6f5670a` (2026-04-26). See `NOTICE.md`.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology symmDiff

namespace AnalysisBase.Lp

/-- Evaluate the functional on a unit indicator, and assign zero to nonmeasurable sets. -/
private def setFunctional {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : Lp ℝ p μ →L[ℝ] ℝ) (A : Set α) : ℝ := by
  classical
  exact if hA : MeasurableSet A then
    φ (indicatorConstLp p hA (measure_ne_top μ A) (1 : ℝ)) else 0

private theorem setFunctional_measurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : Lp ℝ p μ →L[ℝ] ℝ) {A : Set α} (hA : MeasurableSet A) :
    setFunctional φ A = φ (indicatorConstLp p hA (measure_ne_top μ A) (1 : ℝ)) := by
  simp [setFunctional, hA]

private theorem indicator_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : ℕ → Set α) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) (s : Finset ℕ) :
    ∑ i ∈ s, indicatorConstLp (μ := μ) p (hA i) (measure_ne_top μ (A i)) (1 : ℝ) =
      indicatorConstLp p
        (MeasurableSet.biUnion s.countable_toSet fun i _ => hA i)
        (measure_ne_top μ _) (1 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    have hd : Disjoint (A a) (⋃ i ∈ s, A i) := by
      simp only [Set.disjoint_iUnion_right]
      intro i hi
      exact hAd (ne_of_mem_of_not_mem hi ha).symm
    convert!
      (indicatorConstLp_disjoint_union (p := p) (μ := μ) (hA a)
        (MeasurableSet.biUnion s.countable_toSet fun i _ => hA i)
        (measure_ne_top μ _) (measure_ne_top μ _) hd (1 : ℝ)).symm using 2
    ext x
    simp

private theorem indicator_hasSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (A : ℕ → Set α) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) :
    HasSum (fun i => indicatorConstLp (μ := μ) p (hA i)
      (measure_ne_top μ (A i)) (1 : ℝ))
      (indicatorConstLp p (MeasurableSet.iUnion hA) (measure_ne_top μ _) (1 : ℝ)) := by
  classical
  let U : Finset ℕ → Set α := fun s => ⋃ i ∈ s, A i
  have hU_meas (s : Finset ℕ) : MeasurableSet (U s) :=
    MeasurableSet.biUnion s.countable_toSet fun i _ => hA i
  have hU_mono : Monotone U := by
    intro s t hst x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i, hst hi, hxi⟩
  have hU_union : (⋃ s : Finset ℕ, U s) = ⋃ i, A i := by
    ext x
    simp only [U, mem_iUnion]
    constructor
    · rintro ⟨s, i, hi, hxi⟩
      exact ⟨i, hxi⟩
    · rintro ⟨i, hxi⟩
      exact ⟨{i}, i, Finset.mem_singleton_self i, hxi⟩
  have hU_sub (s : Finset ℕ) : U s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hxi⟩
  have hμU : Tendsto (fun s => μ (U s)) atTop (𝓝 (μ (⋃ i, A i))) := by
    simpa only [Function.comp_def, hU_union] using tendsto_measure_iUnion_atTop hU_mono
  have hdiff : Tendsto (fun s => μ (U s ∆ (⋃ i, A i))) atTop (𝓝 0) := by
    have heq (s : Finset ℕ) : μ (U s ∆ (⋃ i, A i)) = μ (⋃ i, A i) - μ (U s) := by
      rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr (hU_sub s), empty_union]
      exact measure_sdiff (hU_sub s) (hU_meas s).nullMeasurableSet (measure_ne_top μ _)
    simp_rw [heq]
    simpa only [tsub_self] using
      (ENNReal.Tendsto.sub
        (tendsto_const_nhds : Tendsto (fun _ : Finset ℕ => μ (⋃ i, A i))
          atTop (𝓝 (μ (⋃ i, A i)))) hμU (Or.inr (measure_ne_top μ _)))
  have hind := tendsto_indicatorConstLp_set (μ := μ) (p := p) (c := (1 : ℝ))
    (hs := MeasurableSet.iUnion hA) (hμs := measure_ne_top μ _)
    (ht := hU_meas) (hμt := fun _ => measure_ne_top μ _) hp_top hdiff
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s,
    indicatorConstLp (μ := μ) p (hA i) (measure_ne_top μ _) (1 : ℝ)) atTop _
  simpa only [indicator_finset_sum A hA hAd] using hind

/-- The signed measure obtained by evaluating the functional on unit indicators. -/
private def dualSignedMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (φ : Lp ℝ p μ →L[ℝ] ℝ) : SignedMeasure α where
  measureOf' := setFunctional φ
  empty' := by simp [setFunctional]
  not_measurable' A hA := by simp [setFunctional, hA]
  m_iUnion' A hA hAd := by
    simpa only [Function.comp_def, setFunctional_measurable φ (MeasurableSet.iUnion hA),
      setFunctional_measurable φ (hA _)] using
      (indicator_hasSum hp_top A hA hAd).map φ φ.continuous

private theorem dualSignedMeasure_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (φ : Lp ℝ p μ →L[ℝ] ℝ) : dualSignedMeasure hp_top φ ≪ᵥ μ.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk ?_
  intro A hA hμA
  rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA
  change setFunctional φ A = 0
  rw [setFunctional_measurable φ hA]
  have hind : indicatorConstLp (μ := μ) p hA (measure_ne_top μ _) (1 : ℝ) = 0 := by
    apply Lp.ext
    refine indicatorConstLp_coeFn.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ p μ).symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμA] with x hx
    exact Set.indicator_of_notMem hx _
  rw [hind, map_zero]

/-- A continuous real linear functional on a finite-measure `Lᵖ` space, for `1 ≤ p < ∞`,
has an integrable density representing it on all `Lp` simple functions. -/
theorem exists_integrable_representer_simple {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (φ : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : α → ℝ, Integrable g μ ∧ ∀ s : Lp.simpleFunc ℝ p μ,
      φ (s : Lp ℝ p μ) = ∫ x, (s : Lp ℝ p μ) x * g x ∂μ := by
  let ν := dualSignedMeasure hp_top φ
  let g := ν.rnDeriv μ
  have hg : Integrable g μ := SignedMeasure.integrable_rnDeriv ν μ
  have hν : μ.withDensityᵥ g = ν :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq ν μ (dualSignedMeasure_absolutelyContinuous hp_top φ)
  have hind {A : Set α} (hA : MeasurableSet A) :
      φ (indicatorConstLp (μ := μ) p hA (measure_ne_top μ _) (1 : ℝ)) = ∫ x in A, g x ∂μ := by
    rw [← withDensityᵥ_apply hg hA, hν]
    exact (setFunctional_measurable φ hA).symm
  refine ⟨g, hg, ?_⟩
  intro s
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  apply Lp.simpleFunc.induction hp_zero hp_top
    (P := fun s : Lp.simpleFunc ℝ p μ =>
      φ (s : Lp ℝ p μ) = ∫ x, (s : Lp ℝ p μ) x * g x ∂μ)
  · intro c A hA hμA
    rw [Lp.simpleFunc.coe_indicatorConst]
    have heq : indicatorConstLp (μ := μ) p hA hμA.ne c =
        c • indicatorConstLp p hA (measure_ne_top μ _) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := p) (hs := hA)
        (hμs := hμA.ne) (c := c),
        Lp.coeFn_smul (𝕜 := ℝ) c
          (indicatorConstLp (μ := μ) p hA (measure_ne_top μ _) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := p) (hs := hA)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hc hsmul hone
      rw [hc, hsmul, Pi.smul_apply, hone]
      by_cases hx : x ∈ A <;> simp [hx]
    rw [heq, map_smul, hind hA, smul_eq_mul, ← integral_const_mul, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (𝕜 := ℝ) c
      (indicatorConstLp (μ := μ) p hA (measure_ne_top μ _) (1 : ℝ)),
      indicatorConstLp_coeFn (μ := μ) (p := p) (hs := hA)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hsmul hone
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hone]
    by_cases hx : x ∈ A <;> simp [hx]
  · intro f₁ f₂ hf₁ hf₂ _ h₁ h₂
    change φ ((SimpleFunc.toLp f₁ hf₁ : Lp ℝ p μ) +
      (SimpleFunc.toLp f₂ hf₂ : Lp ℝ p μ)) = _
    rw [map_add, h₁, h₂]
    have hcoe₁ : ⇑(SimpleFunc.toLp f₁ hf₁ : Lp ℝ p μ) =ᵐ[μ] f₁ := by
      rw [Lp.simpleFunc.toLp_eq_toLp]
      exact hf₁.coeFn_toLp
    have hcoe₂ : ⇑(SimpleFunc.toLp f₂ hf₂ : Lp ℝ p μ) =ᵐ[μ] f₂ := by
      rw [Lp.simpleFunc.toLp_eq_toLp]
      exact hf₂.coeFn_toLp
    obtain ⟨C₁, hC₁⟩ := f₁.exists_forall_norm_le
    obtain ⟨C₂, hC₂⟩ := f₂.exists_forall_norm_le
    have hi₁ : Integrable (fun x => (SimpleFunc.toLp f₁ hf₁ : Lp ℝ p μ) x * g x) μ := by
      apply hg.bdd_mul (Lp.aestronglyMeasurable _) (c := C₁)
      filter_upwards [hcoe₁] with x hx
      rw [hx]
      exact hC₁ x
    have hi₂ : Integrable (fun x => (SimpleFunc.toLp f₂ hf₂ : Lp ℝ p μ) x * g x) μ := by
      apply hg.bdd_mul (Lp.aestronglyMeasurable _) (c := C₂)
      filter_upwards [hcoe₂] with x hx
      rw [hx]
      exact hC₂ x
    rw [← integral_add hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (SimpleFunc.toLp f₁ hf₁ : Lp ℝ p μ)
      (SimpleFunc.toLp f₂ hf₂ : Lp ℝ p μ)] with x hx
    change _ = ((SimpleFunc.toLp f₁ hf₁ : Lp ℝ p μ) +
      (SimpleFunc.toLp f₂ hf₂ : Lp ℝ p μ)) x * g x
    rw [hx, Pi.add_apply, add_mul]

end AnalysisBase.Lp
