/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.ItoDensity
import AnalysisBase.Stochastic.ItoIntegralSplit

/-!
# Properties of the Itô integral (Øksendal, Theorem 3.2.1)

For a real Brownian motion `B` for a filtration `ℱ` (Øksendal, *Stochastic Differential
Equations*, Section 3.2), the Itô integral `∫_S^T f dB` of Definition 3.1.6 is additive over
intervals (Theorem 3.2.1 (i)) and linear (Theorem 3.2.1 (ii)), has mean zero (Theorem 3.2.1 (iii))
and has an `ℱ_T`-measurable version (Theorem 3.2.1 (iv)).

Parts (i) and (ii) are those of `AnalysisBase.Stochastic.ItoIntegralSplit`, which assume that
`V(S, T)` lies in the closure of the elementary processes, with the density theorem
`elementaryClosure_eq_itoClass` of `AnalysisBase.Stochastic.ItoDensity`.

Both properties hold for the integral of an elementary process: `E[e (B_b - B_a)] = 0` for an
`ℱ_a`-measurable bounded `e`, since the increment is independent of `ℱ_a` and has mean zero, and
`e (B_b - B_a)` is `ℱ_T`-measurable when `b ≤ T`. Both define closed sets of `L²(P)`: the integral
of a class is its inner product with the constant `1`, and the classes with an `ℱ_T`-measurable
version form a closed set (Mathlib's `isClosed_aestronglyMeasurable`). So they pass to the closure
of the elementary processes, the domain of the Itô integral. Off that closure the integral is `0`,
which has both properties, so these two parts need no density theorem.

## Main results

* `AnalysisBase.Stochastic.itoIntegral_add_itoIntegral`: additivity over intervals (Øksendal,
  Theorem 3.2.1 (i)).
* `AnalysisBase.Stochastic.itoIntegral_const_mul_add`: linearity (Øksendal, Theorem 3.2.1 (ii)).
* `AnalysisBase.Stochastic.integral_elementaryIntegral`: the integral of an elementary process has
  mean zero.
* `AnalysisBase.Stochastic.integral_itoIntegral`: the Itô integral has mean zero (Øksendal,
  Theorem 3.2.1 (iii)).
* `AnalysisBase.Stochastic.aestronglyMeasurable_itoIntegral`: the Itô integral on `[S, T]` has an
  `ℱ_T`-measurable version (Øksendal, Theorem 3.2.1 (iv)).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace AnalysisBase.Stochastic

/-- On a finite measure, the integral of a class of `L²` is its inner product with the constant
`1`, so it depends continuously on the class. -/
theorem continuous_integral_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] : Continuous fun X : Lp ℝ 2 P ↦ ∫ ω, X ω ∂P := by
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have heq : (fun X : Lp ℝ 2 P ↦ ∫ ω, X ω ∂P) = fun X ↦ ⟪h1.toLp _, X⟫ := by
    funext X
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp] with ω hω
    rw [hω]
    simp
  rw [heq]
  exact continuous_const.inner continuous_id

section Elementary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {S T : ℝ≥0}

/-- **The integral of an elementary process has mean zero** (Øksendal, proof of Theorem 3.2.1
(iii)): `E[∑ c e (B_b - B_a)] = 0`. -/
theorem integral_elementaryIntegral (hB : IsFilteredPreBrownianReal B ℱ P)
    (φ : ElementaryGen ℱ S T →₀ ℝ) : ∫ ω, elementaryIntegral B ℱ P S T φ ω ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [integral_congr_ae (elementaryIntegral_ae_eq hB φ)]
  unfold Finsupp.sum
  rw [integral_finsetSum _ fun g _ ↦ ((g.memLp_integrand hB).integrable one_le_two).const_mul _]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [integral_const_mul, hB.integral_mul_inc g.a_le_b g.measurable_e, mul_zero]

/-- The integrand `e (B_b - B_a)` of a generator on `[S, T]` is `ℱ_T`-measurable. -/
theorem ElementaryGen.measurable_integrand_filtration (hB : IsFilteredPreBrownianReal B ℱ P)
    (g : ElementaryGen ℱ S T) : Measurable[ℱ T] fun ω ↦ g.e ω * (B g.b ω - B g.a ω) := by
  have haT : g.a ≤ T := g.a_le_b.trans g.b_le
  have he : Measurable[ℱ T] g.e := g.measurable_e.mono (ℱ.mono haT) le_rfl
  have hb : Measurable[ℱ T] (B g.b) := (hB.adapted g.b).mono (ℱ.mono g.b_le) le_rfl
  have ha : Measurable[ℱ T] (B g.a) := (hB.adapted g.a).mono (ℱ.mono haT) le_rfl
  exact he.mul (hb.sub ha)

/-- **The integral of an elementary process on `[S, T]` is `ℱ_T`-measurable** (Øksendal, proof of
Theorem 3.2.1 (iv)): it has the `ℱ_T`-measurable version `∑ c e (B_b - B_a)`. -/
theorem aestronglyMeasurable_elementaryIntegral (hB : IsFilteredPreBrownianReal B ℱ P)
    (φ : ElementaryGen ℱ S T →₀ ℝ) :
    AEStronglyMeasurable[ℱ T] (elementaryIntegral B ℱ P S T φ) P := by
  have hm : Measurable[ℱ T] fun ω ↦ φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω)) := by
    unfold Finsupp.sum
    exact Finset.measurable_sum _ fun g _ ↦
      (g.measurable_integrand_filtration hB).const_mul _
  exact hm.stronglyMeasurable.aestronglyMeasurable.congr (elementaryIntegral_ae_eq hB φ).symm

end Elementary

/-- **Additivity over intervals** (Øksendal, Theorem 3.2.1 (i)): for `f ∈ V(0, T)` and
`0 ≤ S < U < T`, `∫_S^T f dB = ∫_S^U f dB + ∫_U^T f dB` for almost all `ω`. -/
theorem itoIntegral_add_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S U T : ℝ≥0} (hSU : S < U) (hUT : U < T) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    itoIntegral B ℱ P S T f = itoIntegral B ℱ P S U f + itoIntegral B ℱ P U T f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact itoIntegral_add_itoIntegral_of_dense hB
    (fun a b ↦ (elementaryClosure_eq_itoClass ℱ P a b).ge) hSU hUT hfm hfa hf

/-- **Linearity** (Øksendal, Theorem 3.2.1 (ii)): for `f, g ∈ V(0, T)` and a constant `c`,
`∫_S^T (c f + g) dB = c ∫_S^T f dB + ∫_S^T g dB` for almost all `ω`. -/
theorem itoIntegral_const_mul_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P))
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : MemLp (Function.uncurry g) 2 ((timeVolume 0 T).prod P)) (c : ℝ) :
    itoIntegral B ℱ P S T (fun t ω ↦ c * f t ω + g t ω) =
      c • itoIntegral B ℱ P S T f + itoIntegral B ℱ P S T g := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact itoIntegral_const_mul_add_of_dense hB
    (fun a b ↦ (elementaryClosure_eq_itoClass ℱ P a b).ge) hfm hfa hf hgm hga hg c

-- The hypothesis `f ∈ V(0, T)` of the book is kept but not needed: off the closure of the
-- elementary processes the integral is `0`.
set_option linter.unusedVariables false in
/-- **The Itô integral has mean zero** (Øksendal, Theorem 3.2.1 (iii)): for `f ∈ V(0, T)`,
`E[∫_S^T f dB] = 0`. -/
theorem integral_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    ∫ ω, itoIntegral B ℱ P S T f ω ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have key : ∀ x : elementaryClosure ℱ P S T, ∫ ω, itoIntegralCLM B ℱ P S T x ω ∂P = 0 := by
    intro x
    refine DenseRange.induction_on (p := fun x ↦ ∫ ω, itoIntegralCLM B ℱ P S T x ω ∂P = 0)
      (denseRange_elementaryEmbedding_codRestrict ℱ P S T) x ?_ fun φ ↦ ?_
    · exact isClosed_eq ((continuous_integral_L2 P).comp (itoIntegralCLM B ℱ P S T).continuous)
        continuous_const
    · exact (congrArg (fun X : Lp ℝ 2 P ↦ ∫ ω, X ω ∂P = 0)
        (itoIntegralCLM_elementaryEmbedding hB φ)).mpr (integral_elementaryIntegral hB φ)
  unfold itoIntegral
  split_ifs
  · exact key _
  all_goals
    rw [integral_congr_ae (Lp.coeFn_zero _ _ _)]
    simp

-- The hypothesis `f ∈ V(0, T)` of the book is kept but not needed: off the closure of the
-- elementary processes the integral is `0`.
set_option linter.unusedVariables false in
/-- **The Itô integral is `ℱ_T`-measurable** (Øksendal, Theorem 3.2.1 (iv)): for `f ∈ V(0, T)`,
`∫_S^T f dB` has an `ℱ_T`-measurable version. -/
theorem aestronglyMeasurable_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    AEStronglyMeasurable[ℱ T] (itoIntegral B ℱ P S T f) P := by
  have key : ∀ x : elementaryClosure ℱ P S T,
      AEStronglyMeasurable[ℱ T] (itoIntegralCLM B ℱ P S T x) P := by
    intro x
    refine DenseRange.induction_on
      (p := fun x ↦ AEStronglyMeasurable[ℱ T] (itoIntegralCLM B ℱ P S T x) P)
      (denseRange_elementaryEmbedding_codRestrict ℱ P S T) x ?_ fun φ ↦ ?_
    · exact (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) (ℱ.le T)).preimage
        (itoIntegralCLM B ℱ P S T).continuous
    · exact (congrArg (fun X : Lp ℝ 2 P ↦ AEStronglyMeasurable[ℱ T] X P)
        (itoIntegralCLM_elementaryEmbedding hB φ)).mpr
        (aestronglyMeasurable_elementaryIntegral hB φ)
  unfold itoIntegral
  split_ifs
  · exact key _
  all_goals
    exact (stronglyMeasurable_const : StronglyMeasurable[ℱ T] fun _ : Ω ↦ (0 : ℝ))
      |>.aestronglyMeasurable.congr (Lp.coeFn_zero _ _ _).symm

end AnalysisBase.Stochastic
