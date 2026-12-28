/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.GaussianLimit

/-! # Gaussian subspaces of `L²(P)`

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.3, where the state and the
observations of the linear filtering problem are shown to lie in the closed linear span, in
`L²(P)`, of random variables that are jointly normal.

Three general facts are proved here. If every element of a linear subspace `K` of `L²(P)` is a
Gaussian random variable, so is every element of its closure: the set of Gaussian elements of
`L²(P)` is closed, by Theorem A.7 (`hasGaussianLaw_of_tendsto_lintegral_sq_real`), since
convergence in `L²(P)` is convergence of `∫⁻ ‖Y_k - Y‖ₑ²` to `0`. A random variable in a normed
space is Gaussian as soon as its images under all continuous linear functionals are, which is the
Cramér–Wold device for Mathlib's `HasGaussianLaw`, obtained from `isGaussian_of_isGaussian_map`.
Finally, `L²(P)` is a Hilbert space, so the closure of the span of a set `S` is `(span S)ᗮᗮ`, and
`Y` lies in it if and only if `∫ ξ Y dP = 0` for every `ξ` with `∫ ξ W dP = 0` for all `W ∈ S`.

## Main results

* `AnalysisBase.Stochastic.hasGaussianLaw_of_mem_topologicalClosure`: every element of the closure
  in `L²(P)` of a subspace of Gaussian random variables is Gaussian.
* `AnalysisBase.Stochastic.hasGaussianLaw_of_forall_continuousLinearMap`: a random vector whose
  images under all continuous linear functionals are Gaussian is Gaussian.
* `AnalysisBase.Stochastic.mem_topologicalClosure_span_iff`: the orthogonality criterion for
  membership in the closed linear span of a set in `L²(P)`. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace AnalysisBase.Stochastic

/-- If `f_k → f` in `L²`, then `∫⁻ ‖f_k - f‖ₑ² → 0`. -/
private lemma tendsto_lintegral_sq_of_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ℕ → Lp ℝ 2 P} {Y' : Lp ℝ 2 P} (h : Tendsto Y atTop (𝓝 Y')) :
    Tendsto (fun k ↦ ∫⁻ ω, ‖Y k ω - Y' ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
  have heq : ∀ k, ∫⁻ ω, ‖Y k ω - Y' ω‖ₑ ^ 2 ∂P = eLpNorm (⇑(Y k) - ⇑Y') 2 P ^ 2 := by
    intro k
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := ⇑(Y k) - ⇑Y') (p := 2) two_ne_zero
      ((Lp.aestronglyMeasurable (Y k)).sub (Lp.aestronglyMeasurable Y'))
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, Pi.sub_apply] at this
    exact this.symm
  have hc := ((ENNReal.continuous_pow 2).tendsto 0).comp h
  simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hc
  exact hc.congr fun k ↦ (heq k).symm

/-- **The closure of a Gaussian subspace of `L²(P)` is Gaussian**: if every element of a linear
subspace `K` of `L²(P)` is a Gaussian random variable, so is every element of the closure of `K`
in `L²(P)` (Øksendal, Theorem A.7). -/
theorem hasGaussianLaw_of_mem_topologicalClosure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Submodule ℝ (Lp ℝ 2 P)}
    (hK : ∀ Y ∈ K, HasGaussianLaw (Y : Ω → ℝ) P) {Y : Lp ℝ 2 P}
    (hY : Y ∈ K.topologicalClosure) :
    HasGaussianLaw (Y : Ω → ℝ) P := by
  have hT : IsClosed {Y : Lp ℝ 2 P | HasGaussianLaw (Y : Ω → ℝ) P} :=
    IsSeqClosed.isClosed fun Y Y' hY hlim ↦ hasGaussianLaw_of_tendsto_lintegral_sq_real
      (l := atTop) hY (Lp.stronglyMeasurable Y').measurable.aemeasurable
      (tendsto_lintegral_sq_of_tendsto hlim)
  have := closure_minimal (s := (K : Set (Lp ℝ 2 P))) (fun Y hY ↦ hK Y hY) hT
  rw [← Submodule.topologicalClosure_coe] at this
  exact this hY

/-- **Cramér–Wold device for Gaussian laws**: a random variable `Y` with values in a real
topological vector space is Gaussian if `L ∘ Y` is a real Gaussian random variable for every
continuous linear functional `L`. -/
theorem hasGaussianLaw_of_forall_continuousLinearMap {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Y : Ω → E} (hY : AEMeasurable Y P)
    (h : ∀ L : E →L[ℝ] ℝ, HasGaussianLaw (fun ω ↦ L (Y ω)) P) :
    HasGaussianLaw Y P := by
  refine ⟨hY, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hY]
  exact (h L).isGaussian_map

/-- The inner product of `L²(P)` as the integral of a product. -/
private lemma inner_eq_integral_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (f g : Lp ℝ 2 P) : inner ℝ f g = ∫ ω, f ω * g ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply]

/-- `ξ` is orthogonal to the span of `S` if and only if it is orthogonal to every element of
`S`. -/
private lemma mem_orthogonal_span_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : Set (Lp ℝ 2 P)} {ξ : Lp ℝ 2 P} :
    ξ ∈ (Submodule.span ℝ S)ᗮ ↔ ∀ W ∈ S, inner ℝ ξ W = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h W hW ↦ h W (Submodule.subset_span hW), fun h u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem W hW => exact h W hW
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- **The closed linear span in `L²(P)`**: `Y` lies in the closure in `L²(P)` of the span of a set
`S` if and only if `∫ ξ Y dP = 0` for every `ξ ∈ L²(P)` such that `∫ ξ W dP = 0` for all
`W ∈ S`. -/
theorem mem_topologicalClosure_span_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : Set (Lp ℝ 2 P)} {Y : Lp ℝ 2 P} :
    Y ∈ (Submodule.span ℝ S).topologicalClosure ↔
      ∀ ξ : Lp ℝ 2 P, (∀ W ∈ S, ∫ ω, ξ ω * W ω ∂P = 0) → ∫ ω, ξ ω * Y ω ∂P = 0 := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  simp only [mem_orthogonal_span_iff, inner_eq_integral_mul]

end AnalysisBase.Stochastic
