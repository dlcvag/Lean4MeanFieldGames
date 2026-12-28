/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.LinearFilteringInnovationBasic
import AnalysisBase.Stochastic.LinearFilteringInnovationGronwall

/-! # The innovations span the observations (Øksendal, Lemma 6.2.5 (iii))

In the one-dimensional linear filtering problem, the innovation process
`N_t = Z_t - ∫_0^t G(s) X̂_s ds` (`innovation`) and the observations `Z` have the same closed
linear spans in `L²(P)`: `L(N, t) = L(Z, t)` for all `t ≥ 0`.

The inclusion `L(N, t) ⊆ L(Z, t)` is
`AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_le`. For the other,
the book uses Volterra integral equations. Here, the part `Y - P_{L(N, t)} Y` of an element `Y` of
`L(Z, t)` lies in `L(Z, t)` and is orthogonal to `1` and to every `N_s`, `s ≤ t`, so it is `0` by
Grönwall's inequality
(`AnalysisBase.Stochastic.IsLinearFilteringProblem.eq_zero_of_mem_of_orthogonal_innovation`).

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_eq`: Øksendal,
  Lemma 6.2.5 (iii). -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The inner product of `L²(P)` as the integral of a product. (The same as the private lemma of
`AnalysisBase.Stochastic.GaussianSpace`.) -/
private lemma inner_eq_integral_mul_sp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (f g : Lp ℝ 2 P) : inner ℝ f g = ∫ ω, f ω * g ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply]

/-- **The innovations span the observations** (Øksendal, Lemma 6.2.5 (iii)): in the
one-dimensional linear filtering problem, `L(N, t) = L(Z, t)` for all `t ≥ 0`: the closures in
`L²(P)` of the linear combinations of `1` and the `N_s`, `s ≤ t`, and of `1` and the `Z_s`,
`s ≤ t`, are equal. -/
theorem IsLinearFilteringProblem.linearClosedSpan_innovation_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    linearClosedSpan (innovation Z Xhat G) P t = linearClosedSpan Z P t := by
  have hle := h.linearClosedSpan_innovation_le hXhat t
  refine le_antisymm hle fun Y hY ↦ ?_
  set K := linearClosedSpan (innovation Z Xhat G) P t
  have hgen : ∀ W : Lp ℝ 2 P, ((W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
      ∃ s ≤ t, (W : Ω → ℝ) =ᵐ[P] innovation Z Xhat G s) → W ∈ K := fun W hW ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span hW)
  have hperp : Y - K.starProjection Y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal Y
  have hmem : Y - K.starProjection Y ∈ linearClosedSpan Z P t :=
    sub_mem hY (hle (K.starProjection_apply_mem Y))
  -- orthogonal to `1`
  have h1 : ∫ ω, (Y - K.starProjection Y : Lp ℝ 2 P) ω ∂P = 0 := by
    have hc : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
    have hone := hgen (hc.toLp _) (Or.inl hc.coeFn_toLp)
    have := Submodule.inner_right_of_mem_orthogonal hone hperp
    rw [inner_eq_integral_mul_sp] at this
    refine (integral_congr_ae ?_).trans this
    filter_upwards [hc.coeFn_toLp] with ω hω
    rw [hω, one_mul]
  -- orthogonal to every `N_s`, `s ≤ t`
  have hN : ∀ s ≤ t, ∫ ω, (Y - K.starProjection Y : Lp ℝ 2 P) ω * innovation Z Xhat G s ω ∂P =
      0 := by
    intro s hs
    have hNs := hgen ((h.memLp_innovation hXhat s).toLp (innovation Z Xhat G s))
      (Or.inr ⟨s, hs, MemLp.coeFn_toLp _⟩)
    have := Submodule.inner_left_of_mem_orthogonal hNs hperp
    rw [inner_eq_integral_mul_sp] at this
    refine (integral_congr_ae ?_).trans this
    filter_upwards [MemLp.coeFn_toLp (h.memLp_innovation hXhat s)] with ω hω
    rw [hω]
  have hzero := h.eq_zero_of_mem_of_orthogonal_innovation hXhat (h.memLp_uncurry_estimate hXhat)
    hmem h1 hN
  rw [sub_eq_zero] at hzero
  rw [hzero]
  exact K.starProjection_apply_mem Y

end AnalysisBase.Stochastic
