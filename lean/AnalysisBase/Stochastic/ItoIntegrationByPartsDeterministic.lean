/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegrationByParts
import AnalysisBase.Stochastic.ItoFormulaPartition
import AnalysisBase.Stochastic.RefiningPartition

/-! # Integration by parts for a deterministic `C¹` integrand

Øksendal, *Stochastic Differential Equations*, Theorem 4.1.5, `∫_0^t f(s) dB_s = f(t) B_t -
∫_0^t B_s df_s`, is used in Example 5.1.3 with a deterministic `C¹` function `f`, for which the
Riemann–Stieltjes integral `∫_0^t B_s df_s` is the Lebesgue integral `∫_0^t B_s f'(s) ds`. This
file proves that form: the limit `L` of the Riemann–Stieltjes sums of Theorem 4.1.5
(`itoIntegralW_eq_mul_sub_riemannStieltjes`) is the limit of the sums
`∑_j B(τ_j) (f(τ_{j+1}) - f(τ_j)) = ∑_j B(τ_j) ∫_{τ_j}^{τ_{j+1}} f'(s) ds` along partitions whose
mesh tends to `0`, which is `∫_0^t B_s f'(s) ds` for continuous paths
(`tendsto_sum_mul_integral_timeVolume`).

## Main results

* `AnalysisBase.Stochastic.integral_timeVolume_eq_integral_Icc`: an integral against
  `timeVolume a b` is the integral over `[a, b] ⊆ ℝ`.
* `AnalysisBase.Stochastic.itoIntegralW_eq_mul_sub_integral_deriv`:
  `∫_0^t f(s) dB_s = f(t) B_t - ∫_0^t B_s f'(s) ds` almost surely. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **An integral against `timeVolume a b` is an integral over `[a, b]`**: for `g : ℝ → E`,
`∫ s, g s ∂(timeVolume a b) = ∫ x in [a, b], g x`. -/
theorem integral_timeVolume_eq_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ≥0) (g : ℝ → E) :
    ∫ s, g s ∂(timeVolume a b) = ∫ x in Set.Icc (a : ℝ) b, g x := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc (a : ℝ) b = Set.Icc a b := by
    ext s
    simp
  have hmap : (timeVolume a b).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Icc (a : ℝ) b) := by
    rw [timeVolume, ← hpre, ← he.restrict_map, he.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 (fun x (hx : x ∈ Set.Icc (a : ℝ) b) ↦
        Set.mem_Ici.2 (a.coe_nonneg.trans hx.1))]
  rw [← hmap, he.integral_map]

/-- **The fundamental theorem of calculus against `timeVolume`**: if `f` has derivative `f'`
everywhere and `f'` is continuous, then `f b - f a = ∫ s, f' s ∂(timeVolume a b)` for `a ≤ b`. -/
theorem sub_eq_integral_timeVolume_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {a b : ℝ≥0} (hab : a ≤ b) :
    f b - f a = ∫ s, f' s ∂(timeVolume a b) := by
  rw [integral_timeVolume_eq_integral_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hab),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
      (hf'.intervalIntegrable _ _)]

/-- A `C¹` function of time, restricted to `ℝ≥0`, has bounded variation on `[0, t]`. -/
private lemma boundedVariationOn_comp_coe {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (t : ℝ≥0) :
    BoundedVariationOn (fun s : ℝ≥0 ↦ f s) (Set.Icc 0 t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'.continuousOn : ContinuousOn f' (Set.Icc (0 : ℝ) t))
  have hlip : LipschitzOnWith (Real.toNNReal C) f (Set.Icc (0 : ℝ) t) :=
    Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc 0 (t : ℝ))
      (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
        exact (hC x hx).trans (le_max_left _ _)
  have hid : BoundedVariationOn (fun x : ℝ ↦ x) (Set.Icc (0 : ℝ) t) := by
    have h := (monotone_id (α := ℝ)).monotoneOn (Set.Icc (0 : ℝ) t) |>.locallyBoundedVariationOn
    have h' := h 0 t ⟨le_rfl, t.coe_nonneg⟩ ⟨t.coe_nonneg, le_rfl⟩
    rwa [Set.inter_self] at h'
  have hfv : BoundedVariationOn f (Set.Icc (0 : ℝ) t) :=
    hlip.comp_boundedVariationOn (Set.mapsTo_id _) hid
  have hle := eVariationOn.comp_le_of_monotoneOn f (s := Set.Icc (0 : ℝ) t) ((↑) : ℝ≥0 → ℝ)
    (NNReal.coe_mono.monotoneOn (Set.Icc 0 t))
    (fun s (hs : s ∈ Set.Icc 0 t) ↦ ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.2 hs.2⟩)
  exact ne_top_of_le_ne_top hfv hle

/-- **Integration by parts for a deterministic `C¹` integrand** (Øksendal, Theorem 4.1.5, as used
in Example 5.1.3): let `B` be a real Brownian motion for `ℱ` with almost every path continuous,
and let `f` have a continuous derivative `f'`. Then
`∫_0^t f(s) dB_s = f(t) B_t - ∫_0^t B_s f'(s) ds` almost surely. -/
theorem itoIntegralW_eq_mul_sub_integral_deriv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun s ↦ B s ω)
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (t : ℝ≥0) :
    itoIntegralW B ℱ P 0 t (fun s _ ↦ f s) =ᵐ[P]
      fun ω ↦ f t * B t ω - ∫ s, B s ω * f' s ∂(timeVolume 0 t) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hfm : Measurable (Function.uncurry fun (s : ℝ≥0) (_ : Ω) ↦ f s) :=
    (hfc.measurable.comp measurable_coe_nnreal_real).comp measurable_fst
  have h := itoIntegralW_eq_mul_sub_riemannStieltjes hB hBc hfm (fun _ ↦ measurable_const)
    (t := t) (Eventually.of_forall fun _ ↦ (hfc.comp NNReal.continuous_coe).continuousOn)
    (Eventually.of_forall fun _ ↦ boundedVariationOn_comp_coe hf hf' t)
  obtain ⟨K, τ, hτ, hτ0, hτK, hmesh, -⟩ := exists_partitions_refining t ∅
  filter_upwards [h, hBc] with ω ⟨L, hL, hI⟩ hBω
  rw [hI]
  congr 1
  -- the left-point Riemann–Stieltjes sums converge to `L`
  have h1 := hL K τ τ hτ hτ0 hτK (fun N j _ ↦ ⟨le_rfl, hτ N (Nat.le_succ j)⟩) hmesh
  -- and they are the Riemann sums of `B` against `f'`, which converge to `∫ B f'`
  have hw : Integrable (fun s : ℝ≥0 ↦ f' s) (timeVolume 0 t) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf'.continuousOn : ContinuousOn f' (Set.Icc (0 : ℝ) t))
    refine Integrable.of_bound (C := C)
      (hf'.comp NNReal.continuous_coe).aestronglyMeasurable ?_
    rw [timeVolume, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun s hs ↦
      hC s ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs.2⟩
  have h2 := tendsto_sum_mul_integral_timeVolume hτ hτ0 hτK hmesh
    (hBω.continuousOn : ContinuousOn (fun s ↦ B s ω) (Set.Icc 0 t)) hw
  have hsum : ∀ N, ∑ j ∈ Finset.range (K N), B (τ N j) ω * (f (τ N (j + 1)) - f (τ N j)) =
      ∑ j ∈ Finset.range (K N),
        B (τ N j) ω * ∫ s, f' s ∂(timeVolume (τ N j) (τ N (j + 1))) := fun N ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [sub_eq_integral_timeVolume_of_hasDerivAt hf hf' (hτ N (Nat.le_succ j))]
  simp_rw [hsum] at h1
  exact tendsto_nhds_unique h1 h2

end AnalysisBase.Stochastic
