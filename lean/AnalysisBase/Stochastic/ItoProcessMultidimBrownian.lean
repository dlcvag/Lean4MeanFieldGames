/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim
import AnalysisBase.Stochastic.BrownianMotion
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIntegrationByParts
import AnalysisBase.Stochastic.ItoIntegralWLinear
import AnalysisBase.Stochastic.RefiningPartition

/-! # A Brownian motion is an `m`-dimensional Itô process

Øksendal, *Stochastic Differential Equations*, Section 4.2: an `m`-dimensional Brownian motion `B`
for the filtration `ℱ`, with almost every path continuous, is the `m`-dimensional Itô process
`dB = 0 dt + I dB`, with drift `0` and the identity matrix as diffusion. With
`exists_isFilteredPreBrownianMotion`, this shows that the hypotheses of the general Itô formula
(`isItoProcessMultidim_comp`) on `B` and on `X` can be met together, with `X = B`. The integral of
`1` against a real Brownian motion is computed by integration by parts
(`itoIntegralW_eq_mul_sub_riemannStieltjes`).

## Main results

* `AnalysisBase.Stochastic.itoIntegralW_one_ae`: `∫_0^t 1 dB = B_t` almost surely, for a real
  Brownian motion with almost every path continuous.
* `AnalysisBase.Stochastic.isItoProcessMultidim_self`: `B` is the Itô process with drift `0` and
  the identity matrix as diffusion. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The Itô integral of `1`**: for a real Brownian motion `B` for `ℱ` with almost every path
continuous, `∫_0^t 1 dB = B_t` almost surely. It follows from integration by parts (Øksendal,
Theorem 4.1.5) with `f = 1`, whose Riemann–Stieltjes integral `∫_0^t B df` is `0`. -/
theorem itoIntegralW_one_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBc : ∀ᵐ ω ∂P, Continuous fun s ↦ B s ω) (t : ℝ≥0) :
    itoIntegralW B ℱ P 0 t (fun _ _ ↦ 1) =ᵐ[P] B t := by
  have hbv : BoundedVariationOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Set.Icc 0 t) := by
    have hsub : ((fun _ : ℝ≥0 ↦ (1 : ℝ)) '' Set.Icc 0 t).Subsingleton := by
      rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩
      rfl
    unfold BoundedVariationOn
    rw [eVariationOn.constant_on hsub]
    exact ENNReal.zero_ne_top
  have h := itoIntegralW_eq_mul_sub_riemannStieltjes hB hBc (f := fun _ _ ↦ (1 : ℝ))
    measurable_const (fun _ ↦ measurable_const) (t := t)
    (Eventually.of_forall fun _ ↦ continuousOn_const) (Eventually.of_forall fun _ ↦ hbv)
  obtain ⟨K, τ, hτ, hτ0, hτK, hmesh, -⟩ := exists_partitions_refining t ∅
  filter_upwards [h] with ω ⟨L, hL, hω⟩
  have hL0 : L = 0 := by
    have h1 := hL K τ τ hτ hτ0 hτK (fun N j _ ↦ ⟨le_rfl, hτ N (Nat.le_succ j)⟩) hmesh
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  rw [hω, hL0]
  simp

/-- **A Brownian motion is an Itô process** (Øksendal, Section 4.2): an `m`-dimensional Brownian
motion `B` for `ℱ`, with almost every path continuous, is the `m`-dimensional Itô process
`dB = 0 dt + I dB`, with drift `0` and the identity matrix as diffusion. -/
theorem isItoProcessMultidim_self {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) :
    IsItoProcessMultidim B (fun _ _ _ ↦ 0) (fun i j _ _ ↦ if i = j then 1 else 0) B ℱ P where
  mem_itoClassW i j T := by
    refine ⟨measurable_const, fun _ ↦ measurable_const, Eventually.of_forall fun ω ↦ ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  measurable_drift _ := measurable_const
  adapted_drift _ _ := measurable_const
  ae_lintegral_drift_lt_top _ := Eventually.of_forall fun _ _ ↦ by simp
  ae_eq i t := by
    have hBc' : ∀ l, ∀ᵐ ω ∂P, Continuous fun s ↦ B s ω l := fun l ↦
      hBc.mono fun ω hω ↦ (PiLp.continuous_apply 2 _ l).comp hω
    have h1 := itoIntegralW_one_ae (hB.isFilteredPreBrownianReal_coord i) (hBc' i) t
    have hz : ∀ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t (fun _ _ ↦ 0) =ᵐ[P] 0 := fun l ↦
      itoIntegralW_zero_ae (hB.isFilteredPreBrownianReal_coord l) zero_le
    filter_upwards [hB.ae_eq_start, h1, ae_all_iff.2 hz] with ω h0 h1 hz
    change B t ω i = B 0 ω i + ∫ _, (0 : ℝ) ∂(timeVolume 0 t) +
      ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun _ _ ↦ if i = j then 1 else 0) ω
    rw [integral_zero, add_zero, Finset.sum_eq_single i]
    · have hone : (fun (_ : ℝ≥0) (_ : Ω) ↦ if i = i then (1 : ℝ) else 0) = fun _ _ ↦ 1 := by
        simp
      rw [hone, h1, h0]
      simp
    · intro j _ hj
      have hfun : (fun (_ : ℝ≥0) (_ : Ω) ↦ if i = j then (1 : ℝ) else 0) = fun _ _ ↦ 0 := by
        simp [Ne.symm hj]
      rw [hfun]
      exact hz j
    · intro h
      exact absurd (Finset.mem_univ i) h

end AnalysisBase.Stochastic
