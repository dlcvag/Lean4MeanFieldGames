/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ShiftedGrid

/-! # Grid sums along a shifted grid

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 5.3.1 (weak uniqueness of
solutions of stochastic differential equations). Its proof compares the laws of the Picard
iterates on two probability spaces, and approximates both integrals of the Picard recursion, the
drift `∫_S^T f dt` and the Itô integral `∫_S^T f dB`, by sums along Doob's shifted grids
(`AnalysisBase.Stochastic.ShiftedGrid`). Such a sum is the same measurable function of finitely
many values of `f` and of the integrator on both spaces, which lets the laws pass from one space
to the other.

For a mesh `δ`, a shift `θ`, a level `M` and an interval `[S, T]`, the cells of the grid `θ + δℤ`
are `[θ + kδ, θ + (k + 1)δ)`, clamped into `[S, T]` by `clampTimeIcc`. The grid sum of a path `f`
against a path `w` is `∑_k f^M(θ + kδ) (w(b_k) - w(a_k))`, where `[a_k, b_k)` is the clamped cell,
`f^M = max (-M) (min M f)` is `f` truncated at the level `M`, and the coefficient is `0` when
`θ + kδ ∉ [S, T]`. With `w` a Brownian path it is the Itô integral of the truncated process
sampled on the grid; with `w(t) = t` it is the time integral of that sample.

## Main definitions

* `AnalysisBase.Stochastic.gridSum`: the grid sum of a path against another.
* `AnalysisBase.Stochastic.gridSample`: a process truncated at the level `M` and sampled on the
  shifted grid.
* `AnalysisBase.Stochastic.gridErr`: the squared `L²(dt ⊗ P)` distance on `[S, T] × Ω` between a
  process and its truncated grid sample.

## Main results

* `AnalysisBase.Stochastic.gridSum_congr`: a grid sum depends only on the paths on `[S, T]`.
* `AnalysisBase.Stochastic.measurable_gridSum`: a grid sum of measurable families of paths is
  measurable.
* `AnalysisBase.Stochastic.measurable_gridSample`: the grid sample of a jointly measurable process
  is jointly measurable.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Grid sum** of a path `f` against a path `w` along the shifted grid `θ + δℤ` in `[S, T]`:
`∑_k f^M(θ + kδ) (w(b_k) - w(a_k))`, where `[a_k, b_k)` is the cell `[θ + kδ, θ + (k + 1)δ)`
clamped into `[S, T]`, `f^M = max (-M) (min M f)`, and the coefficient is `0` when
`θ + kδ ∉ [S, T]`. The sum runs over `⌊(S - θ) / δ⌋ ≤ k ≤ ⌈(T - θ) / δ⌉`, which for `δ > 0`
contains every cell that meets `[S, T)`. -/
noncomputable def gridSum (S T : ℝ≥0) (M δ θ : ℝ) (f w : ℝ≥0 → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc ⌊((S : ℝ) - θ) / δ⌋ ⌈((T : ℝ) - θ) / δ⌉,
    (Icc (S : ℝ) T).indicator (fun x ↦ max (-M) (min M (f x.toNNReal))) (θ + k * δ) *
      (w (clampTimeIcc S T (θ + (k + 1) * δ)) - w (clampTimeIcc S T (θ + k * δ)))

/-- A process `f` truncated at the level `M` and sampled on the shifted grid `θ + δℤ`: at time
`t`, the value of `max (-M) (min M f)` at the last grid point `shiftedGridTime δ θ t` at or below
`t`, and `0` if that point is outside `[S, T]`. -/
noncomputable def gridSample {Ω : Type*} (S T : ℝ≥0) (M δ θ : ℝ) (f : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  extendByZero S T (fun r ω ↦ max (-M) (min M (f r ω))) (shiftedGridTime δ θ t) ω

/-- The squared `L²(dt ⊗ P)` distance on `[S, T] × Ω` between a process `f` and its truncated
grid sample, `E ∫_S^T |f^{M, δ, θ}_t - f_t|² dt`, as a lower integral. -/
noncomputable def gridErr {Ω : Type*} {mΩ : MeasurableSpace Ω} (S T : ℝ≥0) (M δ θ : ℝ)
    (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t, ‖gridSample S T M δ θ f t ω - f t ω‖ₑ ^ 2 ∂(timeVolume S T) ∂P

/-- A real time in `[S, T]`, mapped to `ℝ≥0`, lies in `[S, T]`. -/
theorem toNNReal_mem_Icc {S T : ℝ≥0} {x : ℝ} (hx : x ∈ Icc (S : ℝ) T) :
    x.toNNReal ∈ Icc S T := by
  have h0 : 0 ≤ x := le_trans S.coe_nonneg hx.1
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]
    exact hx.1
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]
    exact hx.2

/-- **A grid sum depends only on the paths on `[S, T]`.** -/
theorem gridSum_congr {S T : ℝ≥0} (hST : S ≤ T) {M δ θ : ℝ} {f f' w w' : ℝ≥0 → ℝ}
    (hf : ∀ r ∈ Icc S T, f r = f' r) (hw : ∀ r ∈ Icc S T, w r = w' r) :
    gridSum S T M δ θ f w = gridSum S T M δ θ f' w' := by
  unfold gridSum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  · by_cases hx : θ + k * δ ∈ Icc (S : ℝ) T
    · rw [indicator_of_mem hx, indicator_of_mem hx, hf _ (toNNReal_mem_Icc hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  · rw [hw _ ⟨le_clampTimeIcc S T _, clampTimeIcc_le hST _⟩,
      hw _ ⟨le_clampTimeIcc S T _, clampTimeIcc_le hST _⟩]

/-- **A grid sum of measurable families of paths is measurable.** If every value `F x r` and
`G x r` depends measurably on `x`, so does `gridSum S T M δ θ (F x) (G x)`. -/
theorem measurable_gridSum {X : Type*} [MeasurableSpace X] (S T : ℝ≥0) (M δ θ : ℝ)
    {F G : X → ℝ≥0 → ℝ} (hF : ∀ r, Measurable fun x ↦ F x r)
    (hG : ∀ r, Measurable fun x ↦ G x r) :
    Measurable fun x ↦ gridSum S T M δ θ (F x) (G x) := by
  unfold gridSum
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  refine Measurable.mul ?_ ((hG _).sub (hG _))
  by_cases hx : θ + k * δ ∈ Icc (S : ℝ) T
  · simp only [indicator_of_mem hx]
    exact measurable_const.max (measurable_const.min (hF _))
  · simp only [indicator_of_notMem hx]
    exact measurable_const

/-- **The grid sample of a jointly measurable process is jointly measurable.** -/
theorem measurable_gridSample {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : ℝ≥0} {M δ θ : ℝ}
    {f : ℝ≥0 → Ω → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (gridSample S T M δ θ f)) := by
  have htr : Measurable (Function.uncurry fun r ω ↦ max (-M) (min M (f r ω))) :=
    measurable_const.max (measurable_const.min hf)
  have hg : Measurable fun p : ℝ≥0 × Ω ↦ (shiftedGridTime δ θ (p.1 : ℝ), p.2) :=
    ((measurable_shiftedGridTime δ).comp
      (measurable_const.prodMk (measurable_coe_nnreal_real.comp measurable_fst))).prodMk
      measurable_snd
  exact (measurable_extendByZero htr).comp hg

end AnalysisBase.Stochastic
