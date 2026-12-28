/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ShiftedGrid
import AnalysisBase.Stochastic.ItoIsometry

/-!
# Sampling a process on a shifted grid gives an elementary process

For a mesh `δ > 0` and a shift `s ∈ ℝ`, sampling a bounded adapted process `f` at the last point
`shiftedGridTime δ s t = s + ⌊(t - s) / δ⌋ δ` of the grid `s + δℤ` at or below `t`, with `0` for
grid points outside `[S, T]`, gives a step process. This file shows that it is an elementary
process on `[S, T]` in the sense of Øksendal, *Stochastic Differential Equations*, (3.1.9): the
class in `L²(dt ⊗ P)` of a finite linear combination of generators `e(ω) 1_{[a, b)}(t)`. This is
the step of Doob's shifted-grid argument (Karatzas–Shreve, *Brownian Motion and Stochastic
Calculus*, proof of Lemma 3.2.4) that turns the sampled processes into elementary ones.

The grid cell `[s + k δ, s + (k + 1) δ)`, clamped into `[S, T]`, with the coefficient
`f(s + k δ)` (or `0` if `s + k δ ∉ [S, T]`), is a generator: the coefficient is measurable for the
`σ`-algebra at the left end point of the clamped cell. The sum of these generators over the cells
that meet `[S, T]` is the sampled process at every time of `[S, T)`, since each such time lies in
exactly one cell, and so almost everywhere on `[S, T] × Ω`.

## Main results

* `AnalysisBase.Stochastic.exists_elementaryEmbedding_ae_eq_sample`: the process sampled on the
  shifted grid is, almost everywhere on `[S, T] × Ω`, the class of an elementary process.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- Almost every time of `timeVolume S T` lies in `[S, T)`: the measure lives on `[S, T]`, and the
end point `T` is Lebesgue-null. -/
private lemma ae_mem_Ico_timeVolume (S T : ℝ≥0) : ∀ᵐ t ∂(timeVolume S T), t ∈ Ico S T := by
  have h1 : ∀ᵐ t ∂(timeVolume S T), t ∈ Icc S T := ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ t ∂(timeVolume S T), t ≠ T := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    rw [measurableEmbedding_coe_nnreal'.comap_apply, image_singleton]
    exact measure_singleton _
  filter_upwards [h1, h2] with t ht1 ht2
  exact ⟨ht1.1, lt_of_le_of_ne ht1.2 ht2⟩

/-- For an adapted process `f`, the extension by zero at a real time `x` is measurable for the
`σ`-algebra at `x` clamped into `[S, T]`: it is `f x` if `x ∈ [S, T]`, and `0` otherwise. -/
private lemma measurable_extendByZero_clampTimeIcc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f) (x : ℝ) :
    Measurable[ℱ (clampTimeIcc S T x)] (extendByZero S T f x) := by
  by_cases hx : x ∈ Icc (S : ℝ) T
  · rw [clampTimeIcc_of_mem hx, show extendByZero S T f x = f x.toNNReal from
      funext fun ω ↦ extendByZero_of_mem f hx ω]
    exact hfa _
  · rw [show extendByZero S T f x = fun _ ↦ 0 from
      funext fun ω ↦ extendByZero_of_notMem f hx ω]
    exact measurable_const

/-- A time `t ∈ [S, T)` lies in the `k`-th cell `[s + k δ, s + (k + 1) δ)` of the shifted grid,
clamped into `[S, T]`, exactly when `k = ⌊(t - s) / δ⌋`. -/
private lemma mem_Ico_clampTimeIcc_iff {S T t : ℝ≥0} (ht : t ∈ Ico S T) {δ : ℝ} (hδ : 0 < δ)
    (s : ℝ) (k : ℤ) :
    t ∈ Ico (clampTimeIcc S T (s + k * δ)) (clampTimeIcc S T (s + (k + 1) * δ)) ↔
      ⌊((t : ℝ) - s) / δ⌋ = k := by
  rw [mem_Ico, clampTimeIcc_le_iff ht, lt_clampTimeIcc_iff ht, Int.floor_eq_iff, le_div_iff₀ hδ,
    div_lt_iff₀ hδ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The generator of the `k`-th cell of the shifted grid `s + δℤ`: the coefficient `f(s + k δ)`
(`0` if `s + k δ ∉ [S, T]`) on the cell `[s + k δ, s + (k + 1) δ)` clamped into `[S, T]`. -/
private noncomputable def gridCellGen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f) {K : ℝ}
    (hK : ∀ t ω, |f t ω| ≤ K) (hST : S ≤ T) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (k : ℤ) :
    ElementaryGen ℱ S T where
  a := clampTimeIcc S T (s + k * δ)
  b := clampTimeIcc S T (s + (k + 1) * δ)
  e := extendByZero S T f (s + k * δ)
  le_a := le_clampTimeIcc S T _
  a_le_b := clampTimeIcc_mono S T (by linarith)
  b_le := clampTimeIcc_le hST _
  measurable_e := measurable_extendByZero_clampTimeIcc hfa _
  bounded_e := ⟨max K 0, fun ω ↦ abs_extendByZero_le (le_max_right K 0)
    (fun t ω ↦ (hK t ω).trans (le_max_left K 0)) _ ω⟩

/-- The process of the generator of the `k`-th cell of the shifted grid. -/
private lemma gridCellGen_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f) {K : ℝ}
    (hK : ∀ t ω, |f t ω| ≤ K) (hST : S ≤ T) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (k : ℤ) (t : ℝ≥0)
    (ω : Ω) :
    (gridCellGen hfa hK hST hδ s k).process t ω =
      (Ico (clampTimeIcc S T (s + k * δ)) (clampTimeIcc S T (s + (k + 1) * δ))).indicator 1 t *
        extendByZero S T f (s + k * δ) ω :=
  rfl

/-- **Sampling on a shifted grid gives an elementary process.** For a bounded adapted process
`f`, a mesh `δ > 0` and a shift `s`, the process `t ↦ f(shiftedGridTime δ s t)`, sampled at the
last point of the grid `s + δℤ` at or below `t` and set to `0` at grid points outside `[S, T]`, is
almost everywhere on `[S, T] × Ω` the class of an elementary process. -/
theorem exists_elementaryEmbedding_ae_eq_sample {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfa : Adapted ℱ f) {K : ℝ} (hK : ∀ t ω, |f t ω| ≤ K)
    {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    ∃ Φ : ElementaryGen ℱ S T →₀ ℝ, elementaryEmbedding ℱ P S T Φ =ᵐ[(timeVolume S T).prod P]
      fun z ↦ extendByZero S T f (shiftedGridTime δ s z.1) z.2 := by
  have hIco : ∀ᵐ z ∂((timeVolume S T).prod P), z.1 ∈ Ico S T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ico_timeVolume S T)
  by_cases hST : S ≤ T
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [hIco] with z hz
    exact absurd (hz.1.trans hz.2.le) hST
  -- the cells of the grid that meet `[S, T]`, and their generators
  set I := Finset.Icc ⌊((S : ℝ) - s) / δ⌋ ⌊((T : ℝ) - s) / δ⌋ with hI
  set g := gridCellGen hfa hK hST hδ s with hg
  refine ⟨∑ k ∈ I, Finsupp.single (g k) 1, ?_⟩
  have hΦ : elementaryEmbedding ℱ P S T (∑ k ∈ I, Finsupp.single (g k) 1) =
      ∑ k ∈ I, (g k).toLp P := by
    simp only [map_sum, elementaryEmbedding, Finsupp.linearCombination_single, one_smul]
  have hgk : ∀ᵐ z ∂((timeVolume S T).prod P), ∀ k ∈ I, (g k).toLp P z = (g k).process z.1 z.2 := by
    rw [Filter.eventually_all_finset]
    intro k _
    filter_upwards [(g k).toLp_ae_eq P] with z hz
    rw [hz]
    rfl
  rw [hΦ]
  filter_upwards [Lp.coeFn_fun_finsetSum I (fun k ↦ (g k).toLp P), hgk, hIco] with z h1 h2 h3
  -- the time `z.1 ∈ [S, T)` lies in the cell `k₀ = ⌊(z.1 - s) / δ⌋`, one of the cells of `I`
  have hk₀ : ⌊((z.1 : ℝ) - s) / δ⌋ ∈ I := by
    have hS : (S : ℝ) ≤ z.1 := NNReal.coe_le_coe.2 h3.1
    have hT : (z.1 : ℝ) ≤ T := NNReal.coe_le_coe.2 h3.2.le
    rw [hI, Finset.mem_Icc]
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)⟩
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_eq_single_of_mem _ hk₀, hg]
  · rw [gridCellGen_process, indicator_of_mem ((mem_Ico_clampTimeIcc_iff h3 hδ s _).2 rfl),
      Pi.one_apply, one_mul]
    rfl
  · intro k _ hk
    rw [hg, gridCellGen_process,
      indicator_of_notMem (fun h ↦ hk ((mem_Ico_clampTimeIcc_iff h3 hδ s k).1 h).symm), zero_mul]

end AnalysisBase.Stochastic
