/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Shifted grids on the real line

For a mesh `δ > 0` and a shift `s ∈ ℝ`, the grid `s + δℤ` has, at or below each time `t`, a last
point `shiftedGridTime δ s t = s + ⌊(t - s) / δ⌋ δ`. Sampling a process at these points turns it
into a step process. This file proves the facts about these points that Doob's shifted-grid
argument (Karatzas–Shreve, *Brownian Motion and Stochastic Calculus*, proof of Lemma 3.2.4) needs,
and the clamping of real times into an interval `[S, T]` of `ℝ≥0`.

## Main results

* `AnalysisBase.Stochastic.shiftedGridTime_le`, `AnalysisBase.Stochastic.lt_shiftedGridTime_add`:
  `t - δ < shiftedGridTime δ s t ≤ t`.
* `AnalysisBase.Stochastic.shiftedGridTime_add_right`: the grid point is `δ`-periodic in the shift.
* `AnalysisBase.Stochastic.setLIntegral_Ioc_shiftedGridTime`: averaged over the shift
  `s ∈ (0, δ]`, the grid point below `t` is spread uniformly over `(t - δ, t]`:
  `∫⁻ s in (0, δ], G (shiftedGridTime δ s t) = ∫⁻ r in [0, δ), G (t - r)`.
* `AnalysisBase.Stochastic.clampTimeIcc`: a real time clamped into `[S, T]`, as an element of `ℝ≥0`.
* `AnalysisBase.Stochastic.extendByZero`: a process on `ℝ≥0`, extended by `0` outside `[S, T]` to
  real times.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AnalysisBase.Stochastic

/-! ### The grid point below a time -/

/-- The point at or below `t` of the shifted grid `s + δℤ`: `s + ⌊(t - s) / δ⌋ δ`. -/
noncomputable def shiftedGridTime (δ s t : ℝ) : ℝ := s + ⌊(t - s) / δ⌋ * δ

/-- The grid point below `t` is at most `t`. -/
theorem shiftedGridTime_le {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) : shiftedGridTime δ s t ≤ t := by
  have h : (⌊(t - s) / δ⌋ : ℝ) * δ ≤ t - s := (le_div_iff₀ hδ).1 (Int.floor_le _)
  unfold shiftedGridTime
  linarith

/-- The grid point below `t` is within `δ` of `t`. -/
theorem lt_shiftedGridTime_add {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) :
    t < shiftedGridTime δ s t + δ := by
  have h : t - s < ((⌊(t - s) / δ⌋ : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one _)
  unfold shiftedGridTime
  linarith

/-- The grid point below `t` is `δ`-periodic in the shift. -/
theorem shiftedGridTime_add_right {δ : ℝ} (hδ : δ ≠ 0) (s t : ℝ) :
    shiftedGridTime δ (s + δ) t = shiftedGridTime δ s t := by
  have h : (t - (s + δ)) / δ = (t - s) / δ - 1 := by
    rw [sub_add_eq_sub_sub, sub_div, div_self hδ]
  unfold shiftedGridTime
  rw [h, Int.floor_sub_one]
  push_cast
  ring

/-- For a shift `s ∈ (t - δ, t]`, the grid point below `t` is `s` itself. -/
theorem shiftedGridTime_eq_self {δ : ℝ} (hδ : 0 < δ) {s t : ℝ} (hs : s ∈ Ioc (t - δ) t) :
    shiftedGridTime δ s t = s := by
  have h0 : ⌊(t - s) / δ⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    refine ⟨div_nonneg (by linarith [hs.2]) hδ.le, ?_⟩
    rw [div_lt_one hδ]
    linarith [hs.1]
  simp [shiftedGridTime, h0]

/-- The grid point below `t` depends measurably on the shift and the time. -/
theorem measurable_shiftedGridTime (δ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ shiftedGridTime δ p.1 p.2 := by
  unfold shiftedGridTime
  exact measurable_fst.add ((measurable_from_top.comp
    ((measurable_snd.sub measurable_fst).div_const δ).floor).mul_const δ)

/-- **Averaging over the shift.** As the shift `s` runs over `(0, δ]`, the grid point below `t`
runs uniformly over `(t - δ, t]`: `∫⁻ s in (0, δ], G (shiftedGridTime δ s t)` equals
`∫⁻ r in [0, δ), G (t - r)`. The integrand is `δ`-periodic in `s`, so the integral over `(0, δ]`
is the one over `(t - δ, t]`, where the grid point is `s`. -/
theorem setLIntegral_Ioc_shiftedGridTime {δ : ℝ} (hδ : 0 < δ) (G : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ioc 0 δ, G (shiftedGridTime δ s t) = ∫⁻ r in Ico 0 δ, G (t - r) := by
  have hper : Function.Periodic (fun s ↦ G (shiftedGridTime δ s t)) δ := fun s ↦ by
    simp only [shiftedGridTime_add_right hδ.ne']
  have : VAddInvariantMeasure (AddSubgroup.zmultiples δ) ℝ volume :=
    ⟨fun c s _ ↦ measure_preimage_add _ _ _⟩
  have h1 : ∫⁻ s in Ioc 0 (0 + δ), G (shiftedGridTime δ s t) =
      ∫⁻ s in Ioc (t - δ) (t - δ + δ), G (shiftedGridTime δ s t) :=
    IsAddFundamentalDomain.setLIntegral_eq (isAddFundamentalDomain_Ioc hδ 0)
      (isAddFundamentalDomain_Ioc hδ (t - δ)) _ hper.map_vadd_zmultiples
  rw [zero_add, sub_add_cancel] at h1
  rw [h1, setLIntegral_congr_fun measurableSet_Ioc
    (fun s hs ↦ by rw [shiftedGridTime_eq_self hδ hs]),
    (Measure.measurePreserving_sub_left volume t).setLIntegral_comp_emb
      (measurableEmbedding_subLeft t),
    image_const_sub_Ico, sub_zero]

/-! ### Clamping a real time into `[S, T]` -/

/-- A real time `x` clamped into `[S, T]`, as an element of `ℝ≥0`: `max S (min T x)`. -/
noncomputable def clampTimeIcc (S T : ℝ≥0) (x : ℝ) : ℝ≥0 := max S (min T x.toNNReal)

/-- A clamped time is at least `S`. -/
theorem le_clampTimeIcc (S T : ℝ≥0) (x : ℝ) : S ≤ clampTimeIcc S T x := le_max_left _ _

/-- A clamped time is at most `T`, if `S ≤ T`. -/
theorem clampTimeIcc_le {S T : ℝ≥0} (hST : S ≤ T) (x : ℝ) : clampTimeIcc S T x ≤ T :=
  max_le hST (min_le_left _ _)

/-- Clamping is monotone. -/
theorem clampTimeIcc_mono (S T : ℝ≥0) {x y : ℝ} (hxy : x ≤ y) : clampTimeIcc S T x ≤
    clampTimeIcc S T y :=
  max_le_max le_rfl (min_le_min le_rfl (Real.toNNReal_le_toNNReal hxy))

/-- Clamping a time of `[S, T]` gives the time itself. -/
theorem clampTimeIcc_of_mem {S T : ℝ≥0} {x : ℝ} (hx : x ∈ Icc (S : ℝ) T) :
    clampTimeIcc S T x = x.toNNReal := by
  have h1 : x.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hx.2
  have h2 : S ≤ x.toNNReal := Real.le_toNNReal_iff_coe_le (S.2.trans hx.1) |>.2 hx.1
  rw [clampTimeIcc, min_eq_right h1, max_eq_right h2]

/-- A time `t ∈ [S, T)` is at least a clamped time exactly when it is at least the unclamped one. -/
theorem clampTimeIcc_le_iff {S T t : ℝ≥0} (ht : t ∈ Ico S T) {x : ℝ} :
    clampTimeIcc S T x ≤ t ↔ x ≤ t := by
  rw [clampTimeIcc, max_le_iff, min_le_iff, Real.toNNReal_le_iff_le_coe]
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd h (not_le.2 ht.2)
    · exact h
  · exact fun h ↦ ⟨ht.1, Or.inr h⟩

/-- A time `t ∈ [S, T)` is below a clamped time exactly when it is below the unclamped one. -/
theorem lt_clampTimeIcc_iff {S T t : ℝ≥0} (ht : t ∈ Ico S T) {x : ℝ} :
    t < clampTimeIcc S T x ↔ (t : ℝ) < x := by
  rw [clampTimeIcc, lt_max_iff, lt_min_iff, Real.lt_toNNReal_iff_coe_lt]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (not_lt.2 ht.1)
    · exact h
  · exact fun h ↦ Or.inr ⟨ht.2, h⟩

/-! ### Extension by zero -/

/-- A process `f` on the time axis `ℝ≥0`, extended by `0` outside `[S, T]` to a process on real
times: `f x ω` for `x ∈ [S, T]` and `0` otherwise. -/
noncomputable def extendByZero {Ω : Type*} (S T : ℝ≥0) (f : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  (Icc (S : ℝ) T).indicator (fun y ↦ f y.toNNReal ω) x

/-- Inside `[S, T]` the extension by zero is the process. -/
theorem extendByZero_of_mem {Ω : Type*} {S T : ℝ≥0} (f : ℝ≥0 → Ω → ℝ) {x : ℝ}
    (hx : x ∈ Icc (S : ℝ) T) (ω : Ω) : extendByZero S T f x ω = f x.toNNReal ω :=
  indicator_of_mem hx _

/-- Outside `[S, T]` the extension by zero is `0`. -/
theorem extendByZero_of_notMem {Ω : Type*} {S T : ℝ≥0} (f : ℝ≥0 → Ω → ℝ) {x : ℝ}
    (hx : x ∉ Icc (S : ℝ) T) (ω : Ω) : extendByZero S T f x ω = 0 :=
  indicator_of_notMem hx _

/-- At a time `t ∈ [S, T]` of `ℝ≥0`, the extension by zero is the process. -/
theorem extendByZero_coe {Ω : Type*} {S T t : ℝ≥0} (f : ℝ≥0 → Ω → ℝ) (ht : t ∈ Icc S T)
    (ω : Ω) : extendByZero S T f t ω = f t ω := by
  rw [extendByZero_of_mem f ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2⟩,
    Real.toNNReal_coe]

/-- The extension by zero of a jointly measurable process is jointly measurable. -/
theorem measurable_extendByZero {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (extendByZero S T f)) := by
  have h : Measurable fun z : ℝ × Ω ↦ f z.1.toNNReal z.2 :=
    hf.comp (measurable_real_toNNReal.prodMap measurable_id)
  have h2 := h.indicator ((measurableSet_Icc (a := (S : ℝ)) (b := T)).prod MeasurableSet.univ)
  convert h2 using 1
  ext z
  simp only [Function.uncurry, extendByZero, Set.indicator, Set.mem_prod, Set.mem_univ, and_true]

/-- The extension by zero of a process bounded by `K` is bounded by `K`, if `0 ≤ K`. -/
theorem abs_extendByZero_le {Ω : Type*} {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ω, |f t ω| ≤ K) (x : ℝ) (ω : Ω) : |extendByZero S T f x ω| ≤ K := by
  by_cases hx : x ∈ Icc (S : ℝ) T
  · rw [extendByZero_of_mem f hx]
    exact hK _ _
  · rw [extendByZero_of_notMem f hx, abs_zero]
    exact hK0

end AnalysisBase.Stochastic
