/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianStep
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Interface.GaussianHermite

/-!
# Quadratic variation of Brownian motion and the step approximation of `B`

Øksendal, *Stochastic Differential Equations*, Example 3.1.9, computes `∫_0^t B dB` along the
uniform partitions `t_j = j t / N` of `[0, t]`. It uses two facts about a real Brownian motion `B`
for a filtration `ℱ`:

* the quadratic variation `∑_j (B_{t_{j+1}} - B_{t_j})²` tends to `t` in `L²(P)` (Exercise 2.17);
* the step processes `∑_j B_{t_j} 1_{[t_j, t_{j+1})}` tend to `B` in `L²(dt ⊗ P)` on `[0, t] × Ω`,
  since `E ∫_0^t (φ_N - B_s)² ds = ∑_j ½ (t_{j+1} - t_j)²`.

For the first, the squared increments `(ΔB_j)²` over the cells of a partition are independent, with
mean `Δ_j = t_{j+1} - t_j` and variance `c Δ_j²`, where `c = E[(Z² - 1)²]` for a standard Gaussian
`Z`, so that `E[(∑_j (ΔB_j)² - t)²] = c ∑_j Δ_j²`, which is `c t² / N` on the uniform partition.
Its value doesn't matter there. For the second, the mean square distance of `B_s` to the value
of the step process is at most the mesh `t / N`, at every `s < t`.

Øksendal's proof of Theorem 4.1.2 (the Itô formula) weights the squared increments by bounded
random variables `a_j`, each `ℱ_{t_j}`-measurable: `(dB_t)² = dt` (4.1.13). The terms
`a_j ((ΔB_j)² - Δ_j)` are orthogonal in `L²(P)`, since `(ΔB_j)² - Δ_j` is centred and independent
of `ℱ_{t_j}`, so that `E[(∑_j a_j (ΔB_j)² - ∑_j a_j Δ_j)²] = c ∑_j E[a_j²] Δ_j²`. Here `c = 2`,
from the orthogonality of the Hermite polynomials under the standard Gaussian, with
`H₂(x) = x² - 1` (through `AnalysisBase.Interface.GaussianHermite`).

## Main results

* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_sq_inc_sub`: the quadratic variation along the
  uniform partitions of `[0, t]` tends to `t` in `L²(P)`.
* `AnalysisBase.Stochastic.memLp_uncurry_of_isFilteredPreBrownianReal`: a jointly measurable
  Brownian motion is square integrable on `[0, t] × Ω`.
* `AnalysisBase.Stochastic.tendsto_integral_sq_brownianStep_sub`: the step processes
  `brownianStep B t N` tend to `B` in `L²(dt ⊗ P)` on `[0, t] × Ω`.
* `AnalysisBase.Stochastic.integral_sq_sum_mul_sq_inc_sub_sum_mul`:
  `E[(∑_j a_j (ΔB_j)² - ∑_j a_j Δτ_j)²] = 2 ∑_j E[a_j²] (Δτ_j)²` (proof of Theorem 4.1.2).
* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul`: `(dB_t)² = dt` (4.1.13),
  `∑_j a_j (ΔB_j)² - ∑_j a_j Δt_j → 0` in `L²(P)` along the uniform partitions of `[0, t]`.
-/

namespace AnalysisBase.Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ### The uniform grid -/

/-- The uniform grid is monotone. -/
private lemma uniformGrid_mono (t : ℝ≥0) (N : ℕ) : Monotone (uniformGrid t N) := by
  intro j k hjk
  unfold uniformGrid
  gcongr

/-- The first point of the uniform grid is `0`. -/
private lemma uniformGrid_zero' (t : ℝ≥0) (N : ℕ) : uniformGrid t N 0 = 0 := by
  simp [uniformGrid]

/-- The last point of the uniform grid is `t`. -/
private lemma uniformGrid_self' (t : ℝ≥0) {N : ℕ} (hN : N ≠ 0) : uniformGrid t N N = t := by
  unfold uniformGrid
  exact mul_div_cancel_left₀ t (by exact_mod_cast hN)

/-- The cells of the uniform grid have length `t / N`. -/
private lemma coe_uniformGrid_succ_sub (t : ℝ≥0) (N j : ℕ) :
    ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ) - uniformGrid t N j = (t : ℝ) / N := by
  push_cast [uniformGrid]
  ring

/-- A point `s < t` lies in a cell `[t_j, t_{j+1})` of the uniform grid, `j < N`. -/
private lemma exists_mem_Ico_uniformGrid {t s : ℝ≥0} {N : ℕ} (hN : N ≠ 0) (hst : s < t) :
    ∃ j < N, s ∈ Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1)) := by
  have ht : 0 < t := lt_of_le_of_lt zero_le hst
  have hN' : (0 : ℝ≥0) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  refine ⟨⌊s * N / t⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.floor_lt zero_le, div_lt_iff₀ ht, mul_comm (N : ℝ≥0) t]
    exact mul_lt_mul_of_pos_right hst hN'
  · unfold uniformGrid
    rw [div_le_iff₀ hN']
    have h := Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ s * N / t)
    rwa [le_div_iff₀ ht] at h
  · unfold uniformGrid
    rw [lt_div_iff₀ hN']
    have h := Nat.lt_floor_add_one (s * N / t)
    rw [div_lt_iff₀ ht] at h
    push_cast
    exact h

/-- On the cell `[t_j, t_{j+1})`, the step process is `B_{t_j}`. -/
private lemma brownianStep_eq_of_mem {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {t s : ℝ≥0} {N j : ℕ}
    (hj : j < N) (hs : s ∈ Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))) (ω : Ω) :
    brownianStep B t N s ω = B (uniformGrid t N j) ω := by
  unfold brownianStep
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)]
  · exact Set.indicator_of_mem hs _
  · intro k _ hkj
    apply Set.indicator_of_notMem
    rintro ⟨hk1, hk2⟩
    rcases lt_or_gt_of_ne hkj with h | h
    · exact absurd (lt_of_lt_of_le hk2 (uniformGrid_mono t N (Nat.succ_le_of_lt h)))
        (not_lt.2 hs.1)
    · exact absurd (lt_of_lt_of_le hs.2 (uniformGrid_mono t N (Nat.succ_le_of_lt h)))
        (not_lt.2 hk1)

/-! ### Lebesgue measure on `[S, T]` -/

/-- Almost every time for `timeVolume S T` lies in `[S, T]`. -/
private lemma ae_mem_Icc_timeVolume' (S T : ℝ≥0) : ∀ᵐ s ∂(timeVolume S T), s ∈ Set.Icc S T := by
  unfold timeVolume
  exact ae_restrict_mem measurableSet_Icc

/-- A point is a null set for `timeVolume S T`. -/
private lemma timeVolume_singleton (S T x : ℝ≥0) : timeVolume S T {x} = 0 := by
  rw [timeVolume, Measure.restrict_apply (measurableSet_singleton x)]
  refine measure_mono_null Set.inter_subset_left ?_
  rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton, Real.volume_singleton]

/-- Almost every time for `timeVolume S T` differs from a given one. -/
private lemma ae_ne_timeVolume (S T x : ℝ≥0) : ∀ᵐ s ∂(timeVolume S T), s ≠ x := by
  rw [ae_iff]
  exact measure_mono_null (fun a ha ↦ not_not.1 ha) (timeVolume_singleton S T x)

/-! ### Fourth moments of the increments -/

/-- The scaling of the centred square of a Gaussian: `E[(X² - v)²] = v² E[(Z² - 1)²]` for
`X ∼ N(0, v)` and `Z ∼ N(0, 1)`. -/
private lemma integral_sq_sub_sq_gaussianReal (v : ℝ≥0) :
    ∫ x, (x ^ 2 - (v : ℝ)) ^ 2 ∂(gaussianReal 0 v) =
      (v : ℝ) ^ 2 * ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun z ↦ Real.sqrt v * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq
      simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← hmap, integral_map (measurable_const_mul _).aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ (x ^ 2 - (v : ℝ)) ^ 2).aestronglyMeasurable,
    ← integral_const_mul]
  congr 1
  funext z
  rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
  ring

section Increments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- The square of an increment of the Brownian motion is square integrable. -/
private lemma IsFilteredPreBrownianReal.memLp_sq_inc' (hB : IsFilteredPreBrownianReal B ℱ P)
    (u w : ℝ≥0) : MemLp (fun ω ↦ (B w ω - B u ω) ^ 2) 2 P := by
  have hlaw : HasLaw (fun ω ↦ B w ω - B u ω) (gaussianReal 0 (nndist (w : ℝ) (u : ℝ))) P :=
    hB.hasLaw_sub w u
  have h4 : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 (nndist (w : ℝ) (u : ℝ))) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := nndist (w : ℝ) (u : ℝ)) 4
  have hsq : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 (nndist (w : ℝ) (u : ℝ))) := by
    rw [memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable]
    refine h4.integrable_norm_pow'.congr (Eventually.of_forall fun x ↦ ?_)
    change ‖x‖ ^ 4 = (x ^ 2) ^ 2
    rw [Real.norm_eq_abs, ← sq_abs x]
    ring
  exact hlaw.memLp_comp hsq

/-- The variance of the square of an increment: `E[((B_w - B_u)² - (w - u))²] = c (w - u)²`,
with `c = E[(Z² - 1)²]` for a standard Gaussian `Z`. -/
private lemma IsFilteredPreBrownianReal.integral_sq_sq_inc_sub
    (hB : IsFilteredPreBrownianReal B ℱ P) {u w : ℝ≥0} (huw : u ≤ w) :
    ∫ ω, ((B w ω - B u ω) ^ 2 - ((w : ℝ) - u)) ^ 2 ∂P =
      ((w : ℝ) - u) ^ 2 * ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) := by
  have hlaw : HasLaw (fun ω ↦ B w ω - B u ω) (gaussianReal 0 (nndist (w : ℝ) (u : ℝ))) P :=
    hB.hasLaw_sub w u
  have hdist : ((nndist (w : ℝ) (u : ℝ) : ℝ≥0) : ℝ) = (w : ℝ) - u := by
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast huw))]
  have h : ∫ ω, ((B w ω - B u ω) ^ 2 - ((w : ℝ) - u)) ^ 2 ∂P =
      ∫ x, (x ^ 2 - ((w : ℝ) - u)) ^ 2 ∂(gaussianReal 0 (nndist (w : ℝ) (u : ℝ))) :=
    hlaw.integral_comp
      (by fun_prop : Continuous fun x : ℝ ↦ (x ^ 2 - ((w : ℝ) - u)) ^ 2).aestronglyMeasurable
  rw [h, ← hdist, integral_sq_sub_sq_gaussianReal]

/-- Squares of increments over disjoint intervals `[a, b]` and `[c, d]`, `b ≤ c`, are
independent. -/
private lemma IsFilteredPreBrownianReal.indepFun_sq_inc_sq_inc
    (hB : IsFilteredPreBrownianReal B ℱ P) {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) :
    (fun ω ↦ (B b ω - B a ω) ^ 2) ⟂ᵢ[P] fun ω ↦ (B d ω - B c ω) ^ 2 := by
  have hZ : Measurable[ℱ c] fun ω ↦ (B b ω - B a ω) ^ 2 :=
    (((hB.adapted b).mono (ℱ.mono hbc) le_rfl).sub
      ((hB.adapted a).mono (ℱ.mono (hab.trans hbc)) le_rfl)).pow_const 2
  exact (hB.indepFun_inc hcd hZ).comp measurable_id (measurable_id.pow_const 2)

/-- The mean square of a Brownian motion at time `s` is `s`. -/
private lemma IsFilteredPreBrownianReal.integral_eval_sq (hB : IsFilteredPreBrownianReal B ℱ P)
    (s : ℝ≥0) : ∫ ω, B s ω ^ 2 ∂P = s := by
  have h := hB.integral_inc_sq (zero_le : (0 : ℝ≥0) ≤ s)
  rw [NNReal.coe_zero, sub_zero] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  rw [hω, sub_zero]

/-- **The quadratic variation identity** along a partition `τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_N`:
`E[(∑_j (B_{τ_{j+1}} - B_{τ_j})² - (τ_N - τ_0))²] = c ∑_j (τ_{j+1} - τ_j)²`, with
`c = E[(Z² - 1)²]` for a standard Gaussian `Z`. -/
private lemma IsFilteredPreBrownianReal.integral_sq_sum_sq_inc_sub_of_monotone
    (hB : IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N : ℕ) :
    ∫ ω, ((∑ j ∈ Finset.range N, (B (τ (j + 1)) ω - B (τ j) ω) ^ 2) - ((τ N : ℝ) - τ 0)) ^ 2 ∂P =
      (∑ j ∈ Finset.range N, ((τ (j + 1) : ℝ) - τ j) ^ 2) *
        ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hle : ∀ j, τ j ≤ τ (j + 1) := fun j ↦ hτ (Nat.le_succ j)
  have hYm : ∀ j ∈ Finset.range N, MemLp (fun ω ↦ (B (τ (j + 1)) ω - B (τ j) ω) ^ 2) 2 P :=
    fun j _ ↦ hB.memLp_sq_inc' _ _
  have hmean : ∫ ω, ∑ j ∈ Finset.range N, (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 ∂P =
      (τ N : ℝ) - τ 0 := by
    rw [integral_finsetSum _ fun j hj ↦ (hYm j hj).integrable one_le_two,
      Finset.sum_congr rfl fun j _ ↦ hB.integral_inc_sq (hle j)]
    exact Finset.sum_range_sub (fun j ↦ (τ j : ℝ)) N
  have hpair : Set.Pairwise ↑(Finset.range N) fun i j ↦
      (fun ω ↦ (B (τ (i + 1)) ω - B (τ i) ω) ^ 2) ⟂ᵢ[P]
        fun ω ↦ (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hB.indepFun_sq_inc_sq_inc (hle i) (hτ (Nat.succ_le_of_lt h)) (hle j)
    · exact (hB.indepFun_sq_inc_sq_inc (hle j) (hτ (Nat.succ_le_of_lt h)) (hle i)).symm
  have hvarj : ∀ j, variance (fun ω ↦ (B (τ (j + 1)) ω - B (τ j) ω) ^ 2) P =
      ((τ (j + 1) : ℝ) - τ j) ^ 2 * ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) := fun j ↦ by
    rw [variance_eq_integral (hB.memLp_sq_inc' _ _).aemeasurable, hB.integral_inc_sq (hle j)]
    exact hB.integral_sq_sq_inc_sub (hle j)
  have hvar := IndepFun.variance_sum hYm hpair
  simp only [hvarj] at hvar
  rw [← Finset.sum_mul] at hvar
  rw [← hvar, variance_eq_integral (memLp_finsetSum' _ hYm).aemeasurable]
  simp only [Finset.sum_apply, hmean]

/-- The quadratic variation identity on the uniform partition of `[0, t]` into `N ≥ 1` cells:
`E[(∑_j (ΔB_j)² - t)²] = c t² / N`. -/
private lemma IsFilteredPreBrownianReal.integral_sq_sum_sq_inc_sub
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {N : ℕ} (hN : N ≠ 0) :
    ∫ ω, ((∑ j ∈ Finset.range N,
      (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) - (t : ℝ)) ^ 2 ∂P =
        (t : ℝ) ^ 2 * (∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) / N := by
  have h := hB.integral_sq_sum_sq_inc_sub_of_monotone (uniformGrid_mono t N) N
  rw [uniformGrid_self' t hN, uniformGrid_zero', NNReal.coe_zero, sub_zero] at h
  rw [h]
  simp only [coe_uniformGrid_succ_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp

/-- The step process on the uniform grid is square integrable on `[0, t] × Ω`. -/
private lemma IsFilteredPreBrownianReal.memLp_uncurry_brownianStep
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) (N : ℕ) :
    MemLp (Function.uncurry (brownianStep B t N)) 2 ((timeVolume 0 t).prod P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h : Function.uncurry (brownianStep B t N) = fun p : ℝ≥0 × Ω ↦ ∑ j ∈ Finset.range N,
      (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1)) ×ˢ (Set.univ : Set Ω)).indicator
        (fun q : ℝ≥0 × Ω ↦ B (uniformGrid t N j) q.2) p := by
    ext ⟨s, ω⟩
    rw [Function.uncurry_apply_pair, brownianStep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (Set.mk_mem_prod hs (Set.mem_univ ω))]
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (fun h ↦ hs (Set.mem_prod.1 h).1)]
  rw [h]
  refine memLp_finsetSum _ fun j _ ↦ ?_
  exact (((hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two).comp_snd
    (timeVolume 0 t)).indicator (measurableSet_Ico.prod MeasurableSet.univ).nullMeasurableSet

end Increments

/-! ### Main results -/

/-- **Quadratic variation of Brownian motion in `L²`** (Øksendal, Exercise 2.17, as used in
Example 3.1.9): along the uniform partitions `t_j = j t / N` of `[0, t]`,
`∑_j (B_{t_{j+1}} - B_{t_j})² → t` in `L²(P)`. -/
theorem tendsto_eLpNorm_sum_sq_inc_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ ∑ j ∈ Finset.range N,
        (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2 - (t : ℝ)) 2 P)
      atTop (𝓝 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmem : ∀ N : ℕ, MemLp (fun ω ↦ (∑ j ∈ Finset.range N,
      (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) - (t : ℝ)) 2 P :=
    fun N ↦ (memLp_finsetSum _ fun j _ ↦ hB.memLp_sq_inc' _ _).sub (memLp_const _)
  have heq : ∀ N : ℕ, ENNReal.ofReal ((∫ ω, ((∑ j ∈ Finset.range N,
      (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) - (t : ℝ)) ^ 2 ∂P) ^
        (2⁻¹ : ℝ)) = eLpNorm (fun ω ↦ (∑ j ∈ Finset.range N,
      (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) - (t : ℝ)) 2 P := by
    intro N
    rw [(hmem N).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hint : Tendsto (fun N : ℕ ↦ ∫ ω, ((∑ j ∈ Finset.range N,
      (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) - (t : ℝ)) ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat
      ((t : ℝ) ^ 2 * ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1))).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact (hB.integral_sq_sum_sq_inc_sub t hN).symm
  have h2 := ENNReal.tendsto_ofReal (hint.rpow_const (p := 2⁻¹) (Or.inr (by norm_num)))
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at h2
  exact h2.congr heq

/-- A jointly measurable Brownian motion for a filtration is square integrable on `[0, t] × Ω`:
`E ∫_0^t B_s² ds = ∫_0^t s ds < ∞`. -/
theorem memLp_uncurry_of_isFilteredPreBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    MemLp (Function.uncurry B) 2 ((timeVolume 0 t).prod P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [memLp_two_iff_integrable_sq hBm.aestronglyMeasurable,
    integrable_prod_iff (hBm.pow_const 2).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun s ↦
    ((hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two).integrable_sq, ?_⟩
  refine Integrable.congr (f := fun s : ℝ≥0 ↦ (s : ℝ)) ?_ (Eventually.of_forall fun s ↦ ?_)
  · refine Integrable.mono' (integrable_const (t : ℝ))
      NNReal.continuous_coe.aestronglyMeasurable ?_
    filter_upwards [ae_mem_Icc_timeVolume' 0 t] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg s)]
    exact_mod_cast hs.2
  · simp only [Function.uncurry_apply_pair, norm_pow, Real.norm_eq_abs, sq_abs]
    exact (hB.integral_eval_sq s).symm

/-- **The step approximation of Brownian motion** (Øksendal, Example 3.1.9): the step processes
`∑_j B_{t_j} 1_{[t_j, t_{j+1})}` on the uniform partitions of `[0, t]` tend to `B` in
`L²(dt ⊗ P)`, `E ∫_0^t (φ_N(s) - B_s)² ds → 0`. -/
theorem tendsto_integral_sq_brownianStep_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ ∫ ω, ∫ s, (brownianStep B t N s ω - B s ω) ^ 2 ∂(timeVolume 0 t) ∂P)
      atTop (𝓝 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBL := memLp_uncurry_of_isFilteredPreBrownianReal hB hBm t
  have hbound : ∀ N : ℕ, N ≠ 0 →
      ∫ ω, ∫ s, (brownianStep B t N s ω - B s ω) ^ 2 ∂(timeVolume 0 t) ∂P ≤
        (t : ℝ) / N * (timeVolume 0 t).real Set.univ := by
    intro N hN
    have hint : Integrable (fun p : ℝ≥0 × Ω ↦ (brownianStep B t N p.1 p.2 - B p.1 p.2) ^ 2)
        ((timeVolume 0 t).prod P) :=
      ((hB.memLp_uncurry_brownianStep t N).sub hBL).integrable_sq
    have hae : ∀ᵐ s ∂(timeVolume 0 t),
        ∫ ω, (brownianStep B t N s ω - B s ω) ^ 2 ∂P ≤ (t : ℝ) / N := by
      filter_upwards [ae_mem_Icc_timeVolume' 0 t, ae_ne_timeVolume 0 t t] with s hs hst
      obtain ⟨j, hj, hsj⟩ := exists_mem_Ico_uniformGrid hN (lt_of_le_of_ne hs.2 hst)
      have h1 : ∫ ω, (brownianStep B t N s ω - B s ω) ^ 2 ∂P =
          (s : ℝ) - uniformGrid t N j := by
        simp_rw [brownianStep_eq_of_mem B hj hsj]
        rw [← hB.integral_inc_sq hsj.1]
        congr 1
        funext ω
        ring
      have h2 : (s : ℝ) < uniformGrid t N (j + 1) := by exact_mod_cast hsj.2
      have h3 := coe_uniformGrid_succ_sub t N j
      rw [h1]
      linarith
    calc ∫ ω, ∫ s, (brownianStep B t N s ω - B s ω) ^ 2 ∂(timeVolume 0 t) ∂P
        = ∫ s, ∫ ω, (brownianStep B t N s ω - B s ω) ^ 2 ∂P ∂(timeVolume 0 t) :=
          integral_integral_swap (f := fun ω s ↦ (brownianStep B t N s ω - B s ω) ^ 2) hint.swap
      _ ≤ ∫ _s, (t : ℝ) / N ∂(timeVolume 0 t) :=
          integral_mono_ae hint.integral_prod_left (integrable_const _) hae
      _ = (t : ℝ) / N * (timeVolume 0 t).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have hlim : Tendsto (fun N : ℕ ↦ (t : ℝ) / N * (timeVolume 0 t).real Set.univ)
      atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).mul_const
      ((timeVolume 0 t).real Set.univ)
    rwa [zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ integral_nonneg fun ω ↦ integral_nonneg fun s ↦ sq_nonneg _)
    ((eventually_ne_atTop 0).mono hbound)

/-! ### Weighted squared increments: `(dB)² = dt` -/

/-- `E[(Z² - 1)²] = 2` for a standard Gaussian `Z`, from the orthogonality of the Hermite
polynomials, with `H₂(x) = x² - 1`. -/
private lemma integral_sq_sub_one_sq_gaussianReal :
    ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = 2 := by
  have hH : ∀ x : ℝ, Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := by
    intro x
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_one]
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.derivative_X, map_one]
    ring
  calc ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)
      = ∫ x, Polynomial.aeval x (Polynomial.hermite 2) *
          Polynomial.aeval x (Polynomial.hermite 2) ∂(gaussianReal 0 1) := by
        congr 1
        funext x
        rw [hH]
        ring
    _ = 2 := by
        rw [Upstream.integral_hermite_mul_hermite_gaussianReal]
        simp

/-- `E[(∑_i f_i)²] = ∑_i E[f_i²]` for square integrable `f_i` that are pairwise orthogonal. -/
private lemma integral_sq_sum_of_orthogonal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 P)
    (horth : ∀ i j, i < j → ∫ ω, f i ω * f j ω ∂P = 0) (N : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range N, f i ω) ^ 2 ∂P = ∑ i ∈ Finset.range N, ∫ ω, f i ω ^ 2 ∂P := by
  have hint : ∀ i j, Integrable (fun ω ↦ f i ω * f j ω) P :=
    fun i j ↦ (hf i).integrable_mul (hf j)
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum (Finset.range N)
    fun i _ ↦ integrable_finsetSum (Finset.range N) fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum (Finset.range N) fun j _ ↦ hint i j]
  refine Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ ?_
  rcases lt_or_gt_of_ne hji with h | h
  · rw [← horth j i h]
    congr 1
    funext ω
    ring
  · exact horth i j h

/-- `E[(∑_j a_j X_j)²] = ∑_j E[a_j²] E[X_j²]` when each `a_j` is bounded and
`ℱ_{τ_j}`-measurable, and each `X_j` is centred, square integrable, `ℱ_{τ_{j+1}}`-measurable and
independent of `ℱ_{τ_j}`: the terms `a_j X_j` are orthogonal. -/
lemma integral_sq_sum_mul_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → ℝ≥0}
    (hτ : Monotone τ) {a X : ℕ → Ω → ℝ} (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) {M : ℝ}
    (hab : ∀ j ω, |a j ω| ≤ M) (hXm : ∀ j, Measurable[ℱ (τ (j + 1))] (X j))
    (hX2 : ∀ j, MemLp (X j) 2 P) (hX0 : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hXind : ∀ j (Z : Ω → ℝ), Measurable[ℱ (τ j)] Z → Z ⟂ᵢ[P] X j) (N : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range N, a j ω * X j ω) ^ 2 ∂P =
      ∑ j ∈ Finset.range N, (∫ ω, a j ω ^ 2 ∂P) * ∫ ω, X j ω ^ 2 ∂P := by
  have ham' : ∀ j, Measurable (a j) := fun j ↦ (ham j).mono (ℱ.le _) le_rfl
  have hXm' : ∀ j, Measurable (X j) := fun j ↦ (hXm j).mono (ℱ.le _) le_rfl
  have hf : ∀ j, MemLp (fun ω ↦ a j ω * X j ω) 2 P := fun j ↦
    (memLp_top_of_bound (ham' j).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hab j ω)).fun_mul (hX2 j)
  have horth : ∀ i j, i < j → ∫ ω, a i ω * X i ω * (a j ω * X j ω) ∂P = 0 := by
    intro i j hij
    have hZ : Measurable[ℱ (τ j)] fun ω ↦ a i ω * X i ω * a j ω :=
      (((ham i).mono (ℱ.mono (hτ hij.le)) le_rfl).mul
        ((hXm i).mono (ℱ.mono (hτ (Nat.succ_le_of_lt hij))) le_rfl)).mul (ham j)
    calc ∫ ω, a i ω * X i ω * (a j ω * X j ω) ∂P
        = ∫ ω, a i ω * X i ω * a j ω * X j ω ∂P := by
          congr 1
          funext ω
          ring
      _ = (∫ ω, a i ω * X i ω * a j ω ∂P) * ∫ ω, X j ω ∂P :=
          (hXind j _ hZ).integral_fun_mul_eq_mul_integral
            (hZ.mono (ℱ.le _) le_rfl).aestronglyMeasurable (hXm' j).aestronglyMeasurable
      _ = 0 := by rw [hX0, mul_zero]
  have hdiag : ∀ j, ∫ ω, (a j ω * X j ω) ^ 2 ∂P =
      (∫ ω, a j ω ^ 2 ∂P) * ∫ ω, X j ω ^ 2 ∂P := by
    intro j
    have hind : (fun ω ↦ a j ω ^ 2) ⟂ᵢ[P] fun ω ↦ X j ω ^ 2 :=
      (hXind j _ ((ham j).pow_const 2)).comp measurable_id (measurable_id.pow_const 2)
    rw [← hind.integral_fun_mul_eq_mul_integral ((ham' j).pow_const 2).aestronglyMeasurable
      ((hXm' j).pow_const 2).aestronglyMeasurable]
    congr 1
    funext ω
    ring
  exact (integral_sq_sum_of_orthogonal (f := fun j ω ↦ a j ω * X j ω) hf horth N).trans
    (Finset.sum_congr rfl fun j _ ↦ hdiag j)

/-- If `E[f_N²] → 0` for square integrable `f_N`, then `f_N → 0` in `L²(P)`. -/
lemma tendsto_eLpNorm_of_tendsto_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ} (hf : ∀ N, MemLp (f N) 2 P)
    (h : Tendsto (fun N ↦ ∫ ω, f N ω ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (f N) 2 P) atTop (𝓝 0) := by
  have heq : ∀ N, ENNReal.ofReal ((∫ ω, f N ω ^ 2 ∂P) ^ (2⁻¹ : ℝ)) = eLpNorm (f N) 2 P := by
    intro N
    rw [(hf N).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have h2 := ENNReal.tendsto_ofReal (h.rpow_const (p := 2⁻¹) (Or.inr (by norm_num)))
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at h2
  exact h2.congr heq

section WeightedIncrements

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- The weighted quadratic variation identity, with `c = E[(Z² - 1)²]` for a standard Gaussian
`Z`: `E[(∑_j a_j (ΔB_j)² - ∑_j a_j Δτ_j)²] = ∑_j E[a_j²] (Δτ_j)² c`. -/
private lemma IsFilteredPreBrownianReal.integral_sq_sum_mul_sq_inc_sub_aux
    (hB : IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {a : ℕ → Ω → ℝ}
    (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) {M : ℝ} (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 -
        ∑ j ∈ Finset.range N, a j ω * ((τ (j + 1) : ℝ) - τ j)) ^ 2 ∂P =
      ∑ j ∈ Finset.range N, (∫ ω, a j ω ^ 2 ∂P) *
        (((τ (j + 1) : ℝ) - τ j) ^ 2 * ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hle : ∀ j, τ j ≤ τ (j + 1) := fun j ↦ hτ (Nat.le_succ j)
  have hXm : ∀ j, Measurable[ℱ (τ (j + 1))]
      fun ω ↦ (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 - ((τ (j + 1) : ℝ) - τ j) := fun j ↦
    (((hB.adapted _).sub ((hB.adapted _).mono (ℱ.mono (hle j)) le_rfl)).pow_const 2).sub_const _
  have hX2 : ∀ j, MemLp
      (fun ω ↦ (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 - ((τ (j + 1) : ℝ) - τ j)) 2 P :=
    fun j ↦ (hB.memLp_sq_inc' _ _).sub (memLp_const _)
  have hX0 : ∀ j,
      ∫ ω, ((B (τ (j + 1)) ω - B (τ j) ω) ^ 2 - ((τ (j + 1) : ℝ) - τ j)) ∂P = 0 := by
    intro j
    rw [integral_sub ((hB.memLp_sq_inc' _ _).integrable one_le_two) (integrable_const _),
      hB.integral_inc_sq (hle j)]
    simp
  have hXind : ∀ j (Z : Ω → ℝ), Measurable[ℱ (τ j)] Z →
      Z ⟂ᵢ[P] fun ω ↦ (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 - ((τ (j + 1) : ℝ) - τ j) :=
    fun j Z hZ ↦ (hB.indepFun_inc (hle j) hZ).comp measurable_id
      ((measurable_id.pow_const 2).sub_const ((τ (j + 1) : ℝ) - τ j))
  have hrw : ∀ ω, ∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 -
      ∑ j ∈ Finset.range N, a j ω * ((τ (j + 1) : ℝ) - τ j) =
        ∑ j ∈ Finset.range N,
          a j ω * ((B (τ (j + 1)) ω - B (τ j) ω) ^ 2 - ((τ (j + 1) : ℝ) - τ j)) := by
    intro ω
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  simp_rw [hrw]
  rw [integral_sq_sum_mul_of_indepFun hτ ham hab hXm hX2 hX0 hXind N]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hB.integral_sq_sq_inc_sub (hle j)]

end WeightedIncrements

/-- **The computation behind `(dB)² = dt`** (Øksendal, proof of Theorem 4.1.2): for a real
Brownian motion `B` for `ℱ`, times `τ_0 ≤ τ_1 ≤ ⋯`, and random variables `a_j` bounded by `M`,
each `ℱ_{τ_j}`-measurable,
`E[(∑_{j<N} a_j (ΔB_j)² - ∑_{j<N} a_j Δτ_j)²] = 2 ∑_{j<N} E[a_j²] (Δτ_j)²`,
where `ΔB_j = B_{τ_{j+1}} - B_{τ_j}` and `Δτ_j = τ_{j+1} - τ_j`. -/
theorem integral_sq_sum_mul_sq_inc_sub_sum_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {a : ℕ → Ω → ℝ}
    (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) {M : ℝ} (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 -
        ∑ j ∈ Finset.range N, a j ω * ((τ (j + 1) : ℝ) - τ j)) ^ 2 ∂P =
      2 * ∑ j ∈ Finset.range N, (∫ ω, a j ω ^ 2 ∂P) * ((τ (j + 1) : ℝ) - τ j) ^ 2 := by
  rw [hB.integral_sq_sum_mul_sq_inc_sub_aux hτ ham hab N, integral_sq_sub_one_sq_gaussianReal,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **`(dB)² = dt`** (Øksendal, (4.1.13), in the proof of Theorem 4.1.2): for a real Brownian
motion `B` for `ℱ`, the uniform partitions `t_j = j t / N` of `[0, t]`, and random variables
`a_{N,j}` bounded by a common `M`, each `ℱ_{t_j}`-measurable,
`∑_j a_{N,j} (B_{t_{j+1}} - B_{t_j})² - ∑_j a_{N,j} (t_{j+1} - t_j) → 0` in `L²(P)`. -/
theorem tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {a : ℕ → ℕ → Ω → ℝ}
    (ham : ∀ N j : ℕ, Measurable[ℱ ((j : ℝ≥0) * t / N)] (a N j)) {M : ℝ}
    (hab : ∀ N j ω, |a N j ω| ≤ M) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦
        ∑ j ∈ Finset.range N, a N j ω *
          (B (((j + 1 : ℕ) : ℝ≥0) * t / N) ω - B ((j : ℝ≥0) * t / N) ω) ^ 2 -
        ∑ j ∈ Finset.range N, a N j ω * ((t : ℝ) / N)) 2 P) atTop (𝓝 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have haL : ∀ N j, ∀ p : ℝ≥0∞, MemLp (a N j) p P := fun N j p ↦
    MemLp.of_bound ((ham N j).mono (ℱ.le _) le_rfl).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hab N j ω)
  have ha2 : ∀ N j, ∫ ω, a N j ω ^ 2 ∂P ≤ M ^ 2 := by
    intro N j
    calc ∫ ω, a N j ω ^ 2 ∂P ≤ ∫ _ω, M ^ 2 ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω ↦ by
              nlinarith [abs_nonneg (a N j ω), sq_abs (a N j ω), hab N j ω])
      _ = M ^ 2 := by simp
  have hbound : ∀ N : ℕ, N ≠ 0 → ∫ ω, (∑ j ∈ Finset.range N, a N j ω *
          (B (((j + 1 : ℕ) : ℝ≥0) * t / N) ω - B ((j : ℝ≥0) * t / N) ω) ^ 2 -
        ∑ j ∈ Finset.range N, a N j ω * ((t : ℝ) / N)) ^ 2 ∂P ≤
          2 * M ^ 2 * (t : ℝ) ^ 2 / N := by
    intro N hN
    have h := integral_sq_sum_mul_sq_inc_sub_sum_mul hB (uniformGrid_mono t N) (a := a N)
      (fun j ↦ ham N j) (fun j ω ↦ hab N j ω) N
    simp only [coe_uniformGrid_succ_sub] at h
    refine h.trans_le ?_
    calc 2 * ∑ j ∈ Finset.range N, (∫ ω, a N j ω ^ 2 ∂P) * ((t : ℝ) / N) ^ 2
        ≤ 2 * ∑ j ∈ Finset.range N, M ^ 2 * ((t : ℝ) / N) ^ 2 := by
          gcongr with j hj
          exact ha2 N j
      _ = 2 * M ^ 2 * (t : ℝ) ^ 2 / N := by
          have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  refine tendsto_eLpNorm_of_tendsto_integral_sq (fun N ↦ ?_) ?_
  · exact (memLp_finsetSum (Finset.range N) fun j _ ↦
      (haL N j ⊤).fun_mul (hB.memLp_sq_inc' _ _)).sub
      (memLp_finsetSum (Finset.range N) fun j _ ↦ (haL N j 2).mul_const _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (2 * M ^ 2 * (t : ℝ) ^ 2))
      (Eventually.of_forall fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _)
      ((eventually_ne_atTop 0).mono hbound)

end AnalysisBase.Stochastic
