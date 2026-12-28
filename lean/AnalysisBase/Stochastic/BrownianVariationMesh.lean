/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianCrossTerm

/-!
# `(dB)² = dt` and `dt · dB = 0` as the mesh tends to `0`

Øksendal, *Stochastic Differential Equations*, in the proof of Theorem 4.1.2 (the Itô formula),
lets the mesh `max_j Δt_j` of partitions `0 = t_0 ≤ t_1 ≤ ⋯ ≤ t_K = t` of `[0, t]` tend to `0`.
For bounded random variables `a_j`, each `ℱ_{t_j}`-measurable, the identities
`E[(∑_j a_j (ΔB_j)² - ∑_j a_j Δt_j)²] = 2 ∑_j E[a_j²] (Δt_j)²` and
`E[(∑_j a_j Δt_j ΔB_j)²] = ∑_j E[a_j²] (Δt_j)³` bound these by `2 M² m t` and `M² m² t`, where `M`
bounds the `a_j` and `m` is the mesh, since the `Δt_j` add up to `t`.

## Main results

* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh`: `(dB_t)² = dt`
  (4.1.13), `∑_j a_j (ΔB_j)² - ∑_j a_j Δt_j → 0` in `L²(P)` as the mesh tends to `0`.
* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_mul_inc_of_mesh`: `dt · dB = 0`,
  `∑_j a_j Δt_j ΔB_j → 0` in `L²(P)` as the mesh tends to `0`.
-/

namespace AnalysisBase.Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The cells of a partition are nonnegative and at most its mesh. -/
private lemma coe_sub_le_mesh {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {K j : ℕ}
    (hj : j ∈ Finset.range K) :
    0 ≤ (τ (j + 1) : ℝ) - τ j ∧
      (τ (j + 1) : ℝ) - τ j ≤ (((Finset.range K).sup fun j ↦ τ (j + 1) - τ j : ℝ≥0) : ℝ) := by
  have hle : τ j ≤ τ (j + 1) := hτ (Nat.le_succ j)
  refine ⟨sub_nonneg.2 (by exact_mod_cast hle), ?_⟩
  rw [← NNReal.coe_sub hle]
  exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j ↦ τ (j + 1) - τ j) hj)

/-- The cells of a partition of `[0, t]` add up to `t`. -/
private lemma sum_coe_sub_eq_of_partition {τ : ℕ → ℝ≥0} {K : ℕ} {t : ℝ≥0} (hτ0 : τ 0 = 0)
    (hτK : τ K = t) : ∑ j ∈ Finset.range K, ((τ (j + 1) : ℝ) - τ j) = t :=
  (Finset.sum_range_sub (fun j ↦ (τ j : ℝ)) K).trans (by simp [hτK, hτ0])

/-- The square of an increment of the Brownian motion is square integrable. -/
private lemma IsFilteredPreBrownianReal.memLp_sq_inc_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (u w : ℝ≥0) :
    MemLp (fun ω ↦ (B w ω - B u ω) ^ 2) 2 P := by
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

/-- A random variable bounded by `M` has mean square at most `M²`. -/
private lemma integral_sq_le_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ} (hf : ∀ ω, |f ω| ≤ M) :
    ∫ ω, f ω ^ 2 ∂P ≤ M ^ 2 := by
  calc ∫ ω, f ω ^ 2 ∂P ≤ ∫ _ω, M ^ 2 ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
          (integrable_const _) (Eventually.of_forall fun ω ↦ by
            nlinarith [abs_nonneg (f ω), sq_abs (f ω), hf ω])
    _ = M ^ 2 := by simp

/-- **`(dB)² = dt` as the mesh tends to `0`** (Øksendal, (4.1.13), in the proof of Theorem 4.1.2):
for a real Brownian motion `B` for `ℱ`, partitions `0 = τ_{N,0} ≤ τ_{N,1} ≤ ⋯ ≤ τ_{N,K_N} = t` of
`[0, t]` whose mesh tends to `0`, and random variables `a_{N,j}` bounded by a common `M`, each
`ℱ_{τ_{N,j}}`-measurable, `∑_j a_{N,j} (ΔB_j)² - ∑_j a_{N,j} Δτ_j → 0` in `L²(P)`. -/
theorem tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {τ : ℕ → ℕ → ℝ≥0} {K : ℕ → ℕ}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {a : ℕ → ℕ → Ω → ℝ} (ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j)) {M : ℝ}
    (hab : ∀ N j ω, |a N j ω| ≤ M) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦
        ∑ j ∈ Finset.range (K N), a N j ω * (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∑ j ∈ Finset.range (K N), a N j ω * ((τ N (j + 1) : ℝ) - τ N j)) 2 P) atTop (𝓝 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have haL : ∀ N j, ∀ p : ℝ≥0∞, MemLp (a N j) p P := fun N j p ↦
    MemLp.of_bound ((ham N j).mono (ℱ.le _) le_rfl).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hab N j ω)
  have hmesh' := NNReal.tendsto_coe.2 hmesh
  rw [NNReal.coe_zero] at hmesh'
  have hlim := hmesh'.const_mul (2 * M ^ 2 * (t : ℝ))
  rw [mul_zero] at hlim
  have hbound : ∀ N, ∫ ω, (∑ j ∈ Finset.range (K N),
      a N j ω * (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∑ j ∈ Finset.range (K N), a N j ω * ((τ N (j + 1) : ℝ) - τ N j)) ^ 2 ∂P ≤
        2 * M ^ 2 * (t : ℝ) *
          (((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) := by
    intro N
    rw [integral_sq_sum_mul_sq_inc_sub_sum_mul hB (hτ N) (ham N) (hab N) (K N)]
    calc 2 * ∑ j ∈ Finset.range (K N), (∫ ω, a N j ω ^ 2 ∂P) * ((τ N (j + 1) : ℝ) - τ N j) ^ 2
        ≤ 2 * ∑ j ∈ Finset.range (K N), M ^ 2 *
            ((((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) *
              ((τ N (j + 1) : ℝ) - τ N j)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
          obtain ⟨h0, h1⟩ := coe_sub_le_mesh (hτ N) hj
          exact mul_le_mul (integral_sq_le_of_abs_le (hab N j))
            (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]) (sq_nonneg _) (sq_nonneg _)
      _ = 2 * M ^ 2 * (t : ℝ) *
            (((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, sum_coe_sub_eq_of_partition (hτ0 N) (hτK N)]
          ring
  refine tendsto_eLpNorm_of_tendsto_integral_sq (fun N ↦ ?_) ?_
  · exact (memLp_finsetSum (Finset.range (K N)) fun j _ ↦
      (haL N j ⊤).fun_mul (hB.memLp_sq_inc_aux _ _)).sub
      (memLp_finsetSum (Finset.range (K N)) fun j _ ↦ (haL N j 2).mul_const _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _)
      (Eventually.of_forall hbound)

/-- **`dt · dB = 0` as the mesh tends to `0`** (Øksendal, proof of Theorem 4.1.2): for a real
Brownian motion `B` for `ℱ`, partitions `0 = τ_{N,0} ≤ τ_{N,1} ≤ ⋯ ≤ τ_{N,K_N} = t` of `[0, t]`
whose mesh tends to `0`, and random variables `a_{N,j}` bounded by a common `M`, each
`ℱ_{τ_{N,j}}`-measurable, `∑_j a_{N,j} Δτ_j ΔB_j → 0` in `L²(P)`. -/
theorem tendsto_eLpNorm_sum_mul_mul_inc_of_mesh {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {τ : ℕ → ℕ → ℝ≥0} {K : ℕ → ℕ}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {a : ℕ → ℕ → Ω → ℝ} (ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j)) {M : ℝ}
    (hab : ∀ N j ω, |a N j ω| ≤ M) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ ∑ j ∈ Finset.range (K N),
        a N j ω * ((τ N (j + 1) : ℝ) - τ N j) * (B (τ N (j + 1)) ω - B (τ N j) ω)) 2 P)
      atTop (𝓝 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have haL : ∀ N j, ∀ p : ℝ≥0∞, MemLp (a N j) p P := fun N j p ↦
    MemLp.of_bound ((ham N j).mono (ℱ.le _) le_rfl).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hab N j ω)
  have hmesh' := NNReal.tendsto_coe.2 hmesh
  rw [NNReal.coe_zero] at hmesh'
  have hlim := (hmesh'.pow 2).const_mul (M ^ 2 * (t : ℝ))
  rw [show ((0 : ℝ) ^ 2) = 0 by norm_num, mul_zero] at hlim
  have hbound : ∀ N, ∫ ω, (∑ j ∈ Finset.range (K N),
      a N j ω * ((τ N (j + 1) : ℝ) - τ N j) * (B (τ N (j + 1)) ω - B (τ N j) ω)) ^ 2 ∂P ≤
        M ^ 2 * (t : ℝ) *
          (((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) ^ 2 := by
    intro N
    rw [integral_sq_sum_mul_mul_inc hB (hτ N) (ham N) (hab N) (K N)]
    calc ∑ j ∈ Finset.range (K N), (∫ ω, a N j ω ^ 2 ∂P) * ((τ N (j + 1) : ℝ) - τ N j) ^ 3
        ≤ ∑ j ∈ Finset.range (K N), M ^ 2 *
            ((((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) ^ 2 *
              ((τ N (j + 1) : ℝ) - τ N j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨h0, h1⟩ := coe_sub_le_mesh (hτ N) hj
          have h3 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (add_nonneg h0 (h0.trans h1))
          exact mul_le_mul (integral_sq_le_of_abs_le (hab N j)) (by nlinarith [h3])
            (pow_nonneg h0 3) (sq_nonneg _)
      _ = M ^ 2 * (t : ℝ) *
            (((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, sum_coe_sub_eq_of_partition (hτ0 N) (hτK N)]
          ring
  refine tendsto_eLpNorm_of_tendsto_integral_sq (fun N ↦ ?_) ?_
  · exact memLp_finsetSum (Finset.range (K N)) fun j _ ↦
      ((haL N j ⊤).mul_const _).fun_mul (hB.memLp_inc _ _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _)
      (Eventually.of_forall hbound)

end AnalysisBase.Stochastic
