/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianQuadraticVariation

/-!
# The cross term `dt · dB = 0`

Øksendal, *Stochastic Differential Equations*, in the proof of Theorem 4.1.2 (the Itô formula),
shows that the cross term `∑_j a_j Δt_j ΔB_j` tends to `0` in `L²(P)`, for bounded random
variables `a_j`, each `ℱ_{t_j}`-measurable:
`E[(∑_j a_j Δt_j ΔB_j)²] = ∑_j E[a_j²] (Δt_j)³ → 0` as `Δt_j → 0`. The terms `a_j Δt_j ΔB_j` are
orthogonal in `L²(P)`, since `Δt_j ΔB_j` is centred and independent of `ℱ_{t_j}`
(`AnalysisBase.Stochastic.integral_sq_sum_mul_of_indepFun`), and `E[(Δt_j ΔB_j)²] = (Δt_j)³`.

## Main results

* `AnalysisBase.Stochastic.integral_sq_sum_mul_mul_inc`:
  `E[(∑_j a_j Δτ_j ΔB_j)²] = ∑_j E[a_j²] (Δτ_j)³`.
* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_mul_inc`: `dt · dB = 0`,
  `∑_j a_j Δt_j ΔB_j → 0` in `L²(P)` along the uniform partitions of `[0, t]`.
-/

namespace AnalysisBase.Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The uniform grid is monotone. -/
private lemma uniformGrid_monotone_aux (t : ℝ≥0) (N : ℕ) : Monotone (uniformGrid t N) := by
  intro j k hjk
  unfold uniformGrid
  gcongr

/-- The cells of the uniform grid have length `t / N`. -/
private lemma coe_uniformGrid_succ_sub_aux (t : ℝ≥0) (N j : ℕ) :
    ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ) - uniformGrid t N j = (t : ℝ) / N := by
  push_cast [uniformGrid]
  ring

/-- **The cross term `dt · dB`** (Øksendal, proof of Theorem 4.1.2): for a real Brownian motion `B`
for `ℱ`, times `τ_0 ≤ τ_1 ≤ ⋯`, and random variables `a_j` bounded by `M`, each
`ℱ_{τ_j}`-measurable, `E[(∑_{j<N} a_j Δτ_j ΔB_j)²] = ∑_{j<N} E[a_j²] (Δτ_j)³`, where
`ΔB_j = B_{τ_{j+1}} - B_{τ_j}` and `Δτ_j = τ_{j+1} - τ_j`. -/
theorem integral_sq_sum_mul_mul_inc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {a : ℕ → Ω → ℝ}
    (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) {M : ℝ} (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range N,
        a j ω * ((τ (j + 1) : ℝ) - τ j) * (B (τ (j + 1)) ω - B (τ j) ω)) ^ 2 ∂P =
      ∑ j ∈ Finset.range N, (∫ ω, a j ω ^ 2 ∂P) * ((τ (j + 1) : ℝ) - τ j) ^ 3 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hle : ∀ j, τ j ≤ τ (j + 1) := fun j ↦ hτ (Nat.le_succ j)
  have hXm : ∀ j, Measurable[ℱ (τ (j + 1))]
      fun ω ↦ ((τ (j + 1) : ℝ) - τ j) * (B (τ (j + 1)) ω - B (τ j) ω) := fun j ↦
    ((hB.adapted _).sub ((hB.adapted _).mono (ℱ.mono (hle j)) le_rfl)).const_mul _
  have hX2 : ∀ j,
      MemLp (fun ω ↦ ((τ (j + 1) : ℝ) - τ j) * (B (τ (j + 1)) ω - B (τ j) ω)) 2 P :=
    fun j ↦ (hB.memLp_inc _ _).const_mul _
  have hX0 : ∀ j, ∫ ω, ((τ (j + 1) : ℝ) - τ j) * (B (τ (j + 1)) ω - B (τ j) ω) ∂P = 0 := by
    intro j
    rw [integral_const_mul, integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, sub_zero, mul_zero]
  have hXind : ∀ j (Z : Ω → ℝ), Measurable[ℱ (τ j)] Z →
      Z ⟂ᵢ[P] fun ω ↦ ((τ (j + 1) : ℝ) - τ j) * (B (τ (j + 1)) ω - B (τ j) ω) :=
    fun j Z hZ ↦ (hB.indepFun_inc (hle j) hZ).comp measurable_id
      (measurable_const_mul ((τ (j + 1) : ℝ) - τ j))
  calc ∫ ω, (∑ j ∈ Finset.range N,
        a j ω * ((τ (j + 1) : ℝ) - τ j) * (B (τ (j + 1)) ω - B (τ j) ω)) ^ 2 ∂P
      = ∫ ω, (∑ j ∈ Finset.range N,
          a j ω * (((τ (j + 1) : ℝ) - τ j) * (B (τ (j + 1)) ω - B (τ j) ω))) ^ 2 ∂P := by
        simp_rw [mul_assoc]
    _ = ∑ j ∈ Finset.range N, (∫ ω, a j ω ^ 2 ∂P) *
          ∫ ω, (((τ (j + 1) : ℝ) - τ j) * (B (τ (j + 1)) ω - B (τ j) ω)) ^ 2 ∂P :=
        integral_sq_sum_mul_of_indepFun hτ ham hab hXm hX2 hX0 hXind N
    _ = ∑ j ∈ Finset.range N, (∫ ω, a j ω ^ 2 ∂P) * ((τ (j + 1) : ℝ) - τ j) ^ 3 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_pow]
        rw [integral_const_mul, hB.integral_inc_sq (hle j)]
        ring

/-- **`dt · dB = 0`** (Øksendal, proof of Theorem 4.1.2): for a real Brownian motion `B` for `ℱ`,
the uniform partitions `t_j = j t / N` of `[0, t]`, and random variables `a_{N,j}` bounded by a
common `M`, each `ℱ_{t_j}`-measurable, `∑_j a_{N,j} (t_{j+1} - t_j) (B_{t_{j+1}} - B_{t_j}) → 0` in
`L²(P)`. -/
theorem tendsto_eLpNorm_sum_mul_mul_inc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {a : ℕ → ℕ → Ω → ℝ}
    (ham : ∀ N j : ℕ, Measurable[ℱ ((j : ℝ≥0) * t / N)] (a N j)) {M : ℝ}
    (hab : ∀ N j ω, |a N j ω| ≤ M) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ ∑ j ∈ Finset.range N,
        a N j ω * ((t : ℝ) / N) *
          (B (((j + 1 : ℕ) : ℝ≥0) * t / N) ω - B ((j : ℝ≥0) * t / N) ω)) 2 P) atTop (𝓝 0) := by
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
  have hbound : ∀ N : ℕ, N ≠ 0 → ∫ ω, (∑ j ∈ Finset.range N, a N j ω * ((t : ℝ) / N) *
          (B (((j + 1 : ℕ) : ℝ≥0) * t / N) ω - B ((j : ℝ≥0) * t / N) ω)) ^ 2 ∂P ≤
          M ^ 2 * (t : ℝ) ^ 3 / N * (1 / N) := by
    intro N hN
    have h := integral_sq_sum_mul_mul_inc hB (uniformGrid_monotone_aux t N) (a := a N)
      (fun j ↦ ham N j) (fun j ω ↦ hab N j ω) N
    simp only [coe_uniformGrid_succ_sub_aux] at h
    refine h.trans_le ?_
    calc ∑ j ∈ Finset.range N, (∫ ω, a N j ω ^ 2 ∂P) * ((t : ℝ) / N) ^ 3
        ≤ ∑ j ∈ Finset.range N, M ^ 2 * ((t : ℝ) / N) ^ 3 := by
          gcongr with j hj
          exact ha2 N j
      _ = M ^ 2 * (t : ℝ) ^ 3 / N * (1 / N) := by
          have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  refine tendsto_eLpNorm_of_tendsto_integral_sq (fun N ↦ ?_) ?_
  · exact memLp_finsetSum (Finset.range N) fun j _ ↦
      ((haL N j ⊤).mul_const _).fun_mul (hB.memLp_inc _ _)
  · have hlim := (tendsto_const_div_atTop_nhds_zero_nat (M ^ 2 * (t : ℝ) ^ 3)).mul
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _)
      ((eventually_ne_atTop 0).mono hbound)

end AnalysisBase.Stochastic
