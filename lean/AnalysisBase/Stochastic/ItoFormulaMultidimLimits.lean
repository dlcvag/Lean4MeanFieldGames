/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianCrossVariation
import AnalysisBase.Stochastic.ItoFormulaApprox
import AnalysisBase.Stochastic.ItoFormulaLimits
import AnalysisBase.Stochastic.ItoIntegralWLinear

/-!
# Limits in probability along partitions, for the general Itô formula

Øksendal, *Stochastic Differential Equations*, Theorem 4.2.1 (the general Itô formula), computes
with the rules `dB_l dB_l' = δ_ll' dt` for the coordinates of an `m`-dimensional Brownian motion
`B`. Along partitions `0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` of `[0, t]` whose mesh tends to `0`, the
second-order terms of the Taylor expansion of `g(t, X_t)` are sums
`∑_j ∑_{l, l'} c_ll'(j) ΔB_l(j) ΔB_l'(j)`, with bounded weights `c_ll'(j)` that are
`ℱ_{τ_j}`-measurable. This file shows that they differ from `∑_j ∑_l c_ll(j) Δτ_j` by a quantity
that tends to `0` in probability: on the diagonal this is the rule `(dB_l)² = dt`
(`tendstoInMeasure_sum_mul_sq_inc_sub_of_mesh`, for the coordinate `B_l`), and off the diagonal
the rule `dB_l dB_l' = 0` (`tendstoInMeasure_sum_mul_inc_mul_inc_of_mesh`). It also identifies
the limit of the left-point sums of the first-order terms. It is the `m`-dimensional analogue of
`ItoFormulaLimits`.

## Main results

* `AnalysisBase.Stochastic.tendstoInMeasure_sum_sum_mul_inc_mul_inc_sub_of_mesh`:
  `∑_j ∑_{l, l'} c_ll'(j) ΔB_l(j) ΔB_l'(j) - ∑_j ∑_l c_ll(j) Δτ_j → 0` in probability.
* `AnalysisBase.Stochastic.tendstoInMeasure_sum_sum_mul_inc_itoIntegralW`: the left-point sums
  `∑_j ∑_l (∑_i h_i(τ_j) v_il(τ_j)) ΔB_l(j)` tend in probability to
  `∑_l ∫_0^t ∑_i h_i v_il dB_l`, for `h_i` continuous in time and bounded and `v_il` bounded and
  constant on each cell of the partitions. The integrand of coordinate `l` is a sum, so this uses
  the linearity of the integral (`itoIntegralW_finset_sum_ae`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}

/-- The double sum over `l` and `l'`, with the diagonal correction, is a sum of the terms for
each pair `(l, l')`. -/
private lemma sum_sum_mul_inc_mul_inc_sub_eq (n : ℕ) (c : ℕ → Fin m → Fin m → ℝ)
    (d : ℕ → Fin m → ℝ) (e : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ l, ∑ l', c j l l' * (d j l * d j l') -
        ∑ j ∈ Finset.range n, ∑ l, c j l l * e j =
      ∑ l, ∑ l', ∑ j ∈ Finset.range n,
        c j l l' * (d j l * d j l' - if l = l' then e j else 0) := by
  have h1 : ∑ j ∈ Finset.range n, ∑ l, ∑ l', c j l l' * (d j l * d j l') =
      ∑ l, ∑ l', ∑ j ∈ Finset.range n, c j l l' * (d j l * d j l') := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  have h2 : ∑ j ∈ Finset.range n, ∑ l, c j l l * e j =
      ∑ l, ∑ l', ∑ j ∈ Finset.range n, c j l l' * (if l = l' then e j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The rule `dB_l dB_l' = δ_ll' dt`, with matrix weights, in probability** (Øksendal,
Theorem 4.2.1): for an `m`-dimensional Brownian motion `B` for `ℱ`, partitions
`0 = τ_{N,0} ≤ τ_{N,1} ≤ ⋯ ≤ τ_{N,K_N} = t` of `[0, t]` whose mesh tends to `0`, and random
variables `c_ll'(N, j)` bounded by a common `C`, each `ℱ_{τ_{N,j}}`-measurable,
`∑_j ∑_{l, l'} c_ll'(N, j) ΔB_l(j) ΔB_l'(j) - ∑_j ∑_l c_ll(N, j) Δτ_j → 0` in probability, where
`ΔB_l(j) = B_l(τ_{N,j+1}) - B_l(τ_{N,j})` and `Δτ_j = τ_{N,j+1} - τ_{N,j}`. -/
theorem tendstoInMeasure_sum_sum_mul_inc_mul_inc_sub_of_mesh
    (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    (c : ℕ → ℕ → Fin m → Fin m → Ω → ℝ) (hcm : ∀ N j l l', Measurable[ℱ (τ N j)] (c N j l l'))
    (C : ℝ) (hcb : ∀ N j l l' ω, |c N j l l' ω| ≤ C) :
    TendstoInMeasure P (fun N ω ↦
      ∑ j ∈ Finset.range (K N), ∑ l, ∑ l', c N j l l' ω *
          ((B (τ N (j + 1)) ω l - B (τ N j) ω l) * (B (τ N (j + 1)) ω l' - B (τ N j) ω l')) -
        ∑ j ∈ Finset.range (K N), ∑ l, c N j l l ω * ((τ N (j + 1) : ℝ) - τ N j)) atTop 0 := by
  have hterm : ∀ l l' : Fin m, TendstoInMeasure P (fun N ω ↦ ∑ j ∈ Finset.range (K N),
      c N j l l' ω * ((B (τ N (j + 1)) ω l - B (τ N j) ω l) *
        (B (τ N (j + 1)) ω l' - B (τ N j) ω l') -
          if l = l' then ((τ N (j + 1) : ℝ) - τ N j) else 0)) atTop 0 := by
    intro l l'
    by_cases hll' : l = l'
    · subst hll'
      have h := tendstoInMeasure_sum_mul_sq_inc_sub_of_mesh
        (hB.isFilteredPreBrownianReal_coord l) hτ hτ0 hτK hmesh (fun N j ↦ c N j l l)
        (fun N j ↦ hcm N j l l) C fun N j ω ↦ hcb N j l l ω
      refine h.congr_left fun N ↦ ae_of_all _ fun ω ↦ ?_
      simp only [ite_true, mul_sub, Finset.sum_sub_distrib, sq]
    · have h := tendstoInMeasure_sum_mul_inc_mul_inc_of_mesh hB hll' hτ hτ0 hτK hmesh
        (fun N j ↦ c N j l l') (fun N j ↦ hcm N j l l') C fun N j ω ↦ hcb N j l l' ω
      refine h.congr_left fun N ↦ ae_of_all _ fun ω ↦ ?_
      simp only [hll', ite_false, sub_zero]
  have h := tendstoInMeasure_finset_sum Finset.univ fun l _ ↦
    tendstoInMeasure_finset_sum Finset.univ fun l' _ ↦ hterm l l'
  simp only [Pi.zero_apply, Finset.sum_const_zero] at h
  refine h.congr_left fun N ↦ ae_of_all _ fun ω ↦ ?_
  exact (sum_sum_mul_inc_mul_inc_sub_eq (K N) (fun j l l' ↦ c N j l l' ω)
    (fun j l ↦ B (τ N (j + 1)) ω l - B (τ N j) ω l)
    (fun j ↦ (τ N (j + 1) : ℝ) - τ N j)).symm

/-- A jointly measurable adapted process bounded on `[0, t]` is in the class `W(0, t)`. -/
private lemma mem_itoClassW_of_abs_le {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f))
    (hfa : Adapted ℱ f) {C : ℝ} (hC : ∀ s ω, s ≤ t → |f s ω| ≤ C) : f ∈ itoClassW ℱ P 0 t := by
  refine ⟨hfm, hfa, ae_of_all _ fun ω ↦ ?_⟩
  calc ∫⁻ s, ENNReal.ofReal (f s ω ^ 2) ∂(timeVolume 0 t)
      ≤ ∫⁻ _, ENNReal.ofReal (C ^ 2) ∂(timeVolume 0 t) := by
        refine lintegral_mono_ae
          ((ae_restrict_mem measurableSet_Icc : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t).mono
            fun s hs ↦ ?_)
        have h := abs_le.1 (hC s ω hs.2)
        exact ENNReal.ofReal_le_ofReal (sq_le_sq' h.1 h.2)
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- **The left-point sums of the first-order terms converge to the Itô integrals** (Øksendal,
Theorem 4.2.1): for an `m`-dimensional Brownian motion `B` for `ℱ`, partitions of `[0, t]` whose
mesh tends to `0`, processes `h_i` that are jointly measurable, adapted, bounded on `[0, t]` and
almost surely continuous on `[0, t]`, and processes `v_il` that are jointly measurable, adapted,
bounded and constant on each cell `[τ_{N,j}, τ_{N,j+1})`, the sums
`∑_j ∑_l (∑_i h_i(τ_j) v_il(τ_j)) (B_l(τ_{j+1}) - B_l(τ_j))` tend in probability to
`∑_l ∫_0^t ∑_i h_i v_il dB_l`. -/
theorem tendstoInMeasure_sum_sum_mul_inc_itoIntegralW (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {n : ℕ} {h : Fin n → ℝ≥0 → Ω → ℝ} (hhm : ∀ i, Measurable (Function.uncurry (h i)))
    (hha : ∀ i, Adapted ℱ (h i))
    (hhc : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ h i s ω) (Set.Icc 0 t)) {D : ℝ}
    (hhD : ∀ i s ω, s ≤ t → |h i s ω| ≤ D)
    {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} (hvm : ∀ i l, Measurable (Function.uncurry (v i l)))
    (hva : ∀ i l, Adapted ℱ (v i l)) {M : ℝ} (hvM : ∀ i l s ω, |v i l s ω| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), ∀ i l,
      v i l s = v i l (τ N j)) :
    TendstoInMeasure P (fun N ω ↦ ∑ j ∈ Finset.range (K N), ∑ l,
        (∑ i, h i (τ N j) ω * v i l (τ N j) ω) * (B (τ N (j + 1)) ω l - B (τ N j) ω l)) atTop
      (fun ω ↦ ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, h i s ω * v i l s ω) ω) := by
  have hil : ∀ l i, TendstoInMeasure P (fun N ω ↦ ∑ j ∈ Finset.range (K N),
      h i (τ N j) ω * v i l (τ N j) ω * (B (τ N (j + 1)) ω l - B (τ N j) ω l)) atTop
      (itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t (fun s ω ↦ h i s ω * v i l s ω)) := fun l i ↦
    tendstoInMeasure_sum_mul_inc_itoIntegralW (hB.isFilteredPreBrownianReal_coord l) hτ hτ0 hτK
      hmesh (hhm i) (hha i) (hhc i) (hhD i) (hvm i l) (hva i l) (hvM i l)
      fun N j hj s hs ↦ hvτ N j hj s hs i l
  have hsum := tendstoInMeasure_finset_sum Finset.univ fun l _ ↦
    tendstoInMeasure_finset_sum Finset.univ fun i _ ↦ hil l i
  have hW : ∀ i l, (fun s ω ↦ h i s ω * v i l s ω) ∈ itoClassW ℱ P 0 t := fun i l ↦
    mem_itoClassW_of_abs_le ((hhm i).mul (hvm i l)) (fun s ↦ (hha i s).mul (hva i l s))
      (C := D * M) fun s ω hs ↦ by
        rw [abs_mul]
        exact mul_le_mul (hhD i s ω hs) (hvM i l s ω) (abs_nonneg _)
          ((abs_nonneg _).trans (hhD i s ω hs))
  have hlin : ∀ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
      (fun s ω ↦ ∑ i, h i s ω * v i l s ω) =ᵐ[P] fun ω ↦
        ∑ i, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t (fun s ω ↦ h i s ω * v i l s ω) ω :=
    fun l ↦ itoIntegralW_finset_sum_ae (hB.isFilteredPreBrownianReal_coord l) zero_le
      Finset.univ fun i _ ↦ hW i l
  refine (hsum.congr_right ?_).congr_left fun N ↦ ae_of_all _ fun ω ↦ ?_
  · filter_upwards [ae_all_iff.2 hlin] with ω hω
    exact Finset.sum_congr rfl fun l _ ↦ (hω l).symm
  · simp only [Finset.sum_mul]
    calc ∑ l, ∑ i, ∑ j ∈ Finset.range (K N),
          h i (τ N j) ω * v i l (τ N j) ω * (B (τ N (j + 1)) ω l - B (τ N j) ω l)
        = ∑ l, ∑ j ∈ Finset.range (K N), ∑ i,
          h i (τ N j) ω * v i l (τ N j) ω * (B (τ N (j + 1)) ω l - B (τ N j) ω l) :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm

end AnalysisBase.Stochastic
