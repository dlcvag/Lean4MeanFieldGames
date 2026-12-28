/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.KernelMollify
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RecoveryConvolution
import Papers.AshrafyanGomes2026.RecoveryMollify
import Papers.AshrafyanGomes2026.RecoveryAux

/-!
# Theorem 5.5: a `W^{1,1}` function with compact support in `Ω` is in `W^{1,1}_0(Ω)`

"Every summand belongs to `W^{1,1}_0(Ω)`, since it belongs to `W^{1,1}(Ω)` and has compact support
in `Ω`" (line 1480). Proof: the mollifications `molU Ω u n` are test functions for large `n`, and
converge to `u` in `W^{1,1}`, since the derivative of `molU Ω u n` is `molU Ω a n`
(`partials_molU`) where the ball lies in `Ω`, and both vanish elsewhere.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal Pointwise

variable {Ω : Set (ℝ × ℝ)}

theorem exists_good2 (hΩ : IsOpen Ω) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, closedBall x (2 / ((n : ℝ) + 1)) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨N, fun n hn x hx => ?_⟩
  refine (closedBall_subset_cthickening hx _).trans ((cthickening_mono ?_ _).trans hsub)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  calc 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    _ ≤ 2 * (1 / ((N : ℝ) + 1)) := by gcongr
    _ ≤ δ := by linarith

theorem molU_eq_zero_off {K : Set (ℝ × ℝ)} {v : ℝ × ℝ → ℝ} (hv : ∀ p, p ∉ K → v p = 0) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∉ K + closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1))) :
    molU Ω v n p = 0 := by
  by_contra h
  apply hp
  have := support_convolution_subset (lsmul ℝ ℝ) (μ := volume) (Function.mem_support.mpr h)
  obtain ⟨x, hx, a, ha, rfl⟩ := this
  refine ⟨x, ?_, a, ?_, rfl⟩
  · by_contra hxK
    apply hx
    simp only [Set.indicator, hv x hxK, ite_self]
  · have h2 := mol_props.2.1 n (subset_tsupport _ ha)
    exact h2

theorem memW110_of_compact (hΩ : IsOpen Ω) {u a₁ a₂ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω)
    (h₁ : IntegrableOn a₁ Ω) (h₂ : IntegrableOn a₂ Ω) (hg : HasWeakGrad Ω u a₁ a₂)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hu0 : ∀ p, p ∉ K → u p = 0)
    (h10 : ∀ p, p ∉ K → a₁ p = 0) (h20 : ∀ p, p ∉ K → a₂ p = 0) : MemW110 Ω u := by
  obtain ⟨N, hN⟩ := exists_good2 hΩ hK hKΩ
  have hcs : ∀ v : ℝ × ℝ → ℝ, (∀ p, p ∉ K → v p = 0) → HasCompactSupport (Ω.indicator v) :=
    fun v hv => HasCompactSupport.intro hK fun x hx => by
      simp only [Set.indicator, hv x hx, ite_self]
  have hS : ∀ n : ℕ, IsCompact (K + closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1))) := fun n =>
    hK.add (isCompact_closedBall _ _)
  have hSΩ : ∀ n ≥ N, K + closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1)) ⊆ Ω := by
    intro n hn y hy
    obtain ⟨x, hx, a, ha, rfl⟩ := hy
    apply hN n hn x hx
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_closedBall, dist_zero_right] at ha
    have : 1 / ((n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by gcongr; norm_num
    simpa using ha.trans this
  have htest : ∀ m : ℕ, IsTestFn Ω (molU Ω u (m + N)) := by
    intro m
    set n := m + N with hn
    have hnN : n ≥ N := by omega
    refine ⟨contDiff_molU hΩ.measurableSet hu n,
      HasCompactSupport.convolution (lsmul ℝ ℝ) (hcs u hu0) (hasCompactSupport_mol n), ?_⟩
    refine (closure_minimal ?_ (hS n).isClosed).trans (hSΩ n hnN)
    intro p hp
    by_contra hpS
    exact hp (molU_eq_zero_off hu0 n hpS)
  have hderiv : ∀ m : ℕ, ∀ p ∈ Ω, dx (molU Ω u (m + N)) p = molU Ω a₁ (m + N) p ∧
      dy (molU Ω u (m + N)) p = molU Ω a₂ (m + N) p := by
    intro m p hp
    set n := m + N with hn
    have hnN : n ≥ N := by omega
    by_cases hpS : p ∈ K + closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1))
    · obtain ⟨x, hx, a, ha, rfl⟩ := hpS
      refine partials_molU hΩ hu hg ?_
      intro t ht
      apply hN n hnN x hx
      rw [mem_closedBall, dist_eq_norm] at ht ⊢
      rw [mem_closedBall, dist_zero_right] at ha
      have h3 : ‖t - x‖ ≤ ‖t - (x + a)‖ + ‖a‖ := by
        calc ‖t - x‖ = ‖(t - (x + a)) + a‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have : 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
      linarith
    · have hnot : p ∉ tsupport (molU Ω u n) := by
        intro hp'
        have : tsupport (molU Ω u n) ⊆ K + closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1)) :=
          closure_minimal (fun q hq => by
            by_contra hqS
            exact hq (molU_eq_zero_off hu0 n hqS)) (hS n).isClosed
        exact hpS (this hp')
      rw [dx_eq_zero_of_notMem hnot, dy_eq_zero_of_notMem hnot,
        molU_eq_zero_off h10 n hpS, molU_eq_zero_off h20 n hpS]
      exact ⟨rfl, rfl⟩
  refine ⟨hu, a₁, a₂, h₁, h₂, fun m => molU Ω u (m + N), htest, ?_⟩
  have hE : Tendsto (fun m => mollErr Ω u (m + N) + mollErr Ω a₁ (m + N) +
      mollErr Ω a₂ (m + N)) atTop (𝓝 0) := by
    have t0 := (tendsto_add_atTop_iff_nat N).mpr (tendsto_mollErr hΩ hu)
    have t1 := (tendsto_add_atTop_iff_nat N).mpr (tendsto_mollErr hΩ h₁)
    have t2 := (tendsto_add_atTop_iff_nat N).mpr (tendsto_mollErr hΩ h₂)
    simpa using (t0.add t1).add t2
  refine squeeze_zero (fun m => integral_nonneg fun p => by positivity) (fun m => ?_) hE
  set n := m + N with hn
  have iu := (integrable_molU hΩ hu n).sub (hu.integrable_indicator hΩ.measurableSet)
  have i1 := (integrable_molU hΩ h₁ n).sub (h₁.integrable_indicator hΩ.measurableSet)
  have i2 := (integrable_molU hΩ h₂ n).sub (h₂.integrable_indicator hΩ.measurableSet)
  have a0 : Integrable (fun p => |molU Ω u n p - Ω.indicator u p|) := iu.abs
  have a1 : Integrable (fun p => |molU Ω a₁ n p - Ω.indicator a₁ p|) := i1.abs
  have a2 : Integrable (fun p => |molU Ω a₂ n p - Ω.indicator a₂ p|) := i2.abs
  have a01 : Integrable (fun p => |molU Ω u n p - Ω.indicator u p| +
      |molU Ω a₁ n p - Ω.indicator a₁ p|) := a0.add a1
  have hB : Integrable (fun p => |molU Ω u n p - Ω.indicator u p| +
      |molU Ω a₁ n p - Ω.indicator a₁ p| + |molU Ω a₂ n p - Ω.indicator a₂ p|) := a01.add a2
  calc ∫ p in Ω, (|molU Ω u (m + N) p - u p| + |dx (molU Ω u (m + N)) p - a₁ p| +
        |dy (molU Ω u (m + N)) p - a₂ p|)
      ≤ ∫ p in Ω, (|molU Ω u n p - Ω.indicator u p| +
          |molU Ω a₁ n p - Ω.indicator a₁ p| + |molU Ω a₂ n p - Ω.indicator a₂ p|) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) hB.integrableOn
          ((ae_restrict_mem hΩ.measurableSet).mono fun p hp => ?_)
        obtain ⟨e1, e2⟩ := hderiv m p hp
        simp only [Set.indicator_of_mem hp]
        rw [e1, e2]
    _ ≤ ∫ p, (|molU Ω u n p - Ω.indicator u p| + |molU Ω a₁ n p - Ω.indicator a₁ p| +
          |molU Ω a₂ n p - Ω.indicator a₂ p|) :=
        setIntegral_le_integral hB (ae_of_all _ fun p => by positivity)
    _ = _ := by
        simp only [mollErr]
        rw [integral_add a01 a2, integral_add a0 a1]

end Relaxed

end CrowdCollision
