/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianVariationMesh
import AnalysisBase.Stochastic.ItoFormulaPartition
import AnalysisBase.Stochastic.ItoIntegralW

/-! # Limits in probability along partitions, for the Itô formula

Øksendal, *Stochastic Differential Equations*, in the proof of Theorem 4.1.2 (the Itô formula),
lets the mesh of partitions `0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` of `[0, t]` tend to `0` and identifies
the limits of the sums of the Taylor expansion of `g(t, X_t)`. This file gives two of them, in
probability.

* `(dB)² = dt` (4.1.13): for random variables `a_j`, bounded by a common constant and each
  `ℱ_{τ_j}`-measurable, `∑_j a_j (ΔB_j)² - ∑_j a_j Δτ_j → 0`. This holds in `L²(P)`
  (`tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh`), hence in probability.
* The left-point sums `∑_j h(τ_j) v(τ_j) ΔB_j` converge to the integral `∫_0^t h v dB` of the
  class `W(0, t)` (3.3.1). They are the integrals of the elementary processes
  `φ_N = ∑_j h(τ_j) v(τ_j) 1_{[τ_j, τ_{j+1})}`. For every `ω` at which `h` is continuous in time,
  `∫_0^t (φ_N - h v)² dt → 0` (`tendsto_lintegral_sq_step_sub`), so this holds almost surely,
  hence in probability, and `tendstoInMeasure_itoIntegralW` applies.

## Main results

* `AnalysisBase.Stochastic.tendstoInMeasure_sum_mul_sq_inc_sub_of_mesh`
* `AnalysisBase.Stochastic.tendstoInMeasure_sum_mul_inc_itoIntegralW` -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}

/-- **`(dB)² = dt` in probability, with bounded adapted weights** (Øksendal (4.1.13)). -/
theorem tendstoInMeasure_sum_mul_sq_inc_sub_of_mesh (hB : IsFilteredPreBrownianReal B ℱ P)
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    (a : ℕ → ℕ → Ω → ℝ) (ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j)) (C : ℝ)
    (hab : ∀ N j ω, |a N j ω| ≤ C) :
    TendstoInMeasure P (fun N ω ↦
        ∑ j ∈ Finset.range (K N), a N j ω * (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∑ j ∈ Finset.range (K N), a N j ω * ((τ N (j + 1) : ℝ) - τ N j)) atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  simpa only [sub_zero] using
    tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh hB t hτ hτ0 hτK hmesh ham hab

/-- A finite sum of generators, each with coefficient `1`, against a functional that is linear in
the coefficient: the sum of the values of the functional at the generators. -/
private lemma sum_sum_single_one {S T : ℝ≥0} (n : ℕ) (gen : ℕ → ElementaryGen ℱ S T)
    (F : ElementaryGen ℱ S T → ℝ) :
    ((∑ j ∈ Finset.range n, Finsupp.single (gen j) (1 : ℝ)).sum fun g c ↦ c * F g) =
      ∑ j ∈ Finset.range n, F (gen j) := by
  rw [← Finsupp.sum_finsetSum_index (h := fun g c ↦ c * F g) (fun _ ↦ zero_mul _)
    (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]

/-- The generator `h(r) v(r) 1_{[r, r')}` on `[0, T]`, with the end points `r ≤ r'` replaced by
`min r T` and `min r' T`, so that it is a generator whatever `r ≤ r'` are. -/
private noncomputable def clampGen (T : ℝ≥0) {h v : ℝ≥0 → Ω → ℝ} (hha : Adapted ℱ h)
    (hva : Adapted ℱ v) {D M : ℝ} (hhD : ∀ s ω, s ≤ T → |h s ω| ≤ D)
    (hvM : ∀ s ω, |v s ω| ≤ M) {r r' : ℝ≥0} (hr : r ≤ r') : ElementaryGen ℱ 0 T where
  a := min r T
  b := min r' T
  e := fun ω ↦ h (min r T) ω * v (min r T) ω
  le_a := zero_le
  a_le_b := min_le_min hr le_rfl
  b_le := min_le_right _ _
  measurable_e := (hha _).mul (hva _)
  bounded_e := ⟨D * M, fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hhD _ ω (min_le_right _ _)) (hvM _ ω) (abs_nonneg _)
      ((abs_nonneg _).trans (hhD (min r T) ω (min_le_right _ _)))⟩

/-- **The left-point sums `Σ h(τ_j) v(τ_j) ΔB_j` converge in probability to `∫_0^t h v dB`**
(Øksendal, proof of Theorem 4.1.2). -/
theorem tendstoInMeasure_sum_mul_inc_itoIntegralW (hB : IsFilteredPreBrownianReal B ℱ P)
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {h v : ℝ≥0 → Ω → ℝ} (hhm : Measurable (Function.uncurry h)) (hha : Adapted ℱ h)
    (hhc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ h s ω) (Set.Icc 0 t)) {D : ℝ}
    (hhD : ∀ s ω, s ≤ t → |h s ω| ≤ D) (hvm : Measurable (Function.uncurry v))
    (hva : Adapted ℱ v) {M : ℝ} (hvM : ∀ s ω, |v s ω| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j)) :
    TendstoInMeasure P (fun N ω ↦ ∑ j ∈ Finset.range (K N),
        h (τ N j) ω * v (τ N j) ω * (B (τ N (j + 1)) ω - B (τ N j) ω)) atTop
      (itoIntegralW B ℱ P 0 t (fun s ω ↦ h s ω * v s ω)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hle : ∀ N, ∀ j < K N, τ N (j + 1) ≤ t := fun N j hj ↦ (hτ N hj).trans_eq (hτK N)
  have hle' : ∀ N, ∀ j < K N, τ N j ≤ t := fun N j hj ↦ (hτ N j.le_succ).trans (hle N j hj)
  -- the elementary processes `φ_N = ∑_j h(τ_j) v(τ_j) 1_{[τ_j, τ_{j+1})}`
  obtain ⟨φ, hproc, hint⟩ : ∃ φ : ℕ → (ElementaryGen ℱ 0 t →₀ ℝ),
      (∀ N s ω, ((φ N).sum fun g c ↦ c * g.process s ω) =
        ∑ j ∈ Finset.range (K N),
          (Set.Ico (τ N j) (τ N (j + 1))).indicator 1 s * (h (τ N j) ω * v (τ N j) ω)) ∧
      (∀ N ω, ((φ N).sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω))) =
        ∑ j ∈ Finset.range (K N),
          h (τ N j) ω * v (τ N j) ω * (B (τ N (j + 1)) ω - B (τ N j) ω)) := by
    refine ⟨fun N ↦ ∑ j ∈ Finset.range (K N),
      Finsupp.single (clampGen t hha hva hhD hvM (hτ N j.le_succ)) 1, fun N s ω ↦ ?_,
      fun N ω ↦ ?_⟩
    · refine (sum_sum_single_one (K N) (fun j ↦ clampGen t hha hva hhD hvM (hτ N j.le_succ))
        (fun g ↦ g.process s ω)).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj' := Finset.mem_range.1 hj
      change (Set.Ico (min (τ N j) t) (min (τ N (j + 1)) t)).indicator 1 s *
          (h (min (τ N j) t) ω * v (min (τ N j) t) ω) = _
      rw [min_eq_left (hle N j hj'), min_eq_left (hle' N j hj')]
    · refine (sum_sum_single_one (K N) (fun j ↦ clampGen t hha hva hhD hvM (hτ N j.le_succ))
        (fun g ↦ g.e ω * (B g.b ω - B g.a ω))).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj' := Finset.mem_range.1 hj
      change h (min (τ N j) t) ω * v (min (τ N j) t) ω *
          (B (min (τ N (j + 1)) t) ω - B (min (τ N j) t) ω) = _
      rw [min_eq_left (hle N j hj'), min_eq_left (hle' N j hj')]
  -- the integrals `∫_0^t (φ_N - h v)² dt` are measurable in `ω`
  have hpm : ∀ N, Measurable fun z : ℝ≥0 × Ω ↦ (φ N).sum fun g c ↦ c * g.process z.1 z.2 := by
    intro N
    simp only [Finsupp.sum]
    exact Finset.measurable_sum _ fun g _ ↦ g.measurable_process.const_mul _
  have hFm : ∀ N, Measurable fun ω ↦ ∫⁻ s,
      ENNReal.ofReal ((((φ N).sum fun g c ↦ c * g.process s ω) - h s ω * v s ω) ^ 2)
        ∂(timeVolume 0 t) := fun N ↦
    Measurable.lintegral_prod_left' (f := fun z : ℝ≥0 × Ω ↦
      ENNReal.ofReal ((((φ N).sum fun g c ↦ c * g.process z.1 z.2) - h z.1 z.2 * v z.1 z.2) ^ 2))
      (((hpm N).sub (hhm.mul hvm)).pow_const 2).ennreal_ofReal
  -- they tend to `0` almost surely, hence in probability
  have hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ s,
      ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process s ω) - h s ω * v s ω) ^ 2)
        ∂(timeVolume 0 t)}) atTop (𝓝 0) := by
    intro ε hε
    have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
      (L := atTop) (A := ∅) (As := fun n ↦ {ω | ENNReal.ofReal ε ≤ ∫⁻ s,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process s ω) - h s ω * v s ω) ^ 2)
          ∂(timeVolume 0 t)}) MeasurableSet.empty
      (fun n ↦ measurableSet_le measurable_const (hFm n)) ?_
    · rwa [measure_empty] at hlim
    filter_upwards [hhc] with ω hω
    have hT := tendsto_lintegral_sq_step_sub hτ hτ0 hτK hmesh (h := fun s ↦ h s ω)
      (v := fun s ↦ v s ω) hω (fun s ↦ hvM s ω)
      (fun N j hj s hs ↦ congrFun (hvτ N j hj s hs) ω)
    filter_upwards [(tendsto_order.1 hT).2 _ (ENNReal.ofReal_pos.2 hε)] with n hn
    simp only [Set.mem_empty_iff_false, iff_false, not_le, hproc]
    exact hn
  have hf : ∀ ω, AEMeasurable (fun s ↦ h s ω * v s ω) (timeVolume 0 t) := fun ω ↦
    ((hhm.mul hvm).comp (measurable_id.prodMk measurable_const)).aemeasurable
  refine (tendstoInMeasure_itoIntegralW hB zero_le hf hφ).congr_left fun N ↦ ?_
  filter_upwards [elementaryIntegral_ae_eq hB (φ N)] with ω hω
  exact hω.trans (hint N ω)

end AnalysisBase.Stochastic
