/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ItoDensity
import AnalysisBase.Stochastic.BrownianStep
import AnalysisBase.Stochastic.BrownianQuadraticVariation
import AnalysisBase.Stochastic.ItoBrownianIntegral

/-!
# The Itô integral of the time (Øksendal, Example 4.1.4)

Øksendal, *Stochastic Differential Equations*, Example 4.1.4, shows
`∫_0^t s dB_s = t B_t − ∫_0^t B_s ds`. We prove it from the definition of the integral, along the
uniform partitions `t_j = j t / N` of `[0, t]`. The deterministic step functions
`φ_N = ∑_j t_{j+1} 1_{[t_j, t_{j+1})}` are within `t / N` of `s ↦ s` on `[0, t)`, so they tend to
it in `L²(dt ⊗ P)`, and their integrals `∑_j t_{j+1} (B_{t_{j+1}} − B_{t_j})` tend to
`∫_0^t s dB_s` in `L²(P)` (Corollary 3.1.8). Summation by parts gives
`∑_j t_{j+1} (B_{t_{j+1}} − B_{t_j}) = t B_t − ∑_j B_{t_j} (t_{j+1} − t_j)`, and the last sum is the
time integral of the step process `∑_j B_{t_j} 1_{[t_j, t_{j+1})}`. These step processes tend to `B`
in `L²(dt ⊗ P)`, so by the Cauchy–Schwarz inequality `(∫_0^t g)² ≤ t ∫_0^t g²` their time
integrals tend to `∫_0^t B_s ds` in `L²(P)`.

## Main results

* `AnalysisBase.Stochastic.itoIntegral_time`: `∫_0^t s dB_s = t B_t − ∫_0^t B_s ds`
  (Øksendal, Example 4.1.4).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ## Limits in `L²(P)` -/

/-- If `I n → Y` in `L²(P)`, eventually `I n = X n` almost everywhere, and `X n → L` in the `L²`
seminorm, then `Y = L` almost everywhere. Copied from `AnalysisBase.Stochastic.ItoBrownianIntegral`,
where it is private. -/
private lemma ae_eq_of_tendsto_of_tendsto_eLpNorm' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {I : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P}
    (hI : Tendsto I atTop (𝓝 Y)) {X : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (heq : ∀ᶠ n in atTop, I n =ᵐ[P] X n)
    (hX : Tendsto (fun n ↦ eLpNorm (X n - L) 2 P) atTop (𝓝 0)) : Y =ᵐ[P] L := by
  have h1 : Tendsto (fun n ↦ eLpNorm (⇑(I n) - ⇑Y) 2 P) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' I Y).1 hI
  have h2 : ∀ᶠ n in atTop,
      eLpNorm (⇑Y - L) 2 P ≤ eLpNorm (⇑(I n) - ⇑Y) 2 P + eLpNorm (X n - L) 2 P := by
    filter_upwards [heq] with n hn
    calc eLpNorm (⇑Y - L) 2 P = eLpNorm ((⇑Y - ⇑(I n)) + (⇑(I n) - L)) 2 P := by
          rw [sub_add_sub_cancel]
      _ ≤ eLpNorm (⇑Y - ⇑(I n)) 2 P + eLpNorm (⇑(I n) - L) 2 P := eLpNorm_add_le one_le_two
      _ = eLpNorm (⇑(I n) - ⇑Y) 2 P + eLpNorm (X n - L) 2 P := by
          rw [eLpNorm_sub_comm, eLpNorm_congr_ae (hn.sub (EventuallyEq.refl _ L))]
  have h3 : Tendsto (fun n ↦ eLpNorm (⇑(I n) - ⇑Y) 2 P + eLpNorm (X n - L) 2 P) atTop
      (𝓝 0) := by
    simpa using h1.add hX
  have h4 : eLpNorm (⇑Y - L) 2 P = 0 := nonpos_iff_eq_zero.1 (ge_of_tendsto h3 h2)
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h4] with ω hω
  simpa [sub_eq_zero] using hω

/-! ## The uniform grid -/

/-- The uniform grid is monotone. -/
private lemma grid_mono (t : ℝ≥0) (N : ℕ) : Monotone (uniformGrid t N) := by
  intro j k hjk
  unfold uniformGrid
  gcongr

/-- The first point of the uniform grid is `0`. -/
private lemma grid_zero (t : ℝ≥0) (N : ℕ) : uniformGrid t N 0 = 0 := by
  simp [uniformGrid]

/-- The last point of the uniform grid with `N ≠ 0` cells is `t`. -/
private lemma grid_last (t : ℝ≥0) {N : ℕ} (hN : N ≠ 0) : uniformGrid t N N = t := by
  unfold uniformGrid
  exact mul_div_cancel_left₀ t (by exact_mod_cast hN)

/-- The cells of the uniform grid have length `t / N`. -/
private lemma coe_grid_succ_sub (t : ℝ≥0) (N j : ℕ) :
    ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ) - uniformGrid t N j = (t : ℝ) / N := by
  push_cast [uniformGrid]
  ring

/-- The points of the uniform grid increase. -/
private lemma grid_le_succ (t : ℝ≥0) (N j : ℕ) : uniformGrid t N j ≤ uniformGrid t N (j + 1) :=
  grid_mono t N (Nat.le_succ j)

/-- The points `t_{j + 1}` with `j < N` of the uniform grid lie in `[0, t]`. -/
private lemma grid_succ_le (t : ℝ≥0) {N j : ℕ} (hj : j < N) : uniformGrid t N (j + 1) ≤ t := by
  have h := grid_mono t N (Nat.succ_le_of_lt hj)
  rwa [grid_last t (Nat.ne_zero_of_lt hj)] at h

/-- A point `s < t` lies in a cell `[t_j, t_{j+1})` of the uniform grid, `j < N`. -/
private lemma exists_mem_Ico_grid {t s : ℝ≥0} {N : ℕ} (hN : N ≠ 0) (hst : s < t) :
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

/-! ## Lebesgue measure on `[0, t]` -/

/-- Almost every time for `timeVolume S T` lies in `[S, T]`. -/
private lemma ae_mem_Icc_time (S T : ℝ≥0) : ∀ᵐ s ∂(timeVolume S T), s ∈ Set.Icc S T := by
  unfold timeVolume
  exact ae_restrict_mem measurableSet_Icc

/-- Almost every time for `timeVolume S T` differs from a given one. -/
private lemma ae_ne_time (S T x : ℝ≥0) : ∀ᵐ s ∂(timeVolume S T), s ≠ x := by
  have h0 : timeVolume S T {x} = 0 := by
    rw [timeVolume, Measure.restrict_apply (measurableSet_singleton x)]
    refine measure_mono_null Set.inter_subset_left ?_
    rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton, Real.volume_singleton]
  rw [ae_iff]
  exact measure_mono_null (fun a ha ↦ not_not.1 ha) h0

/-- The time `s ↦ s` is square integrable on `[0, t]`. -/
lemma memLp_coe_time (t : ℝ≥0) :
    MemLp (fun s : ℝ≥0 ↦ (s : ℝ)) 2 (timeVolume 0 t) := by
  refine MemLp.of_bound NNReal.continuous_coe.aestronglyMeasurable (t : ℝ) ?_
  filter_upwards [ae_mem_Icc_time 0 t] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg s)]
  exact_mod_cast hs.2

/-- **The Cauchy–Schwarz inequality** `(∫ g)² ≤ μ(univ) ∫ g²` for a square integrable `g` and a
finite measure `μ`. -/
private lemma sq_integral_le_mul_integral_sq {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, g x ^ 2 ∂μ := by
  have hg1 : Integrable g μ := ((memLp_two_iff_integrable_sq hgm).2 hg).integrable one_le_two
  have hq : ∀ c : ℝ,
      0 ≤ μ.real Set.univ * (c * c) + (-2 * ∫ x, g x ∂μ) * c + ∫ x, g x ^ 2 ∂μ := by
    intro c
    have h : ∫ x, (g x - c) ^ 2 ∂μ =
        μ.real Set.univ * (c * c) + (-2 * ∫ x, g x ∂μ) * c + ∫ x, g x ^ 2 ∂μ := by
      have hfun : (fun x ↦ (g x - c) ^ 2) = fun x ↦ (g x ^ 2 - 2 * c * g x) + c ^ 2 := by
        funext x
        ring
      rw [hfun, integral_add (f := fun x ↦ g x ^ 2 - 2 * c * g x) (g := fun _ ↦ c ^ 2)
        (hg.sub (hg1.const_mul _)) (integrable_const _),
        integral_sub (f := fun x ↦ g x ^ 2) (g := fun x ↦ 2 * c * g x) hg (hg1.const_mul _),
        integral_const_mul, integral_const, smul_eq_mul]
      ring
    rw [← h]
    exact integral_nonneg fun x ↦ sq_nonneg _
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

/-! ## The step functions of the time -/

/-- The step function `∑_j t_{j+1} 1_{[t_j, t_{j+1})}(s)` on the uniform grid `t_j = j t / N`. -/
private noncomputable def timeStep (t : ℝ≥0) (N : ℕ) (s : ℝ≥0) : ℝ :=
  ∑ j ∈ Finset.range N, (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
    (fun _ ↦ ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ)) s

/-- On the cell `[t_j, t_{j+1})`, the step function is `t_{j+1}`. -/
private lemma timeStep_eq_of_mem {t s : ℝ≥0} {N j : ℕ} (hj : j < N)
    (hs : s ∈ Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))) :
    timeStep t N s = uniformGrid t N (j + 1) := by
  unfold timeStep
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)]
  · exact Set.indicator_of_mem hs _
  · intro k _ hkj
    apply Set.indicator_of_notMem
    rintro ⟨hk1, hk2⟩
    rcases lt_or_gt_of_ne hkj with h | h
    · exact absurd (lt_of_lt_of_le hk2 (grid_mono t N (Nat.succ_le_of_lt h)))
        (not_lt.2 hs.1)
    · exact absurd (lt_of_lt_of_le hs.2 (grid_mono t N (Nat.succ_le_of_lt h)))
        (not_lt.2 hk1)

/-- The step function of the time is measurable. -/
private lemma measurable_timeStep (t : ℝ≥0) (N : ℕ) : Measurable (timeStep t N) := by
  unfold timeStep
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator measurableSet_Ico

/-- The step function of the time is square integrable on `[0, t]`. -/
private lemma memLp_timeStep (t : ℝ≥0) (N : ℕ) : MemLp (timeStep t N) 2 (timeVolume 0 t) := by
  unfold timeStep
  exact memLp_finsetSum _ fun j _ ↦ (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet

/-- The step functions tend to the time `s ↦ s` in `L²(dt ⊗ P)` on `[0, t] × Ω`. -/
private lemma tendsto_integral_sq_timeStep_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (t : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ ∫ _ω, ∫ s, (timeStep t N s - (s : ℝ)) ^ 2 ∂(timeVolume 0 t) ∂P)
      atTop (𝓝 0) := by
  have hred : ∀ N : ℕ, ∫ _ω, ∫ s, (timeStep t N s - (s : ℝ)) ^ 2 ∂(timeVolume 0 t) ∂P =
      ∫ s, (timeStep t N s - (s : ℝ)) ^ 2 ∂(timeVolume 0 t) := fun N ↦ by simp
  refine (tendsto_congr hred).2 ?_
  have hbound : ∀ N : ℕ, N ≠ 0 → ∫ s, (timeStep t N s - (s : ℝ)) ^ 2 ∂(timeVolume 0 t) ≤
      ((t : ℝ) / N) ^ 2 * (timeVolume 0 t).real Set.univ := by
    intro N hN
    have hae : ∀ᵐ s ∂(timeVolume 0 t), (timeStep t N s - (s : ℝ)) ^ 2 ≤ ((t : ℝ) / N) ^ 2 := by
      filter_upwards [ae_mem_Icc_time 0 t, ae_ne_time 0 t t] with s hs hst
      obtain ⟨j, hj, hsj⟩ := exists_mem_Ico_grid hN (lt_of_le_of_ne hs.2 hst)
      rw [timeStep_eq_of_mem hj hsj]
      have h1 : ((uniformGrid t N j : ℝ≥0) : ℝ) ≤ s := by exact_mod_cast hsj.1
      have h2 : (s : ℝ) < uniformGrid t N (j + 1) := by exact_mod_cast hsj.2
      have h3 := coe_grid_succ_sub t N j
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc ∫ s, (timeStep t N s - (s : ℝ)) ^ 2 ∂(timeVolume 0 t)
        ≤ ∫ _s, ((t : ℝ) / N) ^ 2 ∂(timeVolume 0 t) :=
          integral_mono_of_nonneg (ae_of_all _ fun s ↦ sq_nonneg _) (integrable_const _) hae
      _ = ((t : ℝ) / N) ^ 2 * (timeVolume 0 t).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have hlim : Tendsto (fun N : ℕ ↦ ((t : ℝ) / N) ^ 2 * (timeVolume 0 t).real Set.univ)
      atTop (𝓝 0) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).pow 2).mul_const
      ((timeVolume 0 t).real Set.univ)
    rwa [zero_pow two_ne_zero, zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ integral_nonneg fun s ↦ sq_nonneg _)
    ((eventually_ne_atTop 0).mono hbound)

section Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- The Itô integral of the step function of the time is
`∑_j t_{j+1} (B_{t_{j+1}} − B_{t_j})`. -/
private lemma itoIntegral_timeStep (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) (N : ℕ) :
    itoIntegral B ℱ P 0 t (fun s _ ↦ timeStep t N s) =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range N,
      ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ) *
        (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hsum := itoIntegral_finsetSum hB (S := 0) (T := t) (Finset.range N)
    (f := fun j s (_ : Ω) ↦ (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
      (fun _ ↦ ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ)) s)
    (fun _ _ ↦ measurable_uncurry_indicator_Ico measurable_const)
    (fun _ _ ↦ adapted_indicator_Ico measurable_const)
    (fun _ _ ↦ memLp_uncurry_indicator_Ico (memLp_const _))
  have hts : (fun s (_ : Ω) ↦ timeStep t N s) = fun s _ ↦ ∑ j ∈ Finset.range N,
      (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
        (fun _ ↦ ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ)) s := rfl
  rw [hts, hsum]
  have hterms : ∀ j ∈ Finset.range N, itoIntegral B ℱ P 0 t (fun s (_ : Ω) ↦
      (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
        (fun _ ↦ ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ)) s) =ᵐ[P] fun ω ↦
      ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ) *
        (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) :=
    fun j hj ↦ itoIntegral_indicator_Ico hB zero_le (grid_le_succ t N j)
      (grid_succ_le t (Finset.mem_range.1 hj))
      (Z := fun _ ↦ ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ)) measurable_const (memLp_const _)
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) fun j ↦ itoIntegral B ℱ P 0 t
      (fun s (_ : Ω) ↦ (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
        (fun _ ↦ ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ)) s),
    (Filter.eventually_all_finset _).2 hterms] with ω h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl h2

end Brownian

/-! ## Summation by parts -/

/-- Summation by parts: `∑_{j < N} a_{j+1} (x_{j+1} − x_j) = a_N x_N − a_0 x_0 −
∑_{j < N} (a_{j+1} − a_j) x_j`. -/
private lemma sum_mul_sub_eq_sub_sum (a x : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, a (j + 1) * (x (j + 1) - x j) =
      a N * x N - a 0 * x 0 - ∑ j ∈ Finset.range N, (a (j + 1) - a j) * x j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- The time integral of the step process `∑_j B_{t_j} 1_{[t_j, t_{j+1})}` is the Riemann sum
`∑_j (t / N) B_{t_j}`. -/
private lemma integral_brownianStep {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (N : ℕ) (ω : Ω) :
    ∫ s, brownianStep B t N s ω ∂(timeVolume 0 t) =
      ∑ j ∈ Finset.range N, (t : ℝ) / N * B (uniformGrid t N j) ω := by
  unfold brownianStep
  rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_indicator_const _ measurableSet_Ico, measureReal_def,
    timeVolume_Ico zero_le (grid_succ_le t (Finset.mem_range.1 hj)),
    ENNReal.toReal_ofReal (sub_nonneg.2 (by exact_mod_cast grid_le_succ t N j)),
    coe_grid_succ_sub, smul_eq_mul]

/-- Summation by parts on the uniform grid with `N ≠ 0` cells:
`∑_j t_{j+1} (B_{t_{j+1}} − B_{t_j}) = t B_t − ∫_0^t ∑_j B_{t_j} 1_{[t_j, t_{j+1})}(s) ds`. -/
private lemma sum_grid_mul_inc {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) {N : ℕ} (hN : N ≠ 0)
    (ω : Ω) :
    ∑ j ∈ Finset.range N, ((uniformGrid t N (j + 1) : ℝ≥0) : ℝ) *
        (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) =
      (t : ℝ) * B t ω - ∫ s, brownianStep B t N s ω ∂(timeVolume 0 t) := by
  have h := sum_mul_sub_eq_sub_sum (fun j ↦ ((uniformGrid t N j : ℝ≥0) : ℝ))
    (fun j ↦ B (uniformGrid t N j) ω) N
  rw [h, integral_brownianStep, grid_last t hN, grid_zero, NNReal.coe_zero, zero_mul, sub_zero]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coe_grid_succ_sub]

/-! ## Time integrals of the step processes of `B` -/

/-- The time integrals of the step processes `∑_j B_{t_j} 1_{[t_j, t_{j+1})}` tend to the time
integral of `B` in `L²(P)`: `E[(∫_0^t (φ_N − B_s) ds)²] ≤ t E ∫_0^t (φ_N − B_s)² ds → 0`. -/
private lemma tendsto_eLpNorm_integral_brownianStep_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦
      ∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) 2 P) atTop (𝓝 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBL := memLp_uncurry_of_isFilteredPreBrownianReal hB hBm t
  have hmem : ∀ N : ℕ, MemLp (fun ω ↦
      ∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) 2 P ∧
      ∫ ω, (∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) ^ 2 ∂P ≤
        (timeVolume 0 t).real Set.univ *
          ∫ ω, ∫ s, (brownianStep B t N s ω - B s ω) ^ 2 ∂(timeVolume 0 t) ∂P := by
    intro N
    have hgm : Measurable (Function.uncurry fun s ω ↦ brownianStep B t N s ω - B s ω) :=
      (measurable_uncurry_brownianStep hB t N).sub hBm
    have hgL : MemLp (Function.uncurry fun s ω ↦ brownianStep B t N s ω - B s ω) 2
        ((timeVolume 0 t).prod P) :=
      (memLp_uncurry_brownianStep hB t N).sub hBL
    have hint := hgL.integrable_sq
    have hdom : Integrable (fun ω ↦ (timeVolume 0 t).real Set.univ *
        ∫ s, (brownianStep B t N s ω - B s ω) ^ 2 ∂(timeVolume 0 t)) P :=
      hint.integral_prod_right.const_mul _
    have hGm : AEStronglyMeasurable (fun ω ↦
        ∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) P :=
      (hgm.stronglyMeasurable.integral_prod_left (μ := timeVolume 0 t)).aestronglyMeasurable
    have hpt : ∀ᵐ ω ∂P, (∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) ^ 2 ≤
        (timeVolume 0 t).real Set.univ *
          ∫ s, (brownianStep B t N s ω - B s ω) ^ 2 ∂(timeVolume 0 t) := by
      filter_upwards [hint.prod_left_ae] with ω hω
      exact sq_integral_le_mul_integral_sq
        ((hgm.comp measurable_prodMk_right).aestronglyMeasurable) hω
    have hsq : Integrable (fun ω ↦
        (∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) ^ 2) P := by
      refine hdom.mono' (hGm.pow 2) ?_
      filter_upwards [hpt] with ω hω
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine ⟨(memLp_two_iff_integrable_sq hGm).2 hsq, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae hsq hdom hpt
  have heq : ∀ N : ℕ, ENNReal.ofReal ((∫ ω,
      (∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) ^ 2 ∂P) ^ (2⁻¹ : ℝ)) =
      eLpNorm (fun ω ↦ ∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) 2 P := by
    intro N
    rw [(hmem N).1.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hint : Tendsto (fun N : ℕ ↦ ∫ ω,
      (∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) ^ 2 ∂P) atTop (𝓝 0) := by
    have hlim := (tendsto_integral_sq_brownianStep_sub hB hBm t).const_mul
      ((timeVolume 0 t).real Set.univ)
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _) (fun N ↦ (hmem N).2)
  have h2 := ENNReal.tendsto_ofReal (hint.rpow_const (p := 2⁻¹) (Or.inr (by norm_num)))
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at h2
  exact h2.congr heq

/-! ## Example 4.1.4 -/

/-- **The Itô integral of the time** (Øksendal, Example 4.1.4): for a real Brownian motion `B` for
`ℱ`, started at `0` and jointly measurable in `(s, ω)`,
`∫_0^t s dB_s = t B_t − ∫_0^t B_s ds` almost surely. -/
theorem itoIntegral_time {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    itoIntegral B ℱ P 0 t (fun s _ ↦ (s : ℝ)) =ᵐ[P]
      fun ω ↦ (t : ℝ) * B t ω - ∫ s, B s ω ∂(timeVolume 0 t) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hconv := tendsto_itoIntegral hB (f := fun N s (_ : Ω) ↦ timeStep t N s)
    (g := fun s (_ : Ω) ↦ (s : ℝ))
    (fun N ↦ (measurable_timeStep t N).comp measurable_fst) (fun _ _ ↦ measurable_const)
    (fun N ↦ (memLp_timeStep t N).comp_fst P) measurable_fst.coe_nnreal_real
    (fun _ ↦ measurable_const) ((memLp_coe_time t).comp_fst P)
    (tendsto_integral_sq_timeStep_sub t)
  have hBL := memLp_uncurry_of_isFilteredPreBrownianReal hB hBm t
  have hBint : ∀ᵐ ω ∂P, Integrable (fun s ↦ B s ω) (timeVolume 0 t) :=
    (hBL.integrable one_le_two).prod_left_ae
  have hXL : ∀ N : ℕ, eLpNorm ((fun ω ↦ (t : ℝ) * B t ω -
      ∫ s, brownianStep B t N s ω ∂(timeVolume 0 t)) -
        fun ω ↦ (t : ℝ) * B t ω - ∫ s, B s ω ∂(timeVolume 0 t)) 2 P =
      eLpNorm (fun ω ↦ ∫ s, (brownianStep B t N s ω - B s ω) ∂(timeVolume 0 t)) 2 P := by
    intro N
    have hφint : ∀ᵐ ω ∂P, Integrable (fun s ↦ brownianStep B t N s ω) (timeVolume 0 t) :=
      ((memLp_uncurry_brownianStep hB t N).integrable one_le_two).prod_left_ae
    refine (eLpNorm_congr_ae ?_).trans (eLpNorm_neg _ _ _)
    filter_upwards [hBint, hφint] with ω h1 h2
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [integral_sub h2 h1]
    ring
  refine ae_eq_of_tendsto_of_tendsto_eLpNorm' hconv
    (X := fun N ω ↦ (t : ℝ) * B t ω - ∫ s, brownianStep B t N s ω ∂(timeVolume 0 t)) ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with N hN
    filter_upwards [itoIntegral_timeStep hB t N] with ω h1
    exact h1.trans (sum_grid_mul_inc B t hN ω)
  · exact (tendsto_congr fun N ↦ hXL N).2 (tendsto_eLpNorm_integral_brownianStep_sub hB hBm t)

end AnalysisBase.Stochastic
