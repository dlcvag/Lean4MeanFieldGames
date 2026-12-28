/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.ItoDensity
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.BrownianStep
import AnalysisBase.Stochastic.BrownianQuadraticVariation

/-!
# The Itô integral of Brownian motion (Øksendal, Example 3.1.9)

Øksendal, *Stochastic Differential Equations*, Example 3.1.9, computes
`∫_0^t B_s dB_s = ½ B_t² − ½ t`. He approximates `B` on `[0, t]` by the step processes
`φ_N = ∑_j B_{t_j} 1_{[t_j, t_{j+1})}`, whose integrals are
`∑_j B_{t_j} (B_{t_{j+1}} − B_{t_j})`, and sums by parts:
`∑_j B_{t_j} ΔB_j = ½ B_t² − ½ ∑_j (ΔB_j)²`. The step processes tend to `B` in `L²(dt ⊗ P)`, so
their integrals tend to `∫_0^t B dB` in `L²(P)` (Corollary 3.1.8), while `∑_j (ΔB_j)²` tends to `t`
in `L²(P)`.

The coefficients `B_{t_j}` of `φ_N` are not bounded, so `φ_N` is not an elementary process of
(3.1.9). The first section computes the integral of a step process `Z 1_{[a, b)}` with a square
integrable, not necessarily bounded, `ℱ a`-measurable `Z`: it is `Z (B_b − B_a)`. The truncations
`max (-n) (min n Z)` are bounded, so their step processes are elementary, with integrals
`max (-n) (min n Z) (B_b − B_a)`. These step processes tend to `Z 1_{[a, b)}` in `L²(dt ⊗ P)`,
and their integrals tend pointwise to `Z (B_b − B_a)`, since the truncation of `Z ω` is `Z ω` once
`n ≥ |Z ω|`. A limit in `L²(P)` has a subsequence converging almost everywhere, so the two limits
agree.

## Main results

* `AnalysisBase.Stochastic.itoIntegral_indicator_Ico`: the Itô integral of the step process
  `Z 1_{[a, b)}`, for a square integrable `ℱ a`-measurable `Z`, is `Z (B_b − B_a)`.
* `AnalysisBase.Stochastic.itoIntegral_finsetSum`: the Itô integral of a finite sum of processes of
  `V(0, T)` is the sum of their integrals.
* `AnalysisBase.Stochastic.itoIntegral_brownianStep`: the Itô integral of the step process
  `∑_j B_{t_j} 1_{[t_j, t_{j+1})}` is `∑_j B_{t_j} (B_{t_{j+1}} − B_{t_j})`.
* `AnalysisBase.Stochastic.sum_mul_inc_uniformGrid_ae_eq`: summation by parts,
  `∑_j B_{t_j} (B_{t_{j+1}} − B_{t_j}) = ½ B_t² − ½ ∑_j (B_{t_{j+1}} − B_{t_j})²`.
* `AnalysisBase.Stochastic.itoIntegral_brownian`: `∫_0^t B_s dB_s = ½ B_t² − ½ t`
  (Øksendal, Example 3.1.9).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ## Limits in `L²(P)` -/

section Limits

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If `I n → Y` in `L²(P)`, `I n = X n` almost everywhere, and `X n → L` pointwise almost
everywhere, then `Y = L` almost everywhere. -/
private lemma ae_eq_of_tendsto_of_ae_tendsto {I : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P}
    (hI : Tendsto I atTop (𝓝 Y)) {X : ℕ → Ω → ℝ} {L : Ω → ℝ} (heq : ∀ n, I n =ᵐ[P] X n)
    (hX : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (L ω))) : Y =ᵐ[P] L := by
  have h1 : Tendsto (fun n ↦ eLpNorm (⇑(I n) - ⇑Y) 2 P) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' I Y).1 hI
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n ↦ ⇑(I n)) two_ne_zero h1).exists_seq_tendsto_ae
  filter_upwards [hae, hX, ae_all_iff.2 heq] with ω h2 h3 h4
  have h5 : Tendsto (fun i ↦ X (ns i) ω) atTop (𝓝 (Y ω)) := by
    simpa only [h4] using h2
  exact tendsto_nhds_unique h5 (h3.comp hns.tendsto_atTop)

/-- If `I n → Y` in `L²(P)`, eventually `I n = X n` almost everywhere, and `X n → L` in the `L²`
seminorm, then `Y = L` almost everywhere. -/
private lemma ae_eq_of_tendsto_of_tendsto_eLpNorm {I : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P}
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

end Limits

/-! ## Truncation -/

/-- Truncating a real number at the level `n ≥ 0` moves it by at most its absolute value. -/
private lemma abs_truncate_sub_le' {n x : ℝ} (hn : 0 ≤ n) : |max (-n) (min n x) - x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 : min n x ≤ x := min_le_right _ _
    have h2 : 0 ≤ min n x := le_min hn hx
    rw [max_eq_right (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg hx]
    linarith
  · rw [min_eq_right (by linarith), abs_of_nonpos hx]
    have h3 : x ≤ max (-n) x := le_max_right _ _
    have h4 : max (-n) x ≤ 0 := max_le (by linarith) hx
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Truncating a real number at a level `n ≥ |x|` leaves it unchanged. -/
private lemma truncate_eq_self' {n x : ℝ} (h : |x| ≤ n) : max (-n) (min n x) = x := by
  rw [min_eq_right ((le_abs_self x).trans h), max_eq_right (by linarith [neg_abs_le x])]

/-- The truncation of a real number at a level `n ≥ 0` is bounded by `n`. -/
private lemma abs_truncate_le {n x : ℝ} (hn : 0 ≤ n) : |max (-n) (min n x)| ≤ n :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-! ## Step processes with square integrable coefficients -/

section Step

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The step process `Z(ω) 1_{[a, b)}(s)`, as a function on `ℝ≥0 × Ω`, is the indicator of
`[a, b) × Ω` of `(s, ω) ↦ Z ω`. -/
private lemma uncurry_indicator_Ico_eq (a b : ℝ≥0) (Z : Ω → ℝ) :
    (Function.uncurry fun s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Z ω) s) =
      (Prod.fst ⁻¹' Set.Ico a b).indicator fun p ↦ Z p.2 := by
  funext p
  rcases p with ⟨s, ω⟩
  change (Set.Ico a b).indicator (fun _ ↦ Z ω) s = _
  by_cases hs : s ∈ Set.Ico a b
  · rw [Set.indicator_of_mem hs,
      Set.indicator_of_mem (show (s, ω) ∈ Prod.fst ⁻¹' Set.Ico a b from hs)]
  · rw [Set.indicator_of_notMem hs,
      Set.indicator_of_notMem (show (s, ω) ∉ Prod.fst ⁻¹' Set.Ico a b from hs)]

/-- The step process `Z(ω) 1_{[a, b)}(s)` is jointly measurable for a measurable `Z`. -/
theorem measurable_uncurry_indicator_Ico {a b : ℝ≥0} {Z : Ω → ℝ} (hZ : Measurable Z) :
    Measurable (Function.uncurry fun s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Z ω) s) := by
  rw [uncurry_indicator_Ico_eq]
  exact (hZ.comp measurable_snd).indicator (measurable_fst measurableSet_Ico)

/-- The step process `Z(ω) 1_{[a, b)}(s)` is adapted for an `ℱ a`-measurable `Z`. -/
theorem adapted_indicator_Ico {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} {Z : Ω → ℝ}
    (hZ : Measurable[ℱ a] Z) : Adapted ℱ fun s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Z ω) s := by
  intro s
  by_cases hs : s ∈ Set.Ico a b
  · simp only [Set.indicator_of_mem hs]
    exact hZ.mono (ℱ.mono hs.1) le_rfl
  · simp only [Set.indicator_of_notMem hs]
    exact measurable_const

/-- The step process `Z(ω) 1_{[a, b)}(s)` is square integrable on `[S, T] × Ω` for a square
integrable `Z`. -/
theorem memLp_uncurry_indicator_Ico {P : Measure Ω} [SFinite P] {S T a b : ℝ≥0} {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) :
    MemLp (Function.uncurry fun s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Z ω) s) 2
      ((timeVolume S T).prod P) := by
  rw [uncurry_indicator_Ico_eq]
  exact (hZ.comp_snd (timeVolume S T)).indicator
    (measurable_fst measurableSet_Ico).nullMeasurableSet

end Step

/-- **The Itô integral of a step process with a square integrable coefficient**: for
`S ≤ a ≤ b ≤ T` and a square integrable `ℱ a`-measurable `Z`, not necessarily bounded,
`∫_S^T Z 1_{[a, b)}(s) dB_s = Z (B_b − B_a)` almost surely. -/
theorem itoIntegral_indicator_Ico {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T a b : ℝ≥0} (hSa : S ≤ a) (hab : a ≤ b) (hbT : b ≤ T) {Z : Ω → ℝ}
    (hZm : Measurable[ℱ a] Z) (hZ : MemLp Z 2 P) :
    itoIntegral B ℱ P S T (fun s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Z ω) s) =ᵐ[P]
      fun ω ↦ Z ω * (B b ω - B a ω) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hZm' : Measurable Z := hZm.mono (ℱ.le a) le_rfl
  obtain ⟨Zn, hZn⟩ : ∃ Zn : ℕ → Ω → ℝ, ∀ n ω, Zn n ω = max (-(n : ℝ)) (min (n : ℝ) (Z ω)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hZnm : ∀ n, Measurable[ℱ a] (Zn n) := by
    intro n
    have h : Zn n = fun ω ↦ max (-(n : ℝ)) (min (n : ℝ) (Z ω)) := funext (hZn n)
    rw [h]
    exact measurable_const.max (measurable_const.min hZm)
  have hZnm' : ∀ n, Measurable (Zn n) := fun n ↦ (hZnm n).mono (ℱ.le a) le_rfl
  have hZnb : ∀ n ω, |Zn n ω| ≤ n := fun n ω ↦ by
    rw [hZn]
    exact abs_truncate_le (Nat.cast_nonneg n)
  have hZnL : ∀ n, MemLp (Zn n) 2 P := fun n ↦
    MemLp.of_bound (hZnm' n).aestronglyMeasurable n
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hZnb n ω)
  -- The step processes of the truncations are elementary.
  have hgen : ∀ n, itoIntegral B ℱ P S T
      (fun s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Zn n ω) s) =ᵐ[P]
        fun ω ↦ Zn n ω * (B b ω - B a ω) := by
    intro n
    let g : ElementaryGen ℱ S T :=
      { a := a, b := b, e := Zn n, le_a := hSa, a_le_b := hab, b_le := hbT,
        measurable_e := hZnm n, bounded_e := ⟨n, hZnb n⟩ }
    have hproc : (fun s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Zn n ω) s) =
        fun t ω ↦ (Finsupp.single g (1 : ℝ)).sum fun g c ↦ c * g.process t ω := by
      funext s ω
      simp only [Finsupp.sum_single_index, zero_mul, one_mul]
      change _ = (Set.Ico a b).indicator 1 s * Zn n ω
      by_cases hs : s ∈ Set.Ico a b <;> simp [hs]
    rw [hproc]
    refine (itoIntegral_elementary hB _).trans (ae_of_all _ fun ω ↦ ?_)
    simp only [Finsupp.sum_single_index, zero_mul, one_mul]
    rfl
  -- The truncations tend to `Z` in `L²(P)`.
  have hsq : Tendsto (fun n ↦ ∫ ω, (Zn n ω - Z ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hbound : ∀ n, ∀ᵐ ω ∂P, ‖(Zn n ω - Z ω) ^ 2‖ ≤ Z ω ^ 2 := fun n ↦
      ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        refine sq_le_sq.2 ?_
        rw [hZn]
        exact abs_truncate_sub_le' (Nat.cast_nonneg n)
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Zn n ω - Z ω) ^ 2) atTop (𝓝 0) :=
      ae_of_all _ fun ω ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈|Z ω|⌉₊] with n hn
        rw [hZn, truncate_eq_self' ((Nat.le_ceil _).trans (Nat.cast_le.2 hn)), sub_self]
        norm_num
    have h := tendsto_integral_of_dominated_convergence (fun ω ↦ Z ω ^ 2)
      (fun n ↦ (((hZnm' n).sub hZm').pow_const 2).aestronglyMeasurable) hZ.integrable_sq
      hbound hlim
    simpa using h
  -- So the step processes tend to `Z 1_{[a, b)}` in `L²(dt ⊗ P)`.
  have hfg : Tendsto (fun n ↦ ∫ ω, ∫ s, ((Set.Ico a b).indicator (fun _ ↦ Zn n ω) s -
      (Set.Ico a b).indicator (fun _ ↦ Z ω) s) ^ 2 ∂(timeVolume S T) ∂P) atTop (𝓝 0) := by
    have hcalc : ∀ n, ∫ ω, ∫ s, ((Set.Ico a b).indicator (fun _ ↦ Zn n ω) s -
        (Set.Ico a b).indicator (fun _ ↦ Z ω) s) ^ 2 ∂(timeVolume S T) ∂P =
        ((b : ℝ) - a) * ∫ ω, (Zn n ω - Z ω) ^ 2 ∂P := by
      intro n
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hpt : ∀ s, ((Set.Ico a b).indicator (fun _ ↦ Zn n ω) s -
          (Set.Ico a b).indicator (fun _ ↦ Z ω) s) ^ 2 =
          (Set.Ico a b).indicator (fun _ ↦ (Zn n ω - Z ω) ^ 2) s := by
        intro s
        by_cases hs : s ∈ Set.Ico a b <;> simp [hs]
      simp only [hpt]
      rw [integral_indicator_const _ measurableSet_Ico, measureReal_def, timeVolume_Ico hSa hbT,
        ENNReal.toReal_ofReal (sub_nonneg.2 (by exact_mod_cast hab)), smul_eq_mul]
    refine (tendsto_congr hcalc).2 ?_
    have h := hsq.const_mul ((b : ℝ) - a)
    rw [mul_zero] at h
    exact h
  have hconv := tendsto_itoIntegral hB
    (f := fun n s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Zn n ω) s)
    (g := fun s ω ↦ (Set.Ico a b).indicator (fun _ ↦ Z ω) s)
    (fun n ↦ measurable_uncurry_indicator_Ico (hZnm' n)) (fun n ↦ adapted_indicator_Ico (hZnm n))
    (fun n ↦ memLp_uncurry_indicator_Ico (hZnL n)) (measurable_uncurry_indicator_Ico hZm')
    (adapted_indicator_Ico hZm) (memLp_uncurry_indicator_Ico hZ) hfg
  refine ae_eq_of_tendsto_of_ae_tendsto hconv (X := fun n ω ↦ Zn n ω * (B b ω - B a ω)) hgen
    (ae_of_all _ fun ω ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|Z ω|⌉₊] with n hn
  rw [hZn, truncate_eq_self' ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))]

/-! ## Linearity over finite sums -/

/-- The Itô integral of the zero process is `0`. -/
private lemma itoIntegral_zero_process {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} : itoIntegral B ℱ P S T (fun _ _ ↦ 0) = 0 := by
  have h := itoIntegral_const_mul_add hB (S := S) (T := T) (f := fun _ _ ↦ (0 : ℝ))
    (g := fun _ _ ↦ (0 : ℝ)) measurable_const (fun _ ↦ measurable_const) MemLp.zero'
    measurable_const (fun _ ↦ measurable_const) MemLp.zero' 1
  simp only [mul_zero, add_zero, one_smul] at h
  simpa using h

/-- **The Itô integral of a finite sum** (Øksendal, Theorem 3.2.1 (ii)): for processes
`f_i ∈ V(0, T)`, `∫_S^T ∑_i f_i dB = ∑_i ∫_S^T f_i dB`. -/
theorem itoIntegral_finsetSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0 → Ω → ℝ}
    (hfm : ∀ i ∈ s, Measurable (Function.uncurry (f i))) (hfa : ∀ i ∈ s, Adapted ℱ (f i))
    (hf : ∀ i ∈ s, MemLp (Function.uncurry (f i)) 2 ((timeVolume 0 T).prod P)) :
    itoIntegral B ℱ P S T (fun t ω ↦ ∑ i ∈ s, f i t ω) =
      ∑ i ∈ s, itoIntegral B ℱ P S T (f i) := by
  classical
  revert hfm hfa hf
  refine Finset.induction_on s ?_ ?_
  · intro _ _ _
    simp only [Finset.sum_empty]
    exact itoIntegral_zero_process hB
  · intro j s hj ih hfm hfa hf
    have hfm' : ∀ i ∈ s, Measurable (Function.uncurry (f i)) :=
      fun i hi ↦ hfm i (Finset.mem_insert_of_mem hi)
    have hfa' : ∀ i ∈ s, Adapted ℱ (f i) := fun i hi ↦ hfa i (Finset.mem_insert_of_mem hi)
    have hf' : ∀ i ∈ s, MemLp (Function.uncurry (f i)) 2 ((timeVolume 0 T).prod P) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h := itoIntegral_const_mul_add hB (S := S) (f := f j)
      (g := fun t ω ↦ ∑ i ∈ s, f i t ω) (hfm j (Finset.mem_insert_self j s))
      (hfa j (Finset.mem_insert_self j s)) (hf j (Finset.mem_insert_self j s))
      (Finset.measurable_sum s hfm') (fun t ↦ Finset.measurable_sum s fun i hi ↦ hfa' i hi t)
      (memLp_finsetSum s hf') 1
    simp only [one_mul, one_smul] at h
    rw [ih hfm' hfa' hf'] at h
    simp only [Finset.sum_insert hj]
    exact h

/-! ## The step process of Brownian motion -/

/-- The first point of the uniform grid is `0`. -/
private lemma uniformGrid_zero_index (t : ℝ≥0) (N : ℕ) : uniformGrid t N 0 = 0 := by
  simp [uniformGrid]

/-- The last point of the uniform grid with `N ≠ 0` intervals is `t`. -/
private lemma uniformGrid_index_self (t : ℝ≥0) {N : ℕ} (hN : N ≠ 0) : uniformGrid t N N = t := by
  rw [uniformGrid, mul_div_cancel_left₀ t (Nat.cast_ne_zero.2 hN)]

/-- The points of the uniform grid increase. -/
private lemma uniformGrid_index_le_succ (t : ℝ≥0) (N j : ℕ) :
    uniformGrid t N j ≤ uniformGrid t N (j + 1) := by
  unfold uniformGrid
  gcongr
  exact_mod_cast Nat.le_succ j

/-- The points `t_{j + 1}` with `j < N` of the uniform grid lie in `[0, t]`. -/
private lemma uniformGrid_succ_index_le (t : ℝ≥0) {N j : ℕ} (hj : j < N) :
    uniformGrid t N (j + 1) ≤ t := by
  have hN : (0 : ℝ≥0) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
  rw [uniformGrid, div_le_iff₀ hN, mul_comm t]
  gcongr
  exact_mod_cast Nat.succ_le_of_lt hj

section BrownianStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- The step process `∑_j B_{t_j} 1_{[t_j, t_{j+1})}` is jointly measurable. -/
theorem measurable_uncurry_brownianStep (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0)
    (N : ℕ) : Measurable (Function.uncurry (brownianStep B t N)) :=
  Finset.measurable_sum (Finset.range N) fun _ _ ↦
    measurable_uncurry_indicator_Ico ((hB.adapted _).mono (ℱ.le _) le_rfl)

/-- The step process `∑_j B_{t_j} 1_{[t_j, t_{j+1})}` is adapted. -/
theorem adapted_brownianStep (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) (N : ℕ) :
    Adapted ℱ (brownianStep B t N) := fun s ↦
  Finset.measurable_sum (Finset.range N) fun _ _ ↦ adapted_indicator_Ico (hB.adapted _) s

/-- The step process `∑_j B_{t_j} 1_{[t_j, t_{j+1})}` is square integrable on `[0, t] × Ω`. -/
theorem memLp_uncurry_brownianStep (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) (N : ℕ) :
    MemLp (Function.uncurry (brownianStep B t N)) 2 ((timeVolume 0 t).prod P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact memLp_finsetSum (Finset.range N) fun _ _ ↦
    memLp_uncurry_indicator_Ico (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- **The Itô integral of the step process of `B`** (Øksendal, Example 3.1.9):
`∫_0^t ∑_j B_{t_j} 1_{[t_j, t_{j+1})} dB = ∑_j B_{t_j} (B_{t_{j+1}} − B_{t_j})` almost surely, on
the uniform grid `t_j = j t / N`. -/
theorem itoIntegral_brownianStep (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) (N : ℕ) :
    itoIntegral B ℱ P 0 t (brownianStep B t N) =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range N,
      B (uniformGrid t N j) ω * (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hsum := itoIntegral_finsetSum hB (S := 0) (T := t) (Finset.range N)
    (f := fun j s ω ↦ (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
      (fun _ ↦ B (uniformGrid t N j) ω) s)
    (fun _ _ ↦ measurable_uncurry_indicator_Ico ((hB.adapted _).mono (ℱ.le _) le_rfl))
    (fun _ _ ↦ adapted_indicator_Ico (hB.adapted _))
    (fun _ _ ↦ memLp_uncurry_indicator_Ico
      (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)
  have hbs : brownianStep B t N = fun s ω ↦ ∑ j ∈ Finset.range N,
      (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
        (fun _ ↦ B (uniformGrid t N j) ω) s := rfl
  rw [hbs, hsum]
  have hterms : ∀ j ∈ Finset.range N, itoIntegral B ℱ P 0 t (fun s ω ↦
      (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
        (fun _ ↦ B (uniformGrid t N j) ω) s) =ᵐ[P] fun ω ↦
      B (uniformGrid t N j) ω * (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) :=
    fun j hj ↦ itoIntegral_indicator_Ico hB zero_le (uniformGrid_index_le_succ t N j)
      (uniformGrid_succ_index_le t (Finset.mem_range.1 hj)) (hB.adapted _)
      (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) fun j ↦ itoIntegral B ℱ P 0 t (fun s ω ↦
      (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
        (fun _ ↦ B (uniformGrid t N j) ω) s),
    (Filter.eventually_all_finset _).2 hterms] with ω h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl h2

end BrownianStep

/-! ## Summation by parts -/

/-- Summation by parts: `∑_{j < N} x_j (x_{j+1} − x_j) = (x_N² − x_0²) / 2 − ∑_{j < N} (x_{j+1} −
x_j)² / 2`. -/
private lemma sum_mul_sub_eq_half_sq (x : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, x j * (x (j + 1) - x j) =
      (x N ^ 2 - x 0 ^ 2) / 2 - (∑ j ∈ Finset.range N, (x (j + 1) - x j) ^ 2) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- **Summation by parts** (Øksendal, Example 3.1.9): on the uniform grid `t_j = j t / N` with
`N ≠ 0`, `∑_j B_{t_j} (B_{t_{j+1}} − B_{t_j}) = ½ B_t² − ½ ∑_j (B_{t_{j+1}} − B_{t_j})²` almost
surely, since `B_0 = 0` almost surely. -/
theorem sum_mul_inc_uniformGrid_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0)
    {N : ℕ} (hN : N ≠ 0) :
    ∀ᵐ ω ∂P, ∑ j ∈ Finset.range N,
        B (uniformGrid t N j) ω * (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) =
      B t ω ^ 2 / 2 - (∑ j ∈ Finset.range N,
        (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) / 2 := by
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
  have h := sum_mul_sub_eq_half_sq (fun j ↦ B (uniformGrid t N j) ω) N
  rw [h, uniformGrid_index_self t hN, uniformGrid_zero_index, h0]
  ring

/-! ## Example 3.1.9 -/

/-- **The Itô integral of Brownian motion** (Øksendal, Example 3.1.9): for a real Brownian motion
`B` for `ℱ`, started at `0` and jointly measurable in `(t, ω)`,
`∫_0^t B_s dB_s = ½ B_t² − ½ t` almost surely. -/
theorem itoIntegral_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    itoIntegral B ℱ P 0 t B =ᵐ[P] fun ω ↦ B t ω ^ 2 / 2 - (t : ℝ) / 2 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hconv := tendsto_itoIntegral hB (f := fun N ↦ brownianStep B t N) (g := B)
    (fun N ↦ measurable_uncurry_brownianStep hB t N) (fun N ↦ adapted_brownianStep hB t N)
    (fun N ↦ memLp_uncurry_brownianStep hB t N) hBm hB.adapted
    (memLp_uncurry_of_isFilteredPreBrownianReal hB hBm t)
    (tendsto_integral_sq_brownianStep_sub hB hBm t)
  have hfun : ∀ N : ℕ, ((fun ω ↦ B t ω ^ 2 / 2 - (∑ j ∈ Finset.range N,
      (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) / 2) -
        fun ω ↦ B t ω ^ 2 / 2 - (t : ℝ) / 2) =
      (-(1 / 2) : ℝ) • fun ω ↦ ∑ j ∈ Finset.range N,
        (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2 - (t : ℝ) := by
    intro N
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlim : Tendsto (fun N : ℕ ↦ eLpNorm ((fun ω ↦ B t ω ^ 2 / 2 - (∑ j ∈ Finset.range N,
      (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) / 2) -
        fun ω ↦ B t ω ^ 2 / 2 - (t : ℝ) / 2) 2 P) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_sum_sq_inc_sub hB t)
      (Or.inr (enorm_ne_top (x := (-(1 / 2) : ℝ))))
    rw [mul_zero] at h
    refine (tendsto_congr fun N ↦ ?_).1 h
    rw [hfun N, eLpNorm_const_smul]
  refine ae_eq_of_tendsto_of_tendsto_eLpNorm hconv (X := fun N ω ↦ B t ω ^ 2 / 2 -
    (∑ j ∈ Finset.range N, (B (uniformGrid t N (j + 1)) ω - B (uniformGrid t N j) ω) ^ 2) / 2)
    ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  filter_upwards [itoIntegral_brownianStep hB t N,
    sum_mul_inc_uniformGrid_ae_eq hB t (Nat.one_le_iff_ne_zero.1 hN)] with ω h1 h2
  rw [h1, h2]

end AnalysisBase.Stochastic
