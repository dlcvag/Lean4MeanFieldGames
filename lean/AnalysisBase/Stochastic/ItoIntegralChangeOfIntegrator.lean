/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoFormulaApprox
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegralWContinuity
import AnalysisBase.Stochastic.ItoIntegralWLinear
import AnalysisBase.Stochastic.ItoIntegralWMul
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.SDEPicardConvergence

/-! # Changing the integrator of the Itô integral

Øksendal, *Stochastic Differential Equations*, Example 5.3.2, solves Tanaka's equation
`dX_t = sign(X_t) dB_t` weakly. Starting from a Brownian motion `X`, the process
`B̃_t = ∫_0^t sign(X_s) dX_s` is a Brownian motion, and
`∫_0^t sign(X_s) dB̃_s = ∫_0^t sign(X_s)² dX_s = X_t`. The first equality is a change of
integrator, proved here for two Brownian motions `B` and `B'` for the same filtration `ℱ` with
`B'_t = ∫_0^t g dB` for `t ≤ T`, where `g` is a jointly measurable adapted process with
`|g| ≤ 1`, such as `sign(X)`: for every `h ∈ V(0, T)`, `∫_0^T h dB' = ∫_0^T h g dB` almost surely.

For a generator `e 1_{[a, b)}` of the elementary processes,
`∫_0^T e 1_{[a, b)} g dB = e ∫_a^b g dB = e (B'_b - B'_a)`, by the additivity of the integral over
intervals (Theorem 3.2.1 (i)) and since the `ℱ_a`-measurable factor `e` comes out of the integral
on `[a, b]`. By linearity (Theorem 3.2.1 (ii)), `∫_0^T φ g dB = ∫_0^T φ dB'` for every elementary
process `φ`. For `h ∈ V(0, T)`, elementary processes `φ_n` approximate `h` in probability, and as
`|g| ≤ 1`, `φ_n g` approximate `h g` at least as well. So `∫_0^T φ_n dB'` tends in probability to
`∫_0^T h dB'` and `∫_0^T φ_n g dB` to `∫_0^T h g dB` (Øksendal (3.3.1)), and limits in
probability agree almost surely.

## Main results

* `AnalysisBase.Stochastic.itoIntegralW_elementary_mul_ae_eq`: the change of integrator for an
  elementary process.
* `AnalysisBase.Stochastic.itoIntegral_ae_eq_itoIntegral_mul`: `∫_0^T h dB' = ∫_0^T h g dB`
  almost surely, for `h ∈ V(0, T)` (Øksendal, Example 5.3.2).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section Helpers

variable {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Multiplying by a factor of absolute value at most `1` does not increase a square (for the
integrands `g = sign(X)` of Øksendal, Example 5.3.2). -/
private lemma sq_mul_le_sq_of_abs_le_one (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) : (x * y) ^ 2 ≤ x ^ 2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg x) ((sq_le_one_iff_abs_le_one y).2 hy)

/-- A bounded jointly measurable process is square integrable on `[S, T] × Ω` for a finite `P`,
so that it lies in `V(S, T)` once adapted (used for Øksendal, Example 5.3.2). -/
private lemma memLp_of_abs_le' [IsFiniteMeasure P] {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) {C : ℝ} (hC : ∀ t ω, |f t ω| ≤ C) :
    MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P) :=
  MemLp.of_bound hfm.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
    rw [Real.norm_eq_abs]
    exact hC z.1 z.2)

/-- The process of a generator is adapted; a copy of the private `ElementaryGen.adapted_process`
of `AnalysisBase.Stochastic.ItoClass` (used for Øksendal, Example 5.3.2). -/
private lemma adapted_gen_process {S T : ℝ≥0} (γ : ElementaryGen ℱ S T) :
    Adapted ℱ γ.process := by
  intro t
  change Measurable[ℱ t] fun ω ↦ (Set.Ico γ.a γ.b).indicator 1 t * γ.e ω
  by_cases ht : t ∈ Set.Ico γ.a γ.b
  · exact (γ.measurable_e.mono (ℱ.mono ht.1) le_rfl).const_mul _
  · simp only [Set.indicator_of_notMem ht, zero_mul]
    exact measurable_const

/-- An elementary process is adapted; a copy of the private `adapted_sum_process` of
`AnalysisBase.Stochastic.ItoFormulaApprox` (used for Øksendal, Example 5.3.2). -/
private lemma adapted_elementary_sum {S T : ℝ≥0} (φ : ElementaryGen ℱ S T →₀ ℝ) :
    Adapted ℱ fun s ω ↦ φ.sum fun γ c ↦ c * γ.process s ω := by
  intro s
  change Measurable[ℱ s] fun ω ↦
    ∑ γ ∈ φ.support, φ γ * ((Set.Ico γ.a γ.b).indicator 1 s * γ.e ω)
  refine Finset.measurable_sum _ fun γ _ ↦ measurable_const.mul ?_
  by_cases h : s ∈ Set.Ico γ.a γ.b
  · exact measurable_const.mul (γ.measurable_e.mono (ℱ.mono h.1) le_rfl)
  · simp only [Set.indicator_of_notMem h, zero_mul]
    exact measurable_const

/-- The process of a generator times a process bounded by `1` is bounded by a bound of the
coefficient (used for Øksendal, Example 5.3.2). -/
private lemma abs_process_mul_le {S T : ℝ≥0} (γ : ElementaryGen ℱ S T) {C : ℝ}
    (hC : ∀ ω, |γ.e ω| ≤ C) {g : ℝ≥0 → Ω → ℝ} (hg1 : ∀ t ω, |g t ω| ≤ 1) (t : ℝ≥0) (ω : Ω) :
    |γ.process t ω * g t ω| ≤ C := by
  rw [abs_mul]
  calc |γ.process t ω| * |g t ω| ≤ C * 1 :=
        mul_le_mul (γ.abs_process_le hC t ω) (hg1 t ω) (abs_nonneg _)
          ((abs_nonneg _).trans (hC ω))
    _ = C := mul_one C

/-- The Itô integral of the zero process is `0` (Øksendal, Theorem 3.2.1 (ii)); a copy of the
private `itoIntegral_zero_process` of `AnalysisBase.Stochastic.ItoBrownianIntegral` (used for
Øksendal, Example 5.3.2). -/
private lemma itoIntegral_zero_fun (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} :
    itoIntegral B ℱ P S T (fun _ _ ↦ 0) = 0 := by
  have h := itoIntegral_const_mul_add hB (S := S) (T := T) (f := fun _ _ ↦ (0 : ℝ))
    (g := fun _ _ ↦ (0 : ℝ)) measurable_const (fun _ ↦ measurable_const) MemLp.zero'
    measurable_const (fun _ ↦ measurable_const) MemLp.zero' 1
  simp only [mul_zero, add_zero, one_smul] at h
  simpa using h

/-- **Additivity over intervals** (Øksendal, Theorem 3.2.1 (i)) for `S ≤ U ≤ T`, including the
degenerate cases `S = U` and `U = T` (used for Øksendal, Example 5.3.2). -/
private lemma itoIntegral_add_itoIntegral_of_le (hB : IsFilteredPreBrownianReal B ℱ P)
    {S U T : ℝ≥0} (hSU : S ≤ U) (hUT : U ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    itoIntegral B ℱ P S T f = itoIntegral B ℱ P S U f + itoIntegral B ℱ P U T f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rcases hSU.lt_or_eq with hSU | rfl
  · rcases hUT.lt_or_eq with hUT | rfl
    · exact itoIntegral_add_itoIntegral hB hSU hUT hfm hfa hf
    · rw [itoIntegral_self, add_zero]
  · rw [itoIntegral_self, zero_add]

end Helpers

section Generator

variable {B B' : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g : ℝ≥0 → Ω → ℝ}

/-- The increments of `B' = ∫_0^· g dB` are Itô integrals: `B'_b - B'_a = ∫_a^b g dB` almost surely
(Øksendal, Theorem 3.2.1 (i); used for Example 5.3.2). -/
private lemma sub_ae_eq_itoIntegral (hB : IsFilteredPreBrownianReal B ℱ P)
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g) (hg1 : ∀ t ω, |g t ω| ≤ 1)
    {T : ℝ≥0} (hB'g : ∀ t ≤ T, B' t =ᵐ[P] itoIntegralW B ℱ P 0 t g) {a b : ℝ≥0} (hab : a ≤ b)
    (hbT : b ≤ T) :
    (fun ω ↦ B' b ω - B' a ω) =ᵐ[P] itoIntegral B ℱ P a b g := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hgL : ∀ t : ℝ≥0, MemLp (Function.uncurry g) 2 ((timeVolume 0 t).prod P) :=
    fun t ↦ memLp_of_abs_le' hgm hg1
  have hb := (hB'g b hbT).trans (itoIntegralW_ae_eq_itoIntegral hB zero_le hgm hga (hgL b))
  have ha := (hB'g a (hab.trans hbT)).trans
    (itoIntegralW_ae_eq_itoIntegral hB zero_le hgm hga (hgL a))
  have hadd := itoIntegral_add_itoIntegral_of_le hB (zero_le : (0 : ℝ≥0) ≤ a) hab hgm hga (hgL b)
  filter_upwards [hb, ha, Lp.coeFn_add (itoIntegral B ℱ P 0 a g) (itoIntegral B ℱ P a b g)]
    with ω h1 h2 h3
  rw [h1, h2, hadd, h3, Pi.add_apply]
  ring

/-- **The change of integrator for a generator** (groundwork for Øksendal, Example 5.3.2): for a
generator `e 1_{[a, b)}` on `[0, T]`, `∫_0^T e 1_{[a, b)} g dB = e (B'_b - B'_a)` almost surely.
The proof uses the additivity over intervals (Theorem 3.2.1 (i)) and takes the `ℱ_a`-measurable
factor `e` out of the integral on `[a, b]`. -/
private lemma itoIntegral_process_mul_ae_eq (hB : IsFilteredPreBrownianReal B ℱ P)
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g) (hg1 : ∀ t ω, |g t ω| ≤ 1)
    {T : ℝ≥0} (hB'g : ∀ t ≤ T, B' t =ᵐ[P] itoIntegralW B ℱ P 0 t g) (γ : ElementaryGen ℱ 0 T) :
    itoIntegral B ℱ P 0 T (fun t ω ↦ γ.process t ω * g t ω) =ᵐ[P]
      fun ω ↦ γ.e ω * (B' γ.b ω - B' γ.a ω) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C, hC⟩ := γ.bounded_e
  -- The process `k = e 1_{[a, b)} g` lies in `V(0, T)`.
  have hk_m : Measurable (Function.uncurry fun t ω ↦ γ.process t ω * g t ω) :=
    γ.measurable_process.mul hgm
  have hk_a : Adapted ℱ fun t ω ↦ γ.process t ω * g t ω :=
    fun t ↦ (adapted_gen_process γ t).mul (hga t)
  have hk_L : ∀ S U : ℝ≥0, MemLp (Function.uncurry fun t ω ↦ γ.process t ω * g t ω) 2
      ((timeVolume S U).prod P) := fun S U ↦ memLp_of_abs_le' hk_m (abs_process_mul_le γ hC hg1)
  -- `∫_0^T k dB = ∫_a^b k dB`, since `k` vanishes off `[a, b)`.
  have hsplit : itoIntegral B ℱ P 0 T (fun t ω ↦ γ.process t ω * g t ω) =
      itoIntegral B ℱ P γ.a γ.b (fun t ω ↦ γ.process t ω * g t ω) := by
    have hl : itoIntegral B ℱ P 0 γ.a (fun t ω ↦ γ.process t ω * g t ω) = 0 := by
      rw [itoIntegral_congr_ae (g := fun _ _ ↦ 0) ?_, itoIntegral_zero_fun hB]
      filter_upwards [ae_lt_of_timeVolume_prod (P := P) 0 γ.a] with z hz
      have hnot : z.1 ∉ Set.Ico γ.a γ.b := fun hm ↦ (not_le.2 hz) hm.1
      change γ.process z.1 z.2 * g z.1 z.2 = 0
      simp [ElementaryGen.process, Set.indicator_of_notMem hnot]
    have hr : itoIntegral B ℱ P γ.b T (fun t ω ↦ γ.process t ω * g t ω) = 0 := by
      rw [itoIntegral_congr_ae (g := fun _ _ ↦ 0) ?_, itoIntegral_zero_fun hB]
      filter_upwards [ae_le_of_timeVolume_prod (P := P) γ.b T] with z hz
      have hnot : z.1 ∉ Set.Ico γ.a γ.b := fun hm ↦ (not_le.2 hm.2) hz
      change γ.process z.1 z.2 * g z.1 z.2 = 0
      simp [ElementaryGen.process, Set.indicator_of_notMem hnot]
    rw [itoIntegral_add_itoIntegral_of_le hB zero_le (γ.a_le_b.trans γ.b_le) hk_m hk_a
      (hk_L 0 T), itoIntegral_add_itoIntegral_of_le hB γ.a_le_b γ.b_le hk_m hk_a (hk_L 0 T),
      hl, hr, zero_add, add_zero]
  -- On `[a, b]`, `k = e f` with `f = 1_{[a, b)} g` adapted.
  obtain ⟨f, hf⟩ : ∃ f : ℝ≥0 → Ω → ℝ,
      f = fun t ω ↦ (Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) t * g t ω := ⟨_, rfl⟩
  have hf_m : Measurable (Function.uncurry f) := by
    rw [hf]
    exact ((measurable_one.indicator measurableSet_Ico).comp measurable_fst).mul hgm
  have hf_a : Adapted ℱ f := by
    rw [hf]
    exact fun t ↦ (hga t).const_mul _
  have hf_b : ∀ t ω, |f t ω| ≤ 1 := by
    intro t ω
    rw [hf, abs_mul]
    by_cases ht : t ∈ Set.Ico γ.a γ.b
    · simpa [Set.indicator_of_mem ht] using hg1 t ω
    · simp [Set.indicator_of_notMem ht]
  have hf_L : MemLp (Function.uncurry f) 2 ((timeVolume γ.a γ.b).prod P) :=
    memLp_of_abs_le' hf_m hf_b
  have hf_W : f ∈ itoClassW ℱ P γ.a γ.b := mem_itoClassW_of_memLp hf_m hf_a hf_L
  have hkf : (fun t ω ↦ γ.process t ω * g t ω) = fun t ω ↦ γ.e ω * f t ω := by
    funext t ω
    rw [hf]
    simp only [ElementaryGen.process]
    ring
  have e1 : itoIntegral B ℱ P γ.a γ.b (fun t ω ↦ γ.process t ω * g t ω) =ᵐ[P]
      itoIntegralW B ℱ P γ.a γ.b (fun t ω ↦ γ.e ω * f t ω) := by
    rw [← hkf]
    exact (itoIntegralW_ae_eq_itoIntegral hB γ.a_le_b hk_m hk_a (hk_L _ _)).symm
  have e2 := itoIntegralW_mul_left_ae hB γ.a_le_b γ.measurable_e hf_W
  have e3 := itoIntegralW_ae_eq_itoIntegral hB γ.a_le_b hf_m hf_a hf_L
  have e4 : itoIntegral B ℱ P γ.a γ.b f = itoIntegral B ℱ P γ.a γ.b g := by
    refine itoIntegral_congr_ae ?_
    filter_upwards [ae_le_of_timeVolume_prod (P := P) γ.a γ.b,
      ae_lt_of_timeVolume_prod (P := P) γ.a γ.b] with z hz1 hz2
    change f z.1 z.2 = g z.1 z.2
    rw [hf]
    simp [Set.indicator_of_mem (show z.1 ∈ Set.Ico γ.a γ.b from ⟨hz1, hz2⟩)]
  have e5 := sub_ae_eq_itoIntegral hB hgm hga hg1 hB'g γ.a_le_b γ.b_le
  rw [hsplit]
  filter_upwards [e1, e2, e3, e5] with ω h1 h2 h3 h5
  rw [h1, h2, h3, e4, ← h5]

end Generator

section Elementary

variable {B B' : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g : ℝ≥0 → Ω → ℝ}

/-- **The change of integrator for an elementary process** (groundwork for Øksendal,
Example 5.3.2): if `B'_t = ∫_0^t g dB` for `t ≤ T`, for a jointly measurable adapted `g` with
`|g| ≤ 1`, then for an elementary process `φ = ∑ c e 1_{[a, b)}` on `[0, T]`,
`∫_0^T φ g dB = ∑ c e (B'_b - B'_a)` almost surely, which is `∫_0^T φ dB'` when `B'` is a Brownian
motion for `ℱ`. The proof uses the linearity of the integral (Theorem 3.2.1 (ii)). -/
theorem itoIntegralW_elementary_mul_ae_eq (hB : IsFilteredPreBrownianReal B ℱ P)
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g) (hg1 : ∀ t ω, |g t ω| ≤ 1)
    {T : ℝ≥0} (hB'g : ∀ t ≤ T, B' t =ᵐ[P] itoIntegralW B ℱ P 0 t g)
    (φ : ElementaryGen ℱ 0 T →₀ ℝ) :
    itoIntegralW B ℱ P 0 T (fun t ω ↦ (φ.sum fun γ c ↦ c * γ.process t ω) * g t ω) =ᵐ[P]
      fun ω ↦ φ.sum fun γ c ↦ c * (γ.e ω * (B' γ.b ω - B' γ.a ω)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hrw : (fun t ω ↦ (φ.sum fun γ c ↦ c * γ.process t ω) * g t ω) =
      fun t ω ↦ ∑ γ ∈ φ.support, φ γ * (γ.process t ω * g t ω) := by
    funext t ω
    rw [Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ mul_assoc _ _ _
  have hk_m : ∀ γ : ElementaryGen ℱ 0 T,
      Measurable (Function.uncurry fun t ω ↦ γ.process t ω * g t ω) :=
    fun γ ↦ γ.measurable_process.mul hgm
  have hk_a : ∀ γ : ElementaryGen ℱ 0 T, Adapted ℱ fun t ω ↦ γ.process t ω * g t ω :=
    fun γ t ↦ (adapted_gen_process γ t).mul (hga t)
  have hk_L : ∀ γ : ElementaryGen ℱ 0 T, MemLp (Function.uncurry fun t ω ↦ γ.process t ω * g t ω)
      2 ((timeVolume 0 T).prod P) := fun γ ↦ by
    obtain ⟨C, hC⟩ := γ.bounded_e
    exact memLp_of_abs_le' (hk_m γ) (abs_process_mul_le γ hC hg1)
  have hk_W : ∀ γ : ElementaryGen ℱ 0 T,
      (fun t ω ↦ γ.process t ω * g t ω) ∈ itoClassW ℱ P 0 T :=
    fun γ ↦ mem_itoClassW_of_memLp (hk_m γ) (hk_a γ) (hk_L γ)
  have hmem : ∀ γ ∈ φ.support,
      (fun t ω ↦ φ γ * (γ.process t ω * g t ω)) ∈ itoClassW ℱ P 0 T := fun γ _ ↦
    mem_itoClassW_of_memLp (measurable_const.mul (hk_m γ)) (fun t ↦ (hk_a γ t).const_mul _)
      ((hk_L γ).const_mul _)
  have hγ : ∀ γ ∈ φ.support, itoIntegralW B ℱ P 0 T (fun t ω ↦ φ γ * (γ.process t ω * g t ω))
      =ᵐ[P] fun ω ↦ φ γ * (γ.e ω * (B' γ.b ω - B' γ.a ω)) := by
    intro γ _
    filter_upwards [itoIntegralW_mul_left_ae hB zero_le (ξ := fun _ ↦ φ γ) measurable_const
        (hk_W γ), itoIntegralW_ae_eq_itoIntegral hB zero_le (hk_m γ) (hk_a γ) (hk_L γ),
      itoIntegral_process_mul_ae_eq hB hgm hga hg1 hB'g γ] with ω h1 h2 h3
    rw [h1, h2, h3]
  rw [hrw]
  refine (itoIntegralW_finset_sum_ae hB zero_le φ.support hmem).trans ?_
  filter_upwards [(eventually_all_finset φ.support).2 hγ] with ω hω
  exact Finset.sum_congr rfl hω

end Elementary

/-- **Change of integrator** (groundwork for the weak existence in Øksendal, Example 5.3.2, where
`B̃ = ∫ sign(X) dX` and `∫ sign(X) dB̃ = ∫ sign(X)² dX = X`): if `B` and `B'` are Brownian motions
for `ℱ` and `B'_t = ∫_0^t g dB` for `t ≤ T`, for a jointly measurable adapted `g` with `|g| ≤ 1`,
then `∫_0^T h dB' = ∫_0^T h g dB` almost surely for every `h ∈ V(0, T)`. The proof uses the
linearity and additivity of the integral (Theorem 3.2.1 (i), (ii)) and its continuity in
probability. -/
theorem itoIntegral_ae_eq_itoIntegral_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B B' : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hB' : IsFilteredPreBrownianReal B' ℱ P)
    {g : ℝ≥0 → Ω → ℝ} (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : ∀ t ω, |g t ω| ≤ 1) {T : ℝ≥0} (hB'g : ∀ t ≤ T, B' t =ᵐ[P] itoIntegralW B ℱ P 0 t g)
    {h : ℝ≥0 → Ω → ℝ} (hhm : Measurable (Function.uncurry h)) (hha : Adapted ℱ h)
    (hh : MemLp (Function.uncurry h) 2 ((timeVolume 0 T).prod P)) :
    itoIntegral B' ℱ P 0 T h =ᵐ[P] itoIntegral B ℱ P 0 T (fun t ω ↦ h t ω * g t ω) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  -- `h g` lies in `V(0, T)`.
  have hhgm : Measurable (Function.uncurry fun t ω ↦ h t ω * g t ω) := hhm.mul hgm
  have hhga : Adapted ℱ fun t ω ↦ h t ω * g t ω := fun t ↦ (hha t).mul (hga t)
  have hhg : MemLp (Function.uncurry fun t ω ↦ h t ω * g t ω) 2 ((timeVolume 0 T).prod P) :=
    hh.of_le hhgm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      change ‖h z.1 z.2 * g z.1 z.2‖ ≤ ‖h z.1 z.2‖
      rw [norm_mul, Real.norm_eq_abs (g _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hg _ _))
  -- Elementary processes `φ_n` approximate `h` in probability.
  obtain ⟨φ, hφ⟩ := exists_elementary_tendsto_lintegral_sq_sub hhm hha
    (mem_itoClassW_of_memLp hhm hha hh).2.2
  have h1 := tendstoInMeasure_itoIntegralW hB' zero_le
    (fun ω ↦ (hhm.comp measurable_prodMk_right).aemeasurable) hφ
  -- Their products with `g` approximate `h g` at least as well, since `|g| ≤ 1`.
  have hFW : ∀ n, (fun t ω ↦ ((φ n).sum fun γ c ↦ c * γ.process t ω) * g t ω) ∈
      itoClassW ℱ P 0 T := by
    intro n
    obtain ⟨-, -, hfin⟩ := sum_process_mem_itoClassW (P := P) (φ n) 0 T
    refine ⟨(measurable_uncurry_sum_process (φ n)).mul hgm,
      fun t ↦ (adapted_elementary_sum (φ n) t).mul (hga t), ?_⟩
    filter_upwards [hfin] with ω hω
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_) hω
    exact sq_mul_le_sq_of_abs_le_one _ (hg t ω)
  have hle : ∀ (n : ℕ) (ω : Ω),
      ∫⁻ t, ENNReal.ofReal ((((φ n).sum fun γ c ↦ c * γ.process t ω) * g t ω -
        h t ω * g t ω) ^ 2) ∂(timeVolume 0 T) ≤
      ∫⁻ t, ENNReal.ofReal ((((φ n).sum fun γ c ↦ c * γ.process t ω) - h t ω) ^ 2)
        ∂(timeVolume 0 T) := fun n ω ↦
    lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (by
      rw [← sub_mul]
      exact sq_mul_le_sq_of_abs_le_one _ (hg t ω))
  have h2 := tendstoInMeasure_itoIntegralW_of_tendsto hB zero_le hFW
    (f := fun t ω ↦ h t ω * g t ω) (fun ω ↦ (hhgm.comp measurable_prodMk_right).aemeasurable)
    (fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hφ ε hε)
      (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ le_trans hω (hle n ω)))
  -- The integrals of the products are the integrals of `φ_n` against `B'`.
  have h3 : ∀ n, itoIntegralW B ℱ P 0 T
      (fun t ω ↦ ((φ n).sum fun γ c ↦ c * γ.process t ω) * g t ω) =ᵐ[P]
        elementaryIntegral B' ℱ P 0 T (φ n) := fun n ↦
    (itoIntegralW_elementary_mul_ae_eq hB hgm hga hg hB'g (φ n)).trans
      (elementaryIntegral_ae_eq hB' (φ n)).symm
  have h4 := tendstoInMeasure_ae_unique h1 (h2.congr_left h3)
  exact (itoIntegralW_ae_eq_itoIntegral hB' zero_le hhm hha hh).symm.trans
    (h4.trans (itoIntegralW_ae_eq_itoIntegral hB zero_le hhgm hhga hhg))

end AnalysisBase.Stochastic
