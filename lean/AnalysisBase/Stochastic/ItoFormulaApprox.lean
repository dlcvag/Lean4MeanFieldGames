/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcess
import AnalysisBase.Stochastic.ItoContinuousPaths
import AnalysisBase.Stochastic.ItoFormulaElementary
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegralWContinuity
import AnalysisBase.Stochastic.ItoIsometry

/-! # Itô processes with elementary coefficients approximate an Itô process

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.1.2. Let
`X_s = X_0 + ∫_0^s u dr + ∫_0^s v dB` be an Itô process, and let `φ_k` and `ψ_k` be elementary
processes on `[0, t]` with `∫_0^t |φ_k - u| dr → 0` and `∫_0^t (ψ_k - v)² dr → 0` in probability.
Then the Itô processes with elementary coefficients `X_0 + ∫_0^s φ_k dr + ∫_0^s ψ_k dB` converge to
`X_s` in probability, for each `s ≤ t`.

The `dB`-integral of an approximation is the indefinite integral `elementaryIntegralProcess`. It is
almost surely the integral `itoIntegralW` on `[0, s]`, since the parts on `[0, s]` of the
generators of `ψ_k` form an elementary process on `[0, s]` with the same values before `s`. The
`dB`-terms then converge by the continuity in probability of `itoIntegralW`, and the drift terms
because `|∫_0^s (φ_k - u) dr| ≤ ∫_0^t |φ_k - u| dr` wherever `u` is integrable.

## Main results

* `AnalysisBase.Stochastic.measurable_uncurry_sum_process`,
  `AnalysisBase.Stochastic.sum_process_mem_itoClassW`: an elementary process is jointly measurable,
  and it is in the class `W` of every interval.
* `AnalysisBase.Stochastic.elementaryIntegralProcess_ae_eq_itoIntegralW`: the indefinite integral
  of an elementary process is almost surely its integral `itoIntegralW`.
* `AnalysisBase.Stochastic.TendstoInMeasure.add`: limits in measure of real functions add up.
* `AnalysisBase.Stochastic.tendstoInMeasure_elementaryItoProcess`: the Itô processes with
  elementary coefficients converge to the Itô process in probability at each time. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Elementary processes are in the class `W` -/

section Elementary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {S T : ℝ≥0}

/-- An elementary process `∑ c e 1_[a, b)` is jointly measurable in time and outcome. -/
theorem measurable_uncurry_sum_process (φ : ElementaryGen ℱ S T →₀ ℝ) :
    Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ φ.sum fun γ c ↦ c * γ.process s ω) := by
  have h : (Function.uncurry fun (s : ℝ≥0) ω ↦ φ.sum fun γ c ↦ c * γ.process s ω) =
      fun p : ℝ≥0 × Ω ↦ ∑ γ ∈ φ.support, φ γ * ((Set.Ico γ.a γ.b).indicator 1 p.1 * γ.e p.2) :=
    rfl
  rw [h]
  refine Finset.measurable_sum _ fun γ _ ↦ measurable_const.mul ?_
  exact ((measurable_one.indicator measurableSet_Ico).comp measurable_fst).mul
    ((γ.measurable_e.mono (ℱ.le _) le_rfl).comp measurable_snd)

/-- An elementary process is adapted. -/
private lemma adapted_sum_process (φ : ElementaryGen ℱ S T →₀ ℝ) :
    Adapted ℱ fun s ω ↦ φ.sum fun γ c ↦ c * γ.process s ω := by
  intro s
  change Measurable[ℱ s] fun ω ↦ ∑ γ ∈ φ.support, φ γ * ((Set.Ico γ.a γ.b).indicator 1 s * γ.e ω)
  refine Finset.measurable_sum _ fun γ _ ↦ measurable_const.mul ?_
  by_cases h : s ∈ Set.Ico γ.a γ.b
  · exact measurable_const.mul (γ.measurable_e.mono (ℱ.mono h.1) le_rfl)
  · simp only [Set.indicator_of_notMem h, zero_mul]
    exact measurable_const

/-- An elementary process is bounded by `∑ |c| C`, with `C` a bound of `e`. -/
private lemma abs_sum_process_le (ψ : ElementaryGen ℱ S T →₀ ℝ) (s : ℝ≥0) (ω : Ω) :
    |ψ.sum fun γ c ↦ c * γ.process s ω| ≤ ∑ γ ∈ ψ.support, |ψ γ| * γ.bounded_e.choose := by
  unfold Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  change |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s * γ.e ω| ≤ _
  rw [abs_mul]
  have h1 : |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s| ≤ 1 := by
    by_cases h : s ∈ Set.Ico γ.a γ.b
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  calc |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s| * |γ.e ω| ≤ 1 * γ.bounded_e.choose :=
        mul_le_mul h1 (γ.bounded_e.choose_spec ω) (abs_nonneg _) zero_le_one
    _ = γ.bounded_e.choose := one_mul _

/-- The path of an elementary process is integrable for a finite measure. -/
private lemma integrable_sum_process (φ : ElementaryGen ℱ S T →₀ ℝ) (ω : Ω) (μ : Measure ℝ≥0)
    [IsFiniteMeasure μ] : Integrable (fun r ↦ φ.sum fun γ c ↦ c * γ.process r ω) μ := by
  unfold Finsupp.sum
  refine integrable_finsetSum _ fun γ _ ↦ ?_
  change Integrable (fun r ↦ φ γ * ((Set.Ico γ.a γ.b).indicator 1 r * γ.e ω)) μ
  exact (((integrable_const (1 : ℝ)).indicator measurableSet_Ico).mul_const (γ.e ω)).const_mul _

/-- **An elementary process is in the class `W`** of every interval `[U, V]` (Øksendal,
Definition 3.3.2): it is jointly measurable and adapted, and its paths are bounded, so that
`∫_U^V φ² dr < ∞` for every outcome. -/
theorem sum_process_mem_itoClassW (φ : ElementaryGen ℱ S T →₀ ℝ) (U V : ℝ≥0) :
    (fun (s : ℝ≥0) ω ↦ φ.sum fun γ c ↦ c * γ.process s ω) ∈ itoClassW ℱ P U V := by
  have hb : ∀ᵐ ω ∂P, ∫⁻ r, ENNReal.ofReal ((φ.sum fun γ c ↦ c * γ.process r ω) ^ 2)
      ∂(timeVolume U V) < ∞ := by
    refine ae_of_all _ fun ω ↦ ?_
    calc ∫⁻ r, ENNReal.ofReal ((φ.sum fun γ c ↦ c * γ.process r ω) ^ 2) ∂(timeVolume U V)
        ≤ ∫⁻ _, ENNReal.ofReal ((∑ γ ∈ φ.support, |φ γ| * γ.bounded_e.choose) ^ 2)
          ∂(timeVolume U V) := by
          refine lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal ?_
          have h := abs_le.1 (abs_sum_process_le φ r ω)
          exact sq_le_sq' h.1 h.2
      _ < ∞ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact ⟨measurable_uncurry_sum_process φ, adapted_sum_process φ, hb⟩

end Elementary

/-! ### The indefinite integral of an elementary process -/

/-- A constant sequence of real functions converges in measure to its value. -/
private lemma tendstoInMeasure_const_self {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    (g : α → ℝ) : TendstoInMeasure μ (fun _ : ℕ ↦ g) atTop g := by
  intro ε hε
  have h : ∀ x, ¬ ε ≤ edist (g x) (g x) := fun x ↦ by
    rw [edist_self]
    exact not_le.2 hε
  simp only [h, Set.ofPred_false, measure_empty]
  exact tendsto_const_nhds

section Integral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- **The indefinite integral of an elementary process is its Itô integral on `W`**: for a real
Brownian motion `B` for `ℱ` and an elementary process `ψ` on `[0, T]`, the indefinite integral
`elementaryIntegralProcess B ψ s` is almost surely the integral `itoIntegralW` on `[0, s]` of the
process of `ψ`, for every time `s`. -/
theorem elementaryIntegralProcess_ae_eq_itoIntegralW (hB : IsFilteredPreBrownianReal B ℱ P)
    {T : ℝ≥0} (ψ : ElementaryGen ℱ 0 T →₀ ℝ) (s : ℝ≥0) :
    elementaryIntegralProcess B ψ s =ᵐ[P]
      itoIntegralW B ℱ P 0 s (fun r ω ↦ ψ.sum fun γ c ↦ c * γ.process r ω) := by
  have h0s : (0 : ℝ≥0) ≤ s := zero_le
  -- the parts on `[0, s]` of the generators of `ψ`
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : ElementaryGen ℱ 0 s →₀ ℝ,
      ψ' = ψ.mapDomain fun γ ↦ γ.splitLeft s h0s := ⟨_, rfl⟩
  -- before `s`, the process of `ψ'` is that of `ψ`
  have hproc : ∀ r, r < s → ∀ ω, (ψ'.sum fun γ c ↦ c * γ.process r ω) =
      ψ.sum fun γ c ↦ c * γ.process r ω := by
    intro r hr ω
    rw [hψ', Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    exact Finsupp.sum_congr fun γ _ ↦ by rw [ElementaryGen.splitLeft_process γ h0s hr]
  -- almost every time of `[0, s]` is before `s`
  have hIcc : ∀ᵐ r ∂(timeVolume 0 s), r ∈ Set.Icc 0 s := ae_restrict_mem measurableSet_Icc
  have hlt : ∀ᵐ r ∂(timeVolume 0 s), r < s := by
    filter_upwards [hIcc, measure_eq_zero_iff_ae_notMem.1 (timeVolume_singleton 0 s s)]
      with r hr hrs
    exact lt_of_le_of_ne hr.2 hrs
  have hzero : ∀ ω, ∫⁻ r, ENNReal.ofReal (((ψ'.sum fun γ c ↦ c * γ.process r ω) -
      ψ.sum fun γ c ↦ c * γ.process r ω) ^ 2) ∂(timeVolume 0 s) = 0 := by
    intro ω
    calc _ = ∫⁻ _, 0 ∂(timeVolume 0 s) := lintegral_congr_ae (hlt.mono fun r hr ↦ by
            simp only [hproc r hr ω, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, ENNReal.ofReal_zero])
      _ = 0 := lintegral_zero
  -- so the constant sequence `ψ'` approximates the process of `ψ`
  have hW : TendstoInMeasure P (fun _ : ℕ ↦ ⇑(elementaryIntegral B ℱ P 0 s ψ')) atTop
      (itoIntegralW B ℱ P 0 s (fun r ω ↦ ψ.sum fun γ c ↦ c * γ.process r ω)) := by
    refine tendstoInMeasure_itoIntegralW hB h0s
      (fun ω ↦ ((measurable_uncurry_sum_process ψ).comp measurable_prodMk_right).aemeasurable)
      (φ := fun _ ↦ ψ') fun ε hε ↦ ?_
    simp [hzero, not_le.2 hε]
  have hae := tendstoInMeasure_ae_unique (tendstoInMeasure_const_self _) hW
  filter_upwards [elementaryIntegral_ae_eq hB ψ', hae] with ω hω h2
  rw [← h2, hω, elementaryIntegralProcess, hψ',
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  simp only [ElementaryGen.splitLeft_integrand_eq]

end Integral

/-! ### Sums of limits in measure -/

/-- **Limits in measure add up**: if `f n → F` and `g n → G` in `μ`-measure, for real functions,
then `f n + g n → F + G` in `μ`-measure. -/
theorem TendstoInMeasure.add {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f g : ℕ → α → ℝ} {F G : α → ℝ} (hf : TendstoInMeasure μ f atTop F)
    (hg : TendstoInMeasure μ g atTop G) :
    TendstoInMeasure μ (fun n x ↦ f n x + g n x) atTop (fun x ↦ F x + G x) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hsub : ∀ n, {x | ε ≤ dist (f n x + g n x) (F x + G x)} ⊆
      {x | ε / 2 ≤ dist (f n x) (F x)} ∪ {x | ε / 2 ≤ dist (g n x) (G x)} := by
    intro n x hx
    have hx' : ε ≤ dist (f n x + g n x) (F x + G x) := hx
    rw [Set.mem_union]
    rcases le_or_gt (ε / 2) (dist (f n x) (F x)) with h1 | h1
    · exact Or.inl h1
    · right
      change ε / 2 ≤ dist (g n x) (G x)
      linarith [dist_add_add_le (f n x) (g n x) (F x) (G x)]
  have hlim := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun n ↦ ?_
  exact (measure_mono (hsub n)).trans (measure_union_le _ _)

/-! ### Convergence at each time -/

section Approximation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B X u v : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- Lebesgue measure on `[0, s]` is at most Lebesgue measure on `[0, t]` for `s ≤ t`. -/
private lemma timeVolume_zero_le {s t : ℝ≥0} (hs : s ≤ t) : timeVolume 0 s ≤ timeVolume 0 t := by
  rw [timeVolume_eq_restrict le_rfl hs]
  exact Measure.restrict_le_self

/-- The drift integrals converge in probability: `|∫_0^s (φ_k - u) dr| ≤ ∫_0^t |φ_k - u| dr`
wherever `u` is integrable, which is almost surely. -/
private lemma tendstoInMeasure_drift (hX : IsItoProcess X u v B ℱ P) {t : ℝ≥0}
    {φ : ℕ → (ElementaryGen ℱ 0 t →₀ ℝ)}
    (hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ‖((φ k).sum fun γ c ↦ c * γ.process s ω) - u s ω‖ₑ ∂(timeVolume 0 t)}) atTop (𝓝 0))
    {s : ℝ≥0} (hs : s ≤ t) :
    TendstoInMeasure P
      (fun k ω ↦ ∫ r, ((φ k).sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume 0 s)) atTop
      (fun ω ↦ ∫ r, u r ω ∂(timeVolume 0 s)) := by
  have key : ∀ ω, (∀ t' : ℝ≥0, ∫⁻ r, ‖u r ω‖ₑ ∂(timeVolume 0 t') < ∞) → ∀ k,
      ENNReal.ofReal (dist (∫ r, ((φ k).sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume 0 s))
        (∫ r, u r ω ∂(timeVolume 0 s))) ≤
      ∫⁻ r, ‖((φ k).sum fun γ c ↦ c * γ.process r ω) - u r ω‖ₑ ∂(timeVolume 0 t) := by
    intro ω hω k
    have hu : Integrable (fun r ↦ u r ω) (timeVolume 0 s) :=
      ⟨(hX.measurable_drift.comp measurable_prodMk_right).aestronglyMeasurable,
        hasFiniteIntegral_iff_enorm.2 (hω s)⟩
    rw [dist_eq_norm, ← integral_sub (integrable_sum_process (φ k) ω _) hu,
      ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono' (timeVolume_zero_le hs) le_rfl)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hφ ε hε)
    (fun _ ↦ zero_le) fun k ↦ ?_
  refine measure_mono_ae (hX.ae_lintegral_drift_lt_top.mono fun ω hω hmem ↦ ?_)
  exact (ENNReal.ofReal_le_ofReal hmem).trans (key ω hω k)

/-- The `dB`-terms converge in probability: the indefinite integrals of `ψ_k` are almost surely
their integrals `itoIntegralW` on `[0, s]`, and these converge by continuity. -/
private lemma tendstoInMeasure_dB (hB : IsFilteredPreBrownianReal B ℱ P)
    (hX : IsItoProcess X u v B ℱ P) {t : ℝ≥0} {ψ : ℕ → (ElementaryGen ℱ 0 t →₀ ℝ)}
    (hψ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ENNReal.ofReal ((((ψ k).sum fun γ c ↦ c * γ.process s ω) - v s ω) ^ 2)
        ∂(timeVolume 0 t)}) atTop (𝓝 0))
    {s : ℝ≥0} (hs : s ≤ t) :
    TendstoInMeasure P (fun k ↦ elementaryIntegralProcess B (ψ k) s) atTop
      (itoIntegralW B ℱ P 0 s v) := by
  have hv : Measurable (Function.uncurry v) ∧ Adapted ℱ v ∧
      ∀ᵐ ω ∂P, ∫⁻ r, ENNReal.ofReal (v r ω ^ 2) ∂(timeVolume 0 s) < ∞ := hX.mem_itoClassW s
  have hlim : TendstoInMeasure P (fun k ↦ itoIntegralW B ℱ P 0 s
      (fun r ω ↦ (ψ k).sum fun γ c ↦ c * γ.process r ω)) atTop (itoIntegralW B ℱ P 0 s v) := by
    refine tendstoInMeasure_itoIntegralW_of_tendsto hB (zero_le : (0 : ℝ≥0) ≤ s)
      (fun k ↦ sum_process_mem_itoClassW (ψ k) 0 s)
      (fun ω ↦ (hv.1.comp measurable_prodMk_right).aemeasurable) fun ε hε ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hψ ε hε)
      (fun _ ↦ zero_le) fun k ↦ ?_
    refine measure_mono fun ω hω ↦ ?_
    exact le_trans hω (lintegral_mono' (timeVolume_zero_le hs) le_rfl)
  exact hlim.congr_left fun k ↦ (elementaryIntegralProcess_ae_eq_itoIntegralW hB (ψ k) s).symm

/-- **The Itô processes with elementary coefficients converge at each time** (Øksendal, proof of
Theorem 4.1.2): let `B` be a real Brownian motion for `ℱ` and `X` the Itô process
`dX = u dt + v dB`, and let `φ_k` and `ψ_k` be elementary processes on `[0, t]` with
`∫_0^t |φ_k - u| dr → 0` and `∫_0^t (ψ_k - v)² dr → 0` in probability. Then, for every `s ≤ t`,
`X_0 + ∫_0^s φ_k dr + ∫_0^s ψ_k dB → X_s` in probability. -/
theorem tendstoInMeasure_elementaryItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B X u v : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hX : IsItoProcess X u v B ℱ P) {t : ℝ≥0}
    {φ ψ : ℕ → (ElementaryGen ℱ 0 t →₀ ℝ)}
    (hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ‖((φ k).sum fun γ c ↦ c * γ.process s ω) - u s ω‖ₑ ∂(timeVolume 0 t)}) atTop (𝓝 0))
    (hψ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ENNReal.ofReal ((((ψ k).sum fun γ c ↦ c * γ.process s ω) - v s ω) ^ 2)
        ∂(timeVolume 0 t)}) atTop (𝓝 0))
    {s : ℝ≥0} (hs : s ≤ t) :
    TendstoInMeasure P (fun k ↦ elementaryItoProcess B (X 0) (φ k) (ψ k) s) atTop (X s) := by
  have h := TendstoInMeasure.add (TendstoInMeasure.add (tendstoInMeasure_const_self (X 0))
    (tendstoInMeasure_drift hX hφ hs)) (tendstoInMeasure_dB hB hX hψ hs)
  exact h.congr_right (hX.ae_eq s).symm

end Approximation

end AnalysisBase.Stochastic
