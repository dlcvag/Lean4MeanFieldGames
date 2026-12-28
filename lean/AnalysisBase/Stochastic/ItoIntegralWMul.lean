/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIsometry

/-!
# An `ℱ_S`-measurable factor comes out of the Itô integral on `W(S, T)`

Øksendal, *Stochastic Differential Equations*, Section 3.3: for a Brownian motion `B` for the
filtration `ℱ`, a process `f` of the class `W(S, T)` and an `ℱ_S`-measurable random variable `ξ`,
`∫_S^T ξ f dB = ξ ∫_S^T f dB` almost surely. The factor `ξ` need not be bounded or integrable, and
`ξ f` need not lie in `W(S, T)`, since it need not be adapted before `S`.

Elementary processes `φ_n` approximate `f` in probability
(`exists_elementary_tendsto_lintegral_sq_sub`). Multiplying the coefficient of each generator of
`φ_n` by the truncation `ξ_n = max (-n) (min n ξ)`, which is bounded and `ℱ_S`-measurable, gives
elementary processes `ψ_n = ξ_n φ_n`, with `∫_S^T ψ_n dB = ξ_n ∫_S^T φ_n dB` almost surely. Where
`|ξ| ≤ n`, `ξ_n = ξ`, so there `∫_S^T (ψ_n - ξ f)² dt = ξ² ∫_S^T (φ_n - f)² dt` and
`|ξ_n ∫_S^T φ_n dB - ξ ∫_S^T f dB| = |ξ| |∫_S^T φ_n dB - ∫_S^T f dB|`, while `P(|ξ| > n) → 0`.
Multiplying by a finite random factor keeps a sequence that tends to `0` in probability tending to
`0` in probability. So `ψ_n` approximates `ξ f`, and `∫_S^T ψ_n dB` tends in probability both to
`∫_S^T ξ f dB` (`tendstoInMeasure_itoIntegralW`) and to `ξ ∫_S^T f dB`. Limits in probability agree
almost surely.

For an `ℱ_0`-measurable `ξ`, the class `W(S, T)` is stable under multiplication by `ξ`, and so are
the Itô processes of Definition 4.1.1: if `dX = u dt + v dB`, then `d(ξ X) = ξ u dt + ξ v dB`.

## Main results

* `AnalysisBase.Stochastic.itoIntegralW_mul_left_ae`: `∫_S^T ξ f dB = ξ ∫_S^T f dB` almost surely,
  for an `ℱ_S`-measurable `ξ`.
* `AnalysisBase.Stochastic.mul_left_mem_itoClassW`: `ξ f ∈ W(S, T)` for an `ℱ_0`-measurable `ξ`.
* `AnalysisBase.Stochastic.IsItoProcess.mul_left`,
  `AnalysisBase.Stochastic.IsContinuousItoProcess.mul_left`: `ξ X` is the Itô process
  `d(ξ X) = ξ u dt + ξ v dB`, for an `ℱ_0`-measurable `ξ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The measures of the sets `{|ξ| > n}` tend to `0`, for a finite measure. -/
private lemma tendsto_measure_lt_abs {P : Measure Ω} [IsFiniteMeasure P] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) : Tendsto (fun n : ℕ ↦ P {ω | (n : ℝ) < |ξ ω|}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ ↦ {ω | (n : ℝ) < |ξ ω|})
    (fun _ ↦ (measurableSet_lt measurable_const hξ.abs).nullMeasurableSet)
    (fun m n hmn ω hω ↦ by
      change (n : ℝ) < |ξ ω| at hω
      change (m : ℝ) < |ξ ω|
      exact lt_of_le_of_lt (Nat.cast_le.2 hmn) hω) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, {ω | (n : ℝ) < |ξ ω|}) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |ξ ω|
    exact not_lt.2 hn (Set.mem_iInter.1 hω n)
  rwa [hempty, measure_empty] at h

/-- **A finite factor keeps convergence to `0` in probability**: if `Y_n → 0` in probability and
`c` is measurable with finite values, then `c Y_n → 0` in probability, for a finite measure. -/
private lemma tendsto_measure_le_mul {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ≥0∞}
    (hc : Measurable c) (hc_top : ∀ ω, c ω ≠ ∞) {Y : ℕ → Ω → ℝ≥0∞}
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ Y n ω}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ c ω * Y n ω}) atTop (𝓝 0) := by
  -- the measures of the sets `{c ≥ M}` tend to `0`
  have hM : Tendsto (fun M : ℕ ↦ P {ω | (M : ℝ≥0∞) ≤ c ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun M : ℕ ↦ {ω | (M : ℝ≥0∞) ≤ c ω})
      (fun _ ↦ (measurableSet_le measurable_const hc).nullMeasurableSet)
      (fun M N hMN ω hω ↦ by
        change (N : ℝ≥0∞) ≤ c ω at hω
        change (M : ℝ≥0∞) ≤ c ω
        exact le_trans (Nat.cast_le.2 hMN) hω) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ M : ℕ, {ω | (M : ℝ≥0∞) ≤ c ω}) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (hc_top ω)
      exact not_le.2 hM (Set.mem_iInter.1 hω M)
    rwa [hempty, measure_empty] at h
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- a level `M` with `P {c ≥ M} ≤ δ / 2`
  obtain ⟨M, hM1, hMδ⟩ : ∃ M : ℕ, 1 ≤ M ∧ P {ω | (M : ℝ≥0∞) ≤ c ω} ≤ δ / 2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hM _ hδ2)
    exact ⟨max N 1, le_max_right _ _, hN _ (le_max_left _ _)⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM1
  have hMε : (M : ℝ≥0∞) * ENNReal.ofReal (ε / M) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
      mul_div_cancel₀ ε hMpos.ne']
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hY (ε / M) (div_pos hε hMpos)) _ hδ2] with n hn
  calc P {ω | ENNReal.ofReal ε ≤ c ω * Y n ω}
      ≤ P ({ω | (M : ℝ≥0∞) ≤ c ω} ∪ {ω | ENNReal.ofReal (ε / M) ≤ Y n ω}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
        have hlt := ENNReal.mul_lt_mul hcon.1 hcon.2
        rw [hMε] at hlt
        exact not_le.2 hlt hω
    _ ≤ P {ω | (M : ℝ≥0∞) ≤ c ω} + P {ω | ENNReal.ofReal (ε / M) ≤ Y n ω} :=
        measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hMδ hn
    _ = δ := ENNReal.add_halves δ

/-- If `X_n ≤ c Y_n` wherever `|ξ| ≤ n`, where `Y_n → 0` in probability, `c` is measurable with
finite values and `ξ` is measurable, then `X_n → 0` in probability, for a finite measure. -/
private lemma tendsto_measure_le_of_le_mul {P : Measure Ω} [IsFiniteMeasure P] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) {c : Ω → ℝ≥0∞} (hc : Measurable c) (hc_top : ∀ ω, c ω ≠ ∞)
    {X Y : ℕ → Ω → ℝ≥0∞} (hXY : ∀ (n : ℕ) ω, |ξ ω| ≤ n → X n ω ≤ c ω * Y n ω)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ Y n ω}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ X n ω}) atTop (𝓝 0) := by
  have hlim := (tendsto_measure_le_mul hc hc_top hY hε).add (tendsto_measure_lt_abs (P := P) hξ)
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  have hω' : ENNReal.ofReal ε ≤ X n ω := hω
  rcases le_or_gt |ξ ω| n with hn | hn
  · exact Set.mem_union_left _ (le_trans hω' (hXY n ω hn))
  · exact Set.mem_union_right _ hn

end Helpers

section Generator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0}

/-- The generator `η e 1_{[a, b)}` on `[S, T]`, for a generator `e 1_{[a, b)}` and a bounded
`ℱ_S`-measurable factor `η`. -/
private noncomputable def ElementaryGen.mulLeft (g : ElementaryGen ℱ S T) (η : Ω → ℝ)
    (hη : Measurable[ℱ S] η) (hηb : ∃ C, ∀ ω, |η ω| ≤ C) : ElementaryGen ℱ S T where
  a := g.a
  b := g.b
  e := fun ω ↦ η ω * g.e ω
  le_a := g.le_a
  a_le_b := g.a_le_b
  b_le := g.b_le
  measurable_e := (hη.mono (ℱ.mono g.le_a) le_rfl).mul g.measurable_e
  bounded_e := by
    obtain ⟨C, hC⟩ := hηb
    obtain ⟨D, hD⟩ := g.bounded_e
    refine ⟨C * D, fun ω ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))

/-- The process of `ElementaryGen.mulLeft` is `η` times the process of the generator. -/
private lemma ElementaryGen.mulLeft_process (g : ElementaryGen ℱ S T) (η : Ω → ℝ)
    (hη : Measurable[ℱ S] η) (hηb : ∃ C, ∀ ω, |η ω| ≤ C) (t : ℝ≥0) (ω : Ω) :
    (g.mulLeft η hη hηb).process t ω = η ω * g.process t ω := by
  simp only [ElementaryGen.process, ElementaryGen.mulLeft]
  ring

/-- The integral `e (B_b - B_a)` of `ElementaryGen.mulLeft` is `η` times that of the
generator. -/
private lemma ElementaryGen.mulLeft_integrand (g : ElementaryGen ℱ S T) (η : Ω → ℝ)
    (hη : Measurable[ℱ S] η) (hηb : ∃ C, ∀ ω, |η ω| ≤ C) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (g.mulLeft η hη hηb).e ω * (B (g.mulLeft η hη hηb).b ω - B (g.mulLeft η hη hηb).a ω) =
      η ω * (g.e ω * (B g.b ω - B g.a ω)) := by
  simp only [ElementaryGen.mulLeft]
  ring

end Generator

/-! ### An `ℱ_S`-measurable factor comes out of the integral -/

/-- **An `ℱ_S`-measurable factor comes out of the Itô integral on `W(S, T)`** (Øksendal,
Section 3.3): for a real Brownian motion `B` for `ℱ`, a process `f ∈ W(S, T)` and an
`ℱ_S`-measurable `ξ`, `∫_S^T ξ f dB = ξ ∫_S^T f dB` almost surely. -/
theorem itoIntegralW_mul_left_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} (hST : S ≤ T) {ξ : Ω → ℝ} (hξ : Measurable[ℱ S] ξ) {f : ℝ≥0 → Ω → ℝ}
    (hf : f ∈ itoClassW ℱ P S T) :
    itoIntegralW B ℱ P S T (fun t ω ↦ ξ ω * f t ω) =ᵐ[P]
      fun ω ↦ ξ ω * itoIntegralW B ℱ P S T f ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hfm, hfa, hf2⟩ := hf
  have hξm : Measurable ξ := hξ.mono (ℱ.le S) le_rfl
  have hft : ∀ ω, Measurable fun t ↦ f t ω := fun ω ↦ hfm.comp measurable_prodMk_right
  -- the truncations `ξ_n = max (-n) (min n ξ)` of `ξ`
  obtain ⟨ξn, hξn_meas, hξn_bdd, hξn_eq⟩ : ∃ ξn : ℕ → Ω → ℝ, (∀ n, Measurable[ℱ S] (ξn n)) ∧
      (∀ n, ∃ C, ∀ ω, |ξn n ω| ≤ C) ∧ ∀ (n : ℕ) ω, |ξ ω| ≤ n → ξn n ω = ξ ω := by
    refine ⟨fun n ω ↦ max (-(n : ℝ)) (min (n : ℝ) (ξ ω)),
      fun n ↦ measurable_const.max (measurable_const.min hξ), fun n ↦ ⟨n, fun ω ↦ ?_⟩,
      fun n ω hn ↦ ?_⟩
    · have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      change |max (-(n : ℝ)) (min (n : ℝ) (ξ ω))| ≤ n
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rw [abs_le] at hn
      change max (-(n : ℝ)) (min (n : ℝ) (ξ ω)) = ξ ω
      rw [min_eq_right hn.2, max_eq_right hn.1]
  -- elementary processes `φ n` approximate `f`
  obtain ⟨φ, hφ⟩ := exists_elementary_tendsto_lintegral_sq_sub hfm hfa hf2
  -- the elementary processes `ψ n = ξ_n φ n`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → (ElementaryGen ℱ S T →₀ ℝ), ∀ n, ψ n =
      (φ n).mapDomain fun g ↦ g.mulLeft (ξn n) (hξn_meas n) (hξn_bdd n) := ⟨_, fun _ ↦ rfl⟩
  have hproc : ∀ n t ω, ((ψ n).sum fun g c ↦ c * g.process t ω) =
      ξn n ω * (φ n).sum fun g c ↦ c * g.process t ω := by
    intro n t ω
    rw [hψ n, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.mul_sum]
    refine Finsupp.sum_congr fun g _ ↦ ?_
    simp only [ElementaryGen.mulLeft_process]
    ring
  have hint : ∀ n, (fun ω ↦ ξn n ω * elementaryIntegral B ℱ P S T (φ n) ω) =ᵐ[P]
      ⇑(elementaryIntegral B ℱ P S T (ψ n)) := by
    intro n
    filter_upwards [elementaryIntegral_ae_eq hB (ψ n), elementaryIntegral_ae_eq hB (φ n)]
      with ω h₁ h₂
    rw [h₁, h₂, hψ n, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _)
      (fun _ _ _ ↦ add_mul _ _ _), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun g _ ↦ ?_
    simp only [ElementaryGen.mulLeft_integrand]
    ring
  -- the elementary processes `ψ n` approximate `ξ f`
  have hψW : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ENNReal.ofReal ((((ψ n).sum fun g c ↦ c * g.process t ω) - ξ ω * f t ω) ^ 2)
        ∂(timeVolume S T)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_measure_le_of_le_mul hξm (hξm.pow_const 2).ennreal_ofReal
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun n ω hn ↦ le_of_eq ?_) hφ hε
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [hproc, hξn_eq n ω hn, ← mul_sub, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  -- so their integrals tend to `∫ ξ f dB`
  have h₁ : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (ψ n))) atTop
      (itoIntegralW B ℱ P S T fun t ω ↦ ξ ω * f t ω) :=
    tendstoInMeasure_itoIntegralW hB hST (fun ω ↦ ((hft ω).const_mul (ξ ω)).aemeasurable) hψW
  -- and, since `∫ φ n dB → ∫ f dB`, to `ξ ∫ f dB`
  have hJ : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop
      (itoIntegralW B ℱ P S T f) :=
    tendstoInMeasure_itoIntegralW hB hST (fun ω ↦ (hft ω).aemeasurable) hφ
  have hXY : ∀ (n : ℕ) ω, |ξ ω| ≤ n →
      edist (ξn n ω * elementaryIntegral B ℱ P S T (φ n) ω) (ξ ω * itoIntegralW B ℱ P S T f ω) ≤
        ‖ξ ω‖ₑ * edist (elementaryIntegral B ℱ P S T (φ n) ω) (itoIntegralW B ℱ P S T f ω) := by
    intro n ω hn
    refine le_of_eq ?_
    rw [hξn_eq n ω hn, edist_eq_enorm_sub, edist_eq_enorm_sub, ← mul_sub, enorm_mul]
  have h₂ : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (ψ n))) atTop
      fun ω ↦ ξ ω * itoIntegralW B ℱ P S T f ω := by
    refine TendstoInMeasure.congr_left hint (tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_)
    have h := tendsto_measure_le_of_le_mul hξm hξm.enorm (fun _ ↦ enorm_ne_top) hXY
      (fun δ hδ ↦ hJ _ (ENNReal.ofReal_pos.2 hδ)) (ENNReal.toReal_pos hε.ne' hε_top)
    rwa [ENNReal.ofReal_toReal hε_top] at h
  exact tendstoInMeasure_ae_unique h₁ h₂

/-! ### Multiplying processes of `W(S, T)` and Itô processes by an `ℱ_0`-measurable factor -/

/-- **The class `W(S, T)` is stable under multiplication by an `ℱ_0`-measurable factor**: if
`f ∈ W(S, T)` and `ξ` is `ℱ_0`-measurable, then `ξ f ∈ W(S, T)`, since `ξ` is `ℱ_t`-measurable
for every `t` and `∫_S^T (ξ f)² dt = ξ² ∫_S^T f² dt`. -/
theorem mul_left_mem_itoClassW {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {S T : ℝ≥0} {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ) {f : ℝ≥0 → Ω → ℝ}
    (hf : f ∈ itoClassW ℱ P S T) : (fun t ω ↦ ξ ω * f t ω) ∈ itoClassW ℱ P S T := by
  obtain ⟨hfm, hfa, hf2⟩ := hf
  refine ⟨((hξ.mono (ℱ.le 0) le_rfl).comp measurable_snd).mul hfm,
    fun t ↦ (hξ.mono (ℱ.mono zero_le) le_rfl).mul (hfa t), ?_⟩
  filter_upwards [hf2] with ω hω
  have h : ∀ t, ENNReal.ofReal ((ξ ω * f t ω) ^ 2) =
      ENNReal.ofReal (ξ ω ^ 2) * ENNReal.ofReal (f t ω ^ 2) := fun t ↦ by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

/-- **An `ℱ_0`-measurable factor multiplies an Itô process** (Øksendal, Definition 4.1.1): if `X`
is the Itô process `dX = u dt + v dB` and `ξ` is `ℱ_0`-measurable, then `ξ X` is the Itô process
`d(ξ X) = ξ u dt + ξ v dB`. -/
theorem IsItoProcess.mul_left {Ω : Type*} {mΩ : MeasurableSpace Ω} {B X u v : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hX : IsItoProcess X u v B ℱ P) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ) :
    IsItoProcess (fun t ω ↦ ξ ω * X t ω) (fun t ω ↦ ξ ω * u t ω) (fun t ω ↦ ξ ω * v t ω)
      B ℱ P :=
  { mem_itoClassW := fun T ↦ mul_left_mem_itoClassW hξ (hX.mem_itoClassW T)
    measurable_drift :=
      ((hξ.mono (ℱ.le 0) le_rfl).comp measurable_snd).mul hX.measurable_drift
    adapted_drift := fun t ↦ (hξ.mono (ℱ.mono zero_le) le_rfl).mul (hX.adapted_drift t)
    ae_lintegral_drift_lt_top := by
      filter_upwards [hX.ae_lintegral_drift_lt_top] with ω hω t
      simp_rw [enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact ENNReal.mul_lt_top enorm_lt_top (hω t)
    ae_eq := fun t ↦ by
      filter_upwards [hX.ae_eq t,
        itoIntegralW_mul_left_ae hB (zero_le : (0 : ℝ≥0) ≤ t) hξ (hX.mem_itoClassW t)]
        with ω h₁ h₂
      rw [h₂, h₁, integral_const_mul]
      ring }

/-- **An `ℱ_0`-measurable factor multiplies a continuous Itô process**: if `X` is the continuous
Itô process `dX = u dt + v dB` and `ξ` is `ℱ_0`-measurable, then `ξ X` is the continuous Itô
process `d(ξ X) = ξ u dt + ξ v dB`. -/
theorem IsContinuousItoProcess.mul_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B X u v : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hX : IsContinuousItoProcess X u v B ℱ P) {ξ : Ω → ℝ}
    (hξ : Measurable[ℱ 0] ξ) :
    IsContinuousItoProcess (fun t ω ↦ ξ ω * X t ω) (fun t ω ↦ ξ ω * u t ω)
      (fun t ω ↦ ξ ω * v t ω) B ℱ P :=
  { toIsItoProcess := IsItoProcess.mul_left hB hX.toIsItoProcess hξ
    measurable := ((hξ.mono (ℱ.le 0) le_rfl).comp measurable_snd).mul hX.measurable
    adapted := fun t ↦ (hξ.mono (ℱ.mono zero_le) le_rfl).mul (hX.adapted t)
    ae_continuous := hX.ae_continuous.mono fun _ hω ↦ continuous_const.mul hω }

end AnalysisBase.Stochastic
