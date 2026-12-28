/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ShiftedGrid
import AnalysisBase.Stochastic.GridSampling
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.ItoClass
import AnalysisBase.Lp.TranslationContinuity

/-!
# The elementary processes are dense in `V(S, T)`, and the Itô isometry on `V(S, T)`

Øksendal, *Stochastic Differential Equations*, Section 3.1, approximates each process of the class
`V(S, T)` by elementary processes in `L²(dt ⊗ P)` on `[S, T] × Ω` (Steps 1–3), and so defines the
Itô integral on all of `V(S, T)`, where it satisfies the Itô isometry (Corollary 3.1.7) and is
continuous (Corollary 3.1.8).

The density is proved here by Doob's shifted-grid argument (Karatzas–Shreve, *Brownian Motion and
Stochastic Calculus*, proof of Lemma 3.2.4), not by Øksendal's Step 2, which mollifies in time and
needs progressive measurability. Truncation reduces it to a bounded process `f`. Extend `f` by `0`
outside `[S, T]` to a process `g` on real times. For a mesh `δ > 0` and a shift `s`, sampling `g` at
the points of the grid `s + δℤ` gives an elementary process. Averaged over the shifts `s ∈ (0, δ]`,
the squared `L²(dt ⊗ P)` distance between `f` and its samples is at most the average over
`r ∈ [0, δ)` of `E ∫ |g(x - r) - g(x)|² dx` (`setLIntegral_Ioc_shiftedGridTime`), and this tends to
`0` with `r` by the continuity of translation in `L²(ℝ)` and dominated convergence in `ω`. So for a
small mesh some shift gives an elementary process as close to `f` as wanted.

That sampling along a shifted grid gives an elementary process is
`exists_elementaryEmbedding_ae_eq_sample` of `AnalysisBase.Stochastic.GridSampling`. The
intermediate results take it as a hypothesis, `SamplingProperty`, and the Itô isometry and
continuity take the density as a hypothesis; the last section puts them together.

## Main results

* `AnalysisBase.Stochastic.mem_elementaryClosure_of_bounded`: given the sampling property, a
  bounded, jointly measurable, adapted process lies in the closure of the elementary processes
  (Øksendal, Steps 1 and 2).
* `AnalysisBase.Stochastic.itoClass_le_elementaryClosure`: given the sampling property, `V(S, T)`
  lies in the closure of the elementary processes (Øksendal, Steps 1–3).
* `AnalysisBase.Stochastic.integral_sq_itoIntegral_of_le`: the Itô isometry on `V(S, T)`
  (Corollary 3.1.7), given the density.
* `AnalysisBase.Stochastic.tendsto_itoIntegral_of_le`: the Itô integral is continuous on `V(S, T)`
  (Corollary 3.1.8), given the density.
* `AnalysisBase.Stochastic.elementaryClosure_eq_itoClass`: the elementary processes are dense in
  `V(S, T)` (Øksendal, Steps 1–3 of Section 3.1).
* `AnalysisBase.Stochastic.integral_sq_itoIntegral`: the Itô isometry (Øksendal, Corollary 3.1.7).
* `AnalysisBase.Stochastic.tendsto_itoIntegral`: the Itô integral is continuous (Øksendal,
  Corollary 3.1.8).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace AnalysisBase.Stochastic

/-! ### Squared `L²` seminorms -/

/-- The `L²` seminorm of an a.e. strongly measurable real function, as the square root of the lower
integral of its square. -/
private lemma eLpNorm_two_eq_lintegral {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ = (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- The square of the `L²` seminorm of an a.e. strongly measurable real function is the lower
integral of its square. -/
private lemma eLpNorm_two_sq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_two_eq_lintegral hu, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The squared `L²(dt ⊗ P)` norm of the class of a square integrable function on `ℝ≥0 × Ω` is
`E ∫_S^T u² dt`. -/
private lemma norm_toLp_sq_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {S T : ℝ≥0} {u : ℝ≥0 × Ω → ℝ} (hu : MemLp u 2 ((timeVolume S T).prod P)) :
    ‖hu.toLp u‖ ^ 2 = ∫ ω, ∫ t, u (t, ω) ^ 2 ∂(timeVolume S T) ∂P := by
  have hR : ‖hu.toLp u‖ ^ 2 = ∫ z, u z ^ 2 ∂((timeVolume S T).prod P) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with z hz
    rw [hz]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hR, integral_prod_symm _ hu.integrable_sq]

/-! ### The Itô isometry and continuity on `V(S, T)`, given the density -/

/-- The Itô integral of a square integrable process whose class lies in the closure of the
elementary processes is `itoIntegralCLM` at that class. -/
private lemma itoIntegral_eq_itoIntegralCLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P))
    (hcl : hf.toLp _ ∈ elementaryClosure ℱ P S T) :
    itoIntegral B ℱ P S T f = itoIntegralCLM B ℱ P S T ⟨hf.toLp _, hcl⟩ := by
  rw [itoIntegral, dite_eq_left hf, dite_eq_left hcl]

/-- **The Itô isometry on `V(S, T)`** (Øksendal, Corollary 3.1.7), given that `V(S, T)` lies in the
closure of the elementary processes: `E[(∫_S^T f dB)²] = E[∫_S^T f² dt]` for every `f ∈ V(S, T)`. -/
theorem integral_sq_itoIntegral_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (hdense : itoClass ℱ P S T ≤ elementaryClosure ℱ P S T)
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    ∫ ω, (itoIntegral B ℱ P S T f ω) ^ 2 ∂P = ∫ ω, ∫ t, f t ω ^ 2 ∂(timeVolume S T) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hcl : hf.toLp _ ∈ elementaryClosure ℱ P S T :=
    hdense (mem_itoClass.2 ⟨f, hfm, hfa, hf.coeFn_toLp⟩)
  have hL : ∫ ω, (itoIntegral B ℱ P S T f ω) ^ 2 ∂P = ‖itoIntegral B ℱ P S T f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hL, itoIntegral_eq_itoIntegralCLM hf hcl, norm_itoIntegralCLM hB]
  exact norm_toLp_sq_eq hf

/-- **The Itô integral is continuous on `V(S, T)`** (Øksendal, Corollary 3.1.8), given that
`V(S, T)` lies in the closure of the elementary processes: if `f_n, f ∈ V(S, T)` and
`E[∫_S^T (f_n - f)² dt] → 0`, then `∫_S^T f_n dB → ∫_S^T f dB` in `L²(P)`. -/
theorem tendsto_itoIntegral_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (hdense : itoClass ℱ P S T ≤ elementaryClosure ℱ P S T)
    {f : ℕ → ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → Ω → ℝ}
    (hfm : ∀ n, Measurable (Function.uncurry (f n))) (hfa : ∀ n, Adapted ℱ (f n))
    (hf : ∀ n, MemLp (Function.uncurry (f n)) 2 ((timeVolume S T).prod P))
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : MemLp (Function.uncurry g) 2 ((timeVolume S T).prod P))
    (hfg : Tendsto (fun n ↦ ∫ ω, ∫ t, (f n t ω - g t ω) ^ 2 ∂(timeVolume S T) ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ itoIntegral B ℱ P S T (f n)) atTop (𝓝 (itoIntegral B ℱ P S T g)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hcl : ∀ n, (hf n).toLp _ ∈ elementaryClosure ℱ P S T := fun n ↦
    hdense (mem_itoClass.2 ⟨f n, hfm n, hfa n, (hf n).coeFn_toLp⟩)
  have hgcl : hg.toLp _ ∈ elementaryClosure ℱ P S T :=
    hdense (mem_itoClass.2 ⟨g, hgm, hga, hg.coeFn_toLp⟩)
  have key : ∀ n, ‖itoIntegral B ℱ P S T (f n) - itoIntegral B ℱ P S T g‖ =
      Real.sqrt (∫ ω, ∫ t, (f n t ω - g t ω) ^ 2 ∂(timeVolume S T) ∂P) := by
    intro n
    have h1 : itoIntegral B ℱ P S T (f n) - itoIntegral B ℱ P S T g =
        itoIntegralCLM B ℱ P S T (⟨_, hcl n⟩ - ⟨_, hgcl⟩) := by
      rw [map_sub, itoIntegral_eq_itoIntegralCLM (hf n) (hcl n),
        itoIntegral_eq_itoIntegralCLM hg hgcl]
    have h2 : ((⟨_, hcl n⟩ - ⟨_, hgcl⟩ : elementaryClosure ℱ P S T) :
        Lp ℝ 2 ((timeVolume S T).prod P)) = ((hf n).sub hg).toLp _ := by
      rw [Submodule.coe_sub]
      exact (MemLp.toLp_sub (hf n) hg).symm
    rw [h1, norm_itoIntegralCLM hB, h2]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
      (congrArg Real.sqrt (norm_toLp_sq_eq ((hf n).sub hg)))
  rw [tendsto_iff_norm_sub_tendsto_zero, tendsto_congr key]
  have h := (Real.continuous_sqrt.tendsto 0).comp hfg
  rw [Real.sqrt_zero] at h
  exact h

/-! ### From `timeVolume` to Lebesgue measure on the line -/

/-- A lower integral against `timeVolume S T` is at most the lower integral over the real line. -/
private lemma lintegral_timeVolume_le (S T : ℝ≥0) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t, G (t : ℝ) ∂(timeVolume S T) ≤ ∫⁻ x, G x := by
  calc ∫⁻ t, G (t : ℝ) ∂(timeVolume S T)
      ≤ ∫⁻ t, G (t : ℝ) ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ x in Set.range ((↑) : ℝ≥0 → ℝ), G x := by
        rw [← measurableEmbedding_coe_nnreal'.map_comap,
          measurableEmbedding_coe_nnreal'.lintegral_map]
    _ ≤ ∫⁻ x, G x := setLIntegral_le_lintegral _ _

/-! ### Continuity of translation, averaged over `ω` -/

/-- The mean squared `L²(ℝ)` distance between a process on real times and its translate by `r`:
`E ∫ |g(x - r) - g(x)|² dx`. -/
private noncomputable def translateGap {Ω : Type*} {mΩ : MeasurableSpace Ω} (g : ℝ → Ω → ℝ)
    (P : Measure Ω) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ x, ‖g (x - r) ω - g x ω‖ₑ ^ 2 ∂volume ∂P

/-- **Continuity of translation, averaged over `ω`.** For a bounded, jointly measurable process `g`
on real times that vanishes outside `[a, b]`, `E ∫ |g(x - r) - g(x)|² dx → 0` as `r → 0`. -/
private lemma tendsto_translateGap {Ω : Type*} {mΩ : MeasurableSpace Ω} {g : ℝ → Ω → ℝ}
    (hg : Measurable (Function.uncurry g)) {P : Measure Ω} [IsFiniteMeasure P] {K : ℝ}
    (hK : ∀ x ω, |g x ω| ≤ K) {a b : ℝ} (hsupp : ∀ x ω, x ∉ Icc a b → g x ω = 0) :
    Tendsto (translateGap g P) (𝓝 0) (𝓝 0) := by
  -- the integrand, jointly measurable in `(ω, x)`
  have hmeas : ∀ r, Measurable fun p : Ω × ℝ ↦ ‖g (p.2 - r) p.1 - g p.2 p.1‖ₑ ^ 2 := fun r ↦
    ((hg.comp ((measurable_snd.sub_const r).prodMk measurable_fst)).sub
      (hg.comp (measurable_snd.prodMk measurable_fst))).enorm.pow_const 2
  -- each path `x ↦ g x ω` is in `L²(ℝ)`
  have hmem : ∀ ω, MemLp (fun x ↦ g x ω) 2 volume := by
    intro ω
    have hgω : Measurable fun x ↦ g x ω := hg.of_uncurry_right
    have heq : (fun x ↦ g x ω) = (Icc a b).indicator (fun x ↦ g x ω) := by
      funext x
      by_cases hx : x ∈ Icc a b
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hsupp x ω hx]
    rw [heq, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    exact MemLp.of_bound hgω.aestronglyMeasurable K
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hK x ω)
  -- for each `ω`, the continuity of translation in `L²(ℝ)`
  have hlim : ∀ ω, Tendsto (fun r ↦ ∫⁻ x, ‖g (x - r) ω - g x ω‖ₑ ^ 2) (𝓝 0) (𝓝 0) := by
    intro ω
    have h := ENNReal.Tendsto.pow (n := 2)
      (AnalysisBase.Lp.tendsto_eLpNorm_translate_neg one_le_two ENNReal.ofNat_ne_top (hmem ω))
    rw [zero_pow two_ne_zero] at h
    refine h.congr fun r ↦ ?_
    have hgω : Measurable fun x ↦ g x ω := hg.of_uncurry_right
    exact eLpNorm_two_sq ((hgω.comp (measurable_id.sub_const r)).sub hgω).aestronglyMeasurable
  -- a bound uniform in `ω`, for `|r| ≤ 1`
  have hbound : ∀ r : ℝ, |r| ≤ 1 → ∀ ω, ∫⁻ x, ‖g (x - r) ω - g x ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * K) ^ 2) * volume (Icc (a - 1) (b + 1)) := by
    intro r hr ω
    obtain ⟨hr1, hr2⟩ := abs_le.1 hr
    rw [← lintegral_indicator_const (μ := volume) measurableSet_Icc
      (ENNReal.ofReal ((2 * K) ^ 2))]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Icc (a - 1) (b + 1)
    · rw [indicator_of_mem hx]
      obtain ⟨h1, h1'⟩ := abs_le.1 (hK (x - r) ω)
      obtain ⟨h2, h2'⟩ := abs_le.1 (hK x ω)
      have hu : |g (x - r) ω - g x ω| ≤ 2 * K := abs_le.2 ⟨by linarith, by linarith⟩
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hu 2)
    · rw [indicator_of_notMem hx]
      have h1 : x ∉ Icc a b := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      have h2 : x - r ∉ Icc a b := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [hsupp x ω h1, hsupp _ ω h2, sub_zero, enorm_zero]
      norm_num
  have hfin : ∫⁻ _ : Ω, ENNReal.ofReal ((2 * K) ^ 2) * volume (Icc (a - 1) (b + 1)) ∂P ≠ ∞ := by
    rw [lintegral_const, Real.volume_Icc]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (measure_ne_top P _)
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := 𝓝 (0 : ℝ))
    (F := fun r ω ↦ ∫⁻ x, ‖g (x - r) ω - g x ω‖ₑ ^ 2) (f := fun _ ↦ 0)
    (fun _ ↦ ENNReal.ofReal ((2 * K) ^ 2) * volume (Icc (a - 1) (b + 1)))
    (Eventually.of_forall fun r ↦ (hmeas r).lintegral_prod_right')
    (by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with r hr
      exact ae_of_all _ (hbound r (abs_le.2 hr)))
    hfin (ae_of_all _ hlim)
  rw [lintegral_zero] at h
  exact h

/-! ### Averaging over the shift -/

/-- **Averaging over the shift.** The integral over the shifts `s ∈ (0, δ]` of the squared
`L²(dt ⊗ P)` distance between `f` and its samples on the grid `s + δℤ` is at most the integral of
the translation gap over `[0, δ)`. -/
private lemma setLIntegral_sample_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : ℝ≥0}
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f))
    {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ s in Ioc 0 δ, ∫⁻ z, ‖extendByZero S T f (shiftedGridTime δ s z.1) z.2 - f z.1 z.2‖ₑ ^ 2
        ∂((timeVolume S T).prod P) ≤
      ∫⁻ r in Ico 0 δ, translateGap (extendByZero S T f) P r := by
  have hg : Measurable (Function.uncurry (extendByZero S T f)) := measurable_extendByZero hfm
  -- bring the shift inside
  have hm1 : Measurable (Function.uncurry fun (s : ℝ) (z : ℝ≥0 × Ω) ↦
      ‖extendByZero S T f (shiftedGridTime δ s z.1) z.2 - f z.1 z.2‖ₑ ^ 2) := by
    have hs : Measurable fun p : ℝ × (ℝ≥0 × Ω) ↦ shiftedGridTime δ p.1 p.2.1 :=
      (measurable_shiftedGridTime δ).comp (measurable_fst.prodMk
        (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)))
    exact ((hg.comp (hs.prodMk (measurable_snd.comp measurable_snd))).sub
      (hfm.comp measurable_snd)).enorm.pow_const 2
  refine (lintegral_lintegral_swap hm1.aemeasurable).trans_le ?_
  -- for a.e. `(t, ω)`, `t ∈ [S, T]`, where `f` is its extension by zero, and the integral over
  -- the shift is an integral over the translations
  have hae : ∀ᵐ z ∂((timeVolume S T).prod P), z.1 ∈ Icc S T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have h2 : ∀ᵐ z ∂((timeVolume S T).prod P),
      ∫⁻ s in Ioc 0 δ, ‖extendByZero S T f (shiftedGridTime δ s z.1) z.2 - f z.1 z.2‖ₑ ^ 2 =
        ∫⁻ r in Ico 0 δ, ‖extendByZero S T f (z.1 - r) z.2 - extendByZero S T f z.1 z.2‖ₑ ^ 2 := by
    filter_upwards [hae] with z hz
    rw [← extendByZero_coe f hz z.2]
    exact setLIntegral_Ioc_shiftedGridTime hδ
      (fun x ↦ ‖extendByZero S T f x z.2 - extendByZero S T f z.1 z.2‖ₑ ^ 2) z.1
  refine (lintegral_congr_ae h2).trans_le ?_
  -- bring the translation outside
  have hc : Measurable fun p : (ℝ≥0 × Ω) × ℝ ↦ (p.1.1 : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst)
  have hm2 : Measurable (Function.uncurry fun (z : ℝ≥0 × Ω) (r : ℝ) ↦
      ‖extendByZero S T f (z.1 - r) z.2 - extendByZero S T f z.1 z.2‖ₑ ^ 2) :=
    ((hg.comp ((hc.sub measurable_snd).prodMk (measurable_snd.comp measurable_fst))).sub
      (hg.comp (hc.prodMk (measurable_snd.comp measurable_fst)))).enorm.pow_const 2
  refine (lintegral_lintegral_swap hm2.aemeasurable).trans_le (lintegral_mono fun r ↦ ?_)
  have hc' : Measurable fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_fst
  have hm3 : Measurable fun z : ℝ≥0 × Ω ↦
      ‖extendByZero S T f (z.1 - r) z.2 - extendByZero S T f z.1 z.2‖ₑ ^ 2 :=
    ((hg.comp ((hc'.sub_const r).prodMk measurable_snd)).sub
      (hg.comp (hc'.prodMk measurable_snd))).enorm.pow_const 2
  rw [lintegral_prod_symm _ hm3.aemeasurable, translateGap]
  exact lintegral_mono fun ω ↦ lintegral_timeVolume_le S T
    (fun x ↦ ‖extendByZero S T f (x - r) ω - extendByZero S T f x ω‖ₑ ^ 2)

/-! ### Density of the elementary processes -/

/-- Truncating a real number at the level `n ≥ 0` moves it by at most its absolute value. -/
private lemma abs_truncate_sub_le {n x : ℝ} (hn : 0 ≤ n) : |max (-n) (min n x) - x| ≤ |x| := by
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
private lemma truncate_eq_self {n x : ℝ} (h : |x| ≤ n) : max (-n) (min n x) = x := by
  rw [min_eq_right ((le_abs_self x).trans h), max_eq_right (by linarith [neg_abs_le x])]

/-- **The sampling property**: sampling a bounded adapted process along a shifted grid gives an
elementary process. This is `exists_elementaryEmbedding_ae_eq_sample` of
`AnalysisBase.Stochastic.GridSampling`. -/
def SamplingProperty {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (S T : ℝ≥0) : Prop :=
  ∀ (f : ℝ≥0 → Ω → ℝ), Adapted ℱ f → ∀ K : ℝ, (∀ t ω, |f t ω| ≤ K) → ∀ δ : ℝ, 0 < δ → ∀ s : ℝ,
    ∃ Φ : ElementaryGen ℱ S T →₀ ℝ, elementaryEmbedding ℱ P S T Φ =ᵐ[(timeVolume S T).prod P]
      fun z ↦ extendByZero S T f (shiftedGridTime δ s z.1) z.2

/-- **A bounded process of `V(S, T)` is a limit of elementary processes** (Øksendal, Steps 1 and 2
of Section 3.1, by Doob's shifted grids): given the sampling property, the class in `L²(dt ⊗ P)` of
a bounded, jointly measurable, adapted process lies in the closure of the elementary processes. -/
theorem mem_elementaryClosure_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {S T : ℝ≥0}
    (hsample : SamplingProperty ℱ P S T) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f) {K : ℝ}
    (hK : ∀ t ω, |f t ω| ≤ K) {F : Lp ℝ 2 ((timeVolume S T).prod P)}
    (hF : F =ᵐ[(timeVolume S T).prod P] Function.uncurry f) :
    F ∈ elementaryClosure ℱ P S T := by
  have hK' : ∀ t ω, |f t ω| ≤ max K 0 := fun t ω ↦ (hK t ω).trans (le_max_left _ _)
  have hg : Measurable (Function.uncurry (extendByZero S T f)) := measurable_extendByZero hfm
  have hgap := tendsto_translateGap (P := P) hg (abs_extendByZero_le (le_max_right K 0) hK')
    (a := S) (b := T) fun x ω hx ↦ extendByZero_of_notMem f hx ω
  have hcl : F ∈ closure (Set.range (elementaryEmbedding ℱ P S T)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set e : ℝ≥0∞ := ENNReal.ofReal (ε ^ 2)
    have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hetop : e ≠ ∞ := ENNReal.ofReal_ne_top
    -- a mesh `δ` for which the translation gap is below `e / 2` on `[0, δ)`
    obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff.1
      (hgap.eventually (gt_mem_nhds (ENNReal.half_pos he0)))
    have havg : ∫⁻ s in Ioc 0 δ, ∫⁻ z, ‖extendByZero S T f (shiftedGridTime δ s z.1) z.2 -
        f z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P) ≤ e / 2 * ENNReal.ofReal δ := by
      calc _ ≤ ∫⁻ r in Ico 0 δ, translateGap (extendByZero S T f) P r :=
            setLIntegral_sample_le hfm hδ
        _ ≤ ∫⁻ r in Ico 0 δ, e / 2 := by
            refine setLIntegral_mono' measurableSet_Ico fun r hr ↦ (hδr ?_).le
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
            exact hr.2
        _ = e / 2 * ENNReal.ofReal δ := by rw [setLIntegral_const, Real.volume_Ico, sub_zero]
    -- so some shift `s` gives a squared distance below `e`
    obtain ⟨s, hs⟩ : ∃ s : ℝ, ∫⁻ z, ‖extendByZero S T f (shiftedGridTime δ s z.1) z.2 -
        f z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P) < e := by
      by_contra! hcon
      have h1 : e * ENNReal.ofReal δ ≤ e / 2 * ENNReal.ofReal δ :=
        calc e * ENNReal.ofReal δ = ∫⁻ _ in Ioc 0 δ, e := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
          _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun s _ ↦ hcon s
          _ ≤ _ := havg
      have h2 := (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hδ).ne'
        ENNReal.ofReal_ne_top).1 h1
      exact absurd h2 (not_le.2 (ENNReal.half_lt_self he0 hetop))
    -- the elementary process sampled along the grid `s + δℤ`
    obtain ⟨Φ, hΦ⟩ := hsample f hfa (max K 0) hK' δ hδ s
    refine ⟨elementaryEmbedding ℱ P S T Φ, Set.mem_range_self Φ, ?_⟩
    have hmeas : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        extendByZero S T f (shiftedGridTime δ s z.1) z.2 - f z.1 z.2)
        ((timeVolume S T).prod P) :=
      ((hg.comp (((measurable_shiftedGridTime δ).comp (measurable_const.prodMk
        (measurable_coe_nnreal_real.comp measurable_fst))).prodMk measurable_snd)).sub
        hfm).aestronglyMeasurable
    have hlt : eLpNorm (fun z : ℝ≥0 × Ω ↦
        extendByZero S T f (shiftedGridTime δ s z.1) z.2 - f z.1 z.2) 2
        ((timeVolume S T).prod P) < ENNReal.ofReal ε := by
      by_contra! hge
      have h := pow_le_pow_left₀ zero_le hge 2
      rw [eLpNorm_two_sq hmeas, ← ENNReal.ofReal_pow hε.le] at h
      exact absurd hs (not_lt.2 h)
    rw [dist_comm, Lp.dist_def, eLpNorm_congr_ae (hΦ.sub hF)]
    exact ENNReal.toReal_lt_of_lt_ofReal hlt
  rw [← SetLike.mem_coe, elementaryClosure, Submodule.topologicalClosure_coe,
    LinearMap.coe_range]
  exact hcl

/-- **`V(S, T)` lies in the closure of the elementary processes** (Øksendal, Steps 1–3 of
Section 3.1), given the sampling property: a process of `V(S, T)` is the `L²(dt ⊗ P)` limit of its
truncations `max (-n) (min n f)`, which are bounded, jointly measurable and adapted. -/
theorem itoClass_le_elementaryClosure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {S T : ℝ≥0}
    (hsample : SamplingProperty ℱ P S T) :
    itoClass ℱ P S T ≤ elementaryClosure ℱ P S T := by
  intro F hF
  obtain ⟨f, hfm, hfa, hFf⟩ := mem_itoClass.1 hF
  have hfL : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P) :=
    (Lp.memLp F).ae_eq hFf
  -- the truncations `max (-n) (min n f)`
  set fn : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ max (-(n : ℝ)) (min (n : ℝ) (f t ω)) with hfn_def
  have hfnm : ∀ n, Measurable (Function.uncurry (fn n)) := fun n ↦
    measurable_const.max (measurable_const.min hfm)
  have hfna : ∀ n, Adapted ℱ (fn n) := fun n t ↦
    measurable_const.max (measurable_const.min (hfa t))
  have hfnK : ∀ n t ω, |fn n t ω| ≤ n := fun n t ω ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (min_le_left _ _)⟩
  have hfnL : ∀ n, MemLp (Function.uncurry (fn n)) 2 ((timeVolume S T).prod P) := fun n ↦
    MemLp.of_bound (hfnm n).aestronglyMeasurable n
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hfnK n z.1 z.2)
  have hmem : ∀ n, (hfnL n).toLp _ ∈ elementaryClosure ℱ P S T := fun n ↦
    mem_elementaryClosure_of_bounded hsample (hfnm n) (hfna n) (hfnK n) (hfnL n).coeFn_toLp
  -- the truncations converge to `f` in `L²`
  have hlim : Tendsto (fun n ↦ (hfnL n).toLp _) atTop (𝓝 F) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcongr : ∀ n, eLpNorm (⇑((hfnL n).toLp _) - ⇑F) 2 ((timeVolume S T).prod P) =
        (∫⁻ z, ‖fn n z.1 z.2 - f z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P)) ^ (1 / 2 : ℝ) := by
      intro n
      rw [eLpNorm_congr_ae ((hfnL n).coeFn_toLp.sub hFf)]
      exact eLpNorm_two_eq_lintegral ((hfnm n).sub hfm).aestronglyMeasurable
    rw [tendsto_congr hcongr]
    have hdct : Tendsto (fun n ↦ ∫⁻ z, ‖fn n z.1 z.2 - f z.1 z.2‖ₑ ^ 2
        ∂((timeVolume S T).prod P)) atTop (𝓝 0) := by
      have hfin : ∫⁻ z, ‖Function.uncurry f z‖ₑ ^ 2 ∂((timeVolume S T).prod P) ≠ ∞ := by
        rw [← eLpNorm_two_sq hfm.aestronglyMeasurable]
        exact ENNReal.pow_ne_top hfL.ne
      have h := tendsto_lintegral_of_dominated_convergence (μ := (timeVolume S T).prod P)
        (F := fun n z ↦ ‖fn n z.1 z.2 - f z.1 z.2‖ₑ ^ 2) (f := fun _ ↦ 0)
        (fun z ↦ ‖Function.uncurry f z‖ₑ ^ 2)
        (fun n ↦ ((hfnm n).sub hfm).enorm.pow_const 2)
        (fun n ↦ ae_of_all _ fun z ↦ by
          refine pow_le_pow_left₀ zero_le ?_ 2
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (abs_truncate_sub_le (Nat.cast_nonneg n)))
        hfin
        (ae_of_all _ fun z ↦ by
          refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f z.1 z.2|⌉₊) fun n hn ↦ ?_
          have hle : |f z.1 z.2| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
          simp only [hfn_def, truncate_eq_self hle, sub_self, enorm_zero]
          norm_num)
      rwa [lintegral_zero] at h
    have h := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hdct
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    exact h
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim (Eventually.of_forall hmem)

/-! ### The density theorem and the Itô isometry on `V(S, T)` -/

/-- **The elementary processes are dense in `V(S, T)`** (Øksendal, Steps 1–3 of Section 3.1): for
a finite measure `P`, the closure of the elementary processes in `L²(dt ⊗ P)` on `[S, T] × Ω` is
the class `V(S, T)`. -/
theorem elementaryClosure_eq_itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (S T : ℝ≥0) :
    elementaryClosure ℱ P S T = itoClass ℱ P S T :=
  le_antisymm (elementaryClosure_le_itoClass ℱ P S T)
    (itoClass_le_elementaryClosure fun _ hfa _ hK _ hδ s ↦
      exists_elementaryEmbedding_ae_eq_sample hfa hK hδ s)

/-- **The Itô isometry** (Øksendal, Corollary 3.1.7):
`E[(∫_S^T f dB)²] = E[∫_S^T f² dt]` for every `f ∈ V(S, T)`. -/
theorem integral_sq_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    ∫ ω, (itoIntegral B ℱ P S T f ω) ^ 2 ∂P = ∫ ω, ∫ t, f t ω ^ 2 ∂(timeVolume S T) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact integral_sq_itoIntegral_of_le hB (elementaryClosure_eq_itoClass ℱ P S T).ge hfm hfa hf

/-- **The Itô integral is continuous** (Øksendal, Corollary 3.1.8): if `f_n, f ∈ V(S, T)` and
`E[∫_S^T (f_n - f)² dt] → 0`, then `∫_S^T f_n dB → ∫_S^T f dB` in `L²(P)`. -/
theorem tendsto_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    {f : ℕ → ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → Ω → ℝ}
    (hfm : ∀ n, Measurable (Function.uncurry (f n))) (hfa : ∀ n, Adapted ℱ (f n))
    (hf : ∀ n, MemLp (Function.uncurry (f n)) 2 ((timeVolume S T).prod P))
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : MemLp (Function.uncurry g) 2 ((timeVolume S T).prod P))
    (hfg : Tendsto (fun n ↦ ∫ ω, ∫ t, (f n t ω - g t ω) ^ 2 ∂(timeVolume S T) ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ itoIntegral B ℱ P S T (f n)) atTop (𝓝 (itoIntegral B ℱ P S T g)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact tendsto_itoIntegral_of_le hB (elementaryClosure_eq_itoClass ℱ P S T).ge hfm hfa hf hgm
    hga hg hfg

end AnalysisBase.Stochastic
