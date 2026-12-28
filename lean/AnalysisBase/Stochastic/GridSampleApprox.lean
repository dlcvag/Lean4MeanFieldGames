/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.GridSum
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Lp.TranslationContinuity

/-! # Truncated samples on common shifted grids

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 5.3.1 (weak uniqueness of
solutions of stochastic differential equations). Its proof approximates the integrands of the
Picard recursion, on two probability spaces at once, by their truncated samples on the *same*
shifted grids `θ + δℤ` (`AnalysisBase.Stochastic.gridSample`). The grid sums along such a grid
(`AnalysisBase.Stochastic.gridSum`) are then the same measurable function of finitely many values
on both spaces, which lets the laws pass from one space to the other.

The approximation is Doob's averaging argument (Karatzas–Shreve, *Brownian Motion and Stochastic
Calculus*, proof of Lemma 3.2.4), as in `AnalysisBase.Stochastic.ItoDensity`, where it shows that
the elementary processes are dense in `V(S, T)`. Truncating a square integrable process at a level
`M` costs an error that tends to `0` with `M`, by dominated convergence. For a fixed level,
averaged over the shifts `θ ∈ (0, δ]`, the squared `L²(dt ⊗ P)` distance between the truncated
process and its samples on `θ + δℤ` is at most the average over `r ∈ [0, δ)` of the distance
between the truncated process, extended by `0` outside `[S, T]`, and its translate by `r`, which
tends to `0` with `r`. A finite sum of errors that are small on average over the shifts is again
small on average, so one level, one mesh and one shift serve finitely many processes at once, even
when they live on different spaces.

## Main results

* `AnalysisBase.Stochastic.exists_gridErr_tendsto_zero`: finitely many square integrable, jointly
  measurable processes on two finite measure spaces are approximated in `L²(dt ⊗ P)` by their
  truncated samples on one common sequence of levels `M N`, meshes `δ N > 0` and shifts `θ N`.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-! ### Helpers adapted from `AnalysisBase.Stochastic.ItoDensity`, where they are private -/

/-- The `L²` seminorm of an a.e. strongly measurable real function, as the square root of the lower
integral of its square. -/
private lemma eLpNorm_two_eq_lintegral' {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ = (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- The square of the `L²` seminorm of an a.e. strongly measurable real function is the lower
integral of its square. -/
private lemma eLpNorm_two_sq' {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_two_eq_lintegral' hu, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖x - z‖ₑ² ≤ 2 ‖x - y‖ₑ² + 2 ‖y - z‖ₑ²`. -/
private lemma enorm_sub_sq_le' {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ₑ ^ 2 ≤ 2 * ‖x - y‖ₑ ^ 2 + 2 * ‖y - z‖ₑ ^ 2 := by
  simp only [enorm_eq_nnnorm]
  have h : ‖x - z‖₊ ≤ ‖x - y‖₊ + ‖y - z‖₊ := by
    simpa only [sub_add_sub_cancel] using nnnorm_add_le (x - y) (y - z)
  have h2 : ‖x - z‖₊ ^ 2 ≤ 2 * ‖x - y‖₊ ^ 2 + 2 * ‖y - z‖₊ ^ 2 :=
    calc ‖x - z‖₊ ^ 2 ≤ (‖x - y‖₊ + ‖y - z‖₊) ^ 2 := by gcongr
      _ ≤ 2 * (‖x - y‖₊ ^ 2 + ‖y - z‖₊ ^ 2) := add_sq_le
      _ = 2 * ‖x - y‖₊ ^ 2 + 2 * ‖y - z‖₊ ^ 2 := mul_add _ _ _
  exact_mod_cast h2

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

/-- A lower integral against `timeVolume S T` is at most the lower integral over the real line. -/
private lemma lintegral_timeVolume_le' (S T : ℝ≥0) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t, G (t : ℝ) ∂(timeVolume S T) ≤ ∫⁻ x, G x := by
  calc ∫⁻ t, G (t : ℝ) ∂(timeVolume S T)
      ≤ ∫⁻ t, G (t : ℝ) ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ x in Set.range ((↑) : ℝ≥0 → ℝ), G x := by
        rw [← measurableEmbedding_coe_nnreal'.map_comap,
          measurableEmbedding_coe_nnreal'.lintegral_map]
    _ ≤ ∫⁻ x, G x := setLIntegral_le_lintegral _ _

/-- The mean squared `L²(ℝ)` distance between a process on real times and its translate by `r`:
`E ∫ |g(x - r) - g(x)|² dx`. -/
private noncomputable def translateGap' {Ω : Type*} {mΩ : MeasurableSpace Ω} (g : ℝ → Ω → ℝ)
    (P : Measure Ω) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ x, ‖g (x - r) ω - g x ω‖ₑ ^ 2 ∂volume ∂P

/-- **Continuity of translation, averaged over `ω`.** For a bounded, jointly measurable process `g`
on real times that vanishes outside `[a, b]`, `E ∫ |g(x - r) - g(x)|² dx → 0` as `r → 0`. -/
private lemma tendsto_translateGap' {Ω : Type*} {mΩ : MeasurableSpace Ω} {g : ℝ → Ω → ℝ}
    (hg : Measurable (Function.uncurry g)) {P : Measure Ω} [IsFiniteMeasure P] {K : ℝ}
    (hK : ∀ x ω, |g x ω| ≤ K) {a b : ℝ} (hsupp : ∀ x ω, x ∉ Icc a b → g x ω = 0) :
    Tendsto (translateGap' g P) (𝓝 0) (𝓝 0) := by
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
    exact eLpNorm_two_sq' ((hgω.comp (measurable_id.sub_const r)).sub hgω).aestronglyMeasurable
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

/-- The squared distance between the samples of `u` on the grid `θ + δℤ` and a process `g` is
jointly measurable in the shift `θ` and in `(t, ω)`. -/
private lemma measurable_sample_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : ℝ≥0}
    {u g : ℝ≥0 → Ω → ℝ} (hu : Measurable (Function.uncurry u))
    (hg : Measurable (Function.uncurry g)) (δ : ℝ) :
    Measurable (Function.uncurry fun (θ : ℝ) (z : ℝ≥0 × Ω) ↦
      ‖extendByZero S T u (shiftedGridTime δ θ z.1) z.2 - g z.1 z.2‖ₑ ^ 2) := by
  have he : Measurable (Function.uncurry (extendByZero S T u)) := measurable_extendByZero hu
  have hs : Measurable fun p : ℝ × (ℝ≥0 × Ω) ↦ shiftedGridTime δ p.1 p.2.1 :=
    (measurable_shiftedGridTime δ).comp (measurable_fst.prodMk
      (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)))
  exact ((he.comp (hs.prodMk (measurable_snd.comp measurable_snd))).sub
    (hg.comp measurable_snd)).enorm.pow_const 2

/-- **Averaging over the shift.** The integral over the shifts `s ∈ (0, δ]` of the squared
`L²(dt ⊗ P)` distance between `f` and its samples on the grid `s + δℤ` is at most the integral of
the translation gap over `[0, δ)`. -/
private lemma setLIntegral_sample_le' {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : ℝ≥0}
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f))
    {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ s in Ioc 0 δ, ∫⁻ z, ‖extendByZero S T f (shiftedGridTime δ s z.1) z.2 - f z.1 z.2‖ₑ ^ 2
        ∂((timeVolume S T).prod P) ≤
      ∫⁻ r in Ico 0 δ, translateGap' (extendByZero S T f) P r := by
  have hg : Measurable (Function.uncurry (extendByZero S T f)) := measurable_extendByZero hfm
  -- bring the shift inside
  refine (lintegral_lintegral_swap
    (measurable_sample_sub (S := S) (T := T) hfm hfm δ).aemeasurable).trans_le ?_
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
  rw [lintegral_prod_symm _ hm3.aemeasurable, translateGap']
  exact lintegral_mono fun ω ↦ lintegral_timeVolume_le' S T
    (fun x ↦ ‖extendByZero S T f (x - r) ω - extendByZero S T f x ω‖ₑ ^ 2)

/-! ### Errors that are small on average over the shifts -/

/-- A family `F M δ θ` of errors, indexed by a level `M`, a mesh `δ` and a shift `θ`, is small on
average over the shifts: it is measurable in the shift, and for every `η > 0`, for all large
natural levels `n` and all small meshes `δ > 0`, its integral over the shifts `θ ∈ (0, δ]` is at
most `η δ`. -/
private def SmallOnAverage (F : ℝ → ℝ → ℝ → ℝ≥0∞) : Prop :=
  (∀ M δ, Measurable (F M δ)) ∧ ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫⁻ θ in Ioc 0 δ, F n δ θ ≤ η * ENNReal.ofReal δ

/-- The zero error is small on average. -/
private lemma smallOnAverage_zero : SmallOnAverage 0 :=
  ⟨fun _ _ ↦ measurable_const, fun _ _ ↦ Eventually.of_forall fun _ ↦
    Eventually.of_forall fun _ ↦ by simp⟩

/-- A sum of two errors that are small on average is small on average. -/
private lemma smallOnAverage_add {F G : ℝ → ℝ → ℝ → ℝ≥0∞} (hF : SmallOnAverage F)
    (hG : SmallOnAverage G) : SmallOnAverage (F + G) := by
  refine ⟨fun M δ ↦ (hF.1 M δ).add (hG.1 M δ), fun η hη ↦ ?_⟩
  filter_upwards [hF.2 (η / 2) (ENNReal.half_pos hη.ne'),
    hG.2 (η / 2) (ENNReal.half_pos hη.ne')] with n hFn hGn
  filter_upwards [hFn, hGn] with δ hFδ hGδ
  simp only [Pi.add_apply]
  calc ∫⁻ θ in Ioc 0 δ, (F n δ θ + G n δ θ)
      = (∫⁻ θ in Ioc 0 δ, F n δ θ) + ∫⁻ θ in Ioc 0 δ, G n δ θ :=
        lintegral_add_left (hF.1 n δ) (G n δ)
    _ ≤ η / 2 * ENNReal.ofReal δ + η / 2 * ENNReal.ofReal δ := add_le_add hFδ hGδ
    _ = η * ENNReal.ofReal δ := by rw [← add_mul, ENNReal.add_halves]

/-- A finite sum of errors that are small on average is small on average. -/
private lemma smallOnAverage_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ → ℝ → ℝ≥0∞}
    (hF : ∀ i ∈ s, SmallOnAverage (F i)) : SmallOnAverage (∑ i ∈ s, F i) :=
  Finset.sum_induction F SmallOnAverage (fun _ _ ↦ smallOnAverage_add) smallOnAverage_zero hF

/-- **A good shift exists.** An error that is small on average is at most any `ε > 0` at some
natural level `n`, some mesh `δ > 0` and some shift `θ`. -/
private lemma smallOnAverage_exists_le {F : ℝ → ℝ → ℝ → ℝ≥0∞} (hF : SmallOnAverage F)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ∞) : ∃ n : ℕ, ∃ δ θ : ℝ, 0 < δ ∧ F n δ θ ≤ ε := by
  obtain ⟨n, hn⟩ := (hF.2 (ε / 2) (ENNReal.half_pos hε.ne')).exists
  obtain ⟨δ, hδ, hδ0⟩ := (hn.and self_mem_nhdsWithin).exists
  have hδ0' : 0 < δ := hδ0
  obtain ⟨θ, hθ⟩ : ∃ θ, F n δ θ ≤ ε := by
    by_contra! hcon
    have h1 : ε * ENNReal.ofReal δ ≤ ε / 2 * ENNReal.ofReal δ :=
      calc ε * ENNReal.ofReal δ = ∫⁻ _ in Ioc 0 δ, ε := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ ≤ ∫⁻ θ in Ioc 0 δ, F n δ θ := lintegral_mono fun θ ↦ (hcon θ).le
        _ ≤ ε / 2 * ENNReal.ofReal δ := hδ
    have h2 := (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hδ0').ne'
      ENNReal.ofReal_ne_top).1 h1
    exact absurd h2 (not_le.2 (ENNReal.half_lt_self hε.ne' hε'))
  exact ⟨n, δ, θ, hδ0', hθ⟩

/-! ### The error of one process -/

/-- **Splitting the averaged error.** Averaged over the shifts `θ ∈ (0, δ]`, the squared
`L²(dt ⊗ P)` distance between a process `g` and the samples of a process `u` on `θ + δℤ` is at
most twice the averaged translation gap of `u`, extended by `0`, plus twice the squared distance
between `u` and `g`, times `δ`. -/
private lemma setLIntegral_sample_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {S T : ℝ≥0} {u g : ℝ≥0 → Ω → ℝ} (hu : Measurable (Function.uncurry u))
    (hg : Measurable (Function.uncurry g)) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ θ in Ioc 0 δ, ∫⁻ z, ‖extendByZero S T u (shiftedGridTime δ θ z.1) z.2 - g z.1 z.2‖ₑ ^ 2
        ∂((timeVolume S T).prod P) ≤
      2 * (∫⁻ r in Ico 0 δ, translateGap' (extendByZero S T u) P r) +
        2 * (∫⁻ z, ‖u z.1 z.2 - g z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P)) *
          ENNReal.ofReal δ := by
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have htr : Measurable fun z : ℝ≥0 × Ω ↦ 2 * ‖u z.1 z.2 - g z.1 z.2‖ₑ ^ 2 :=
    measurable_const.mul ((hu.sub hg).enorm.pow_const 2)
  calc _ ≤ ∫⁻ θ in Ioc 0 δ, (2 * ∫⁻ z, ‖extendByZero S T u (shiftedGridTime δ θ z.1) z.2 -
          u z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P) +
        2 * ∫⁻ z, ‖u z.1 z.2 - g z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P)) := by
        refine lintegral_mono fun θ ↦ ?_
        rw [← lintegral_const_mul' _ _ h2, ← lintegral_const_mul' _ _ h2,
          ← lintegral_add_right _ htr]
        exact lintegral_mono fun z ↦ enorm_sub_sq_le' _ _ _
    _ = 2 * (∫⁻ θ in Ioc 0 δ, ∫⁻ z, ‖extendByZero S T u (shiftedGridTime δ θ z.1) z.2 -
          u z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P)) +
        2 * (∫⁻ z, ‖u z.1 z.2 - g z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P)) *
          ENNReal.ofReal δ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ h2, Real.volume_Ioc, sub_zero]
    _ ≤ _ := by
        gcongr 2 * ?_ + _
        exact setLIntegral_sample_le' hu hδ

/-- **One process.** The error of the truncated samples of a square integrable, jointly measurable
process is small on average over the shifts. -/
private lemma smallOnAverage_gridErr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {S T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ} (hg : Measurable (Function.uncurry g))
    (hg2 : ∫⁻ ω, ∫⁻ t, ‖g t ω‖ₑ ^ 2 ∂(timeVolume S T) ∂P < ∞) :
    SmallOnAverage fun M δ θ ↦ gridErr S T M δ θ g P := by
  -- the truncations of `g`
  set gm : ℝ → ℝ≥0 → Ω → ℝ := fun M r ω ↦ max (-M) (min M (g r ω)) with hgm_def
  have hgm : ∀ M, Measurable (Function.uncurry (gm M)) := fun M ↦
    measurable_const.max (measurable_const.min hg)
  -- the error as an integral on the product
  have hprod : ∀ M δ θ, gridErr S T M δ θ g P =
      ∫⁻ z, ‖extendByZero S T (gm M) (shiftedGridTime δ θ z.1) z.2 - g z.1 z.2‖ₑ ^ 2
        ∂((timeVolume S T).prod P) := by
    intro M δ θ
    have hm : Measurable fun z : ℝ≥0 × Ω ↦
        ‖extendByZero S T (gm M) (shiftedGridTime δ θ z.1) z.2 - g z.1 z.2‖ₑ ^ 2 :=
      ((measurable_gridSample (S := S) (T := T) (M := M) (δ := δ) (θ := θ) hg).sub
        hg).enorm.pow_const 2
    exact (lintegral_prod_symm _ hm.aemeasurable).symm
  refine ⟨fun M δ ↦ ?_, fun η hη ↦ ?_⟩
  · -- measurability in the shift
    have h := Measurable.lintegral_prod_right' (ν := (timeVolume S T).prod P)
      (measurable_sample_sub (S := S) (T := T) (hgm M) hg δ)
    simp only [Function.uncurry_apply_pair] at h
    simpa only [hprod] using h
  -- a budget `ε` for each of the four terms
  obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ≥0∞, 0 < ε ∧ 2 * ε + 2 * ε ≤ η :=
    ⟨η / 2 / 2, ENNReal.half_pos (ENNReal.half_pos hη.ne').ne', by
      rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.add_halves]⟩
  -- the truncation error tends to `0`, by dominated convergence
  have hfin : ∫⁻ z, ‖g z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P) ≠ ∞ := by
    have hm : Measurable fun z : ℝ≥0 × Ω ↦ ‖g z.1 z.2‖ₑ ^ 2 := hg.enorm.pow_const 2
    exact ((lintegral_prod_symm _ hm.aemeasurable).trans_lt hg2).ne
  have htr : Tendsto (fun n : ℕ ↦ ∫⁻ z, ‖gm n z.1 z.2 - g z.1 z.2‖ₑ ^ 2
      ∂((timeVolume S T).prod P)) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := (timeVolume S T).prod P)
      (F := fun (n : ℕ) z ↦ ‖gm n z.1 z.2 - g z.1 z.2‖ₑ ^ 2) (f := fun _ ↦ 0)
      (fun z ↦ ‖g z.1 z.2‖ₑ ^ 2)
      (fun n ↦ ((hgm n).sub hg).enorm.pow_const 2)
      (fun n ↦ ae_of_all _ fun z ↦ by
        refine pow_le_pow_left₀ zero_le ?_ 2
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (abs_truncate_sub_le' (Nat.cast_nonneg n)))
      hfin
      (ae_of_all _ fun z ↦ by
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈|g z.1 z.2|⌉₊) fun n hn ↦ ?_
        have hle : |g z.1 z.2| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
        simp only [hgm_def, truncate_eq_self' hle, sub_self, enorm_zero]
        norm_num)
    rwa [lintegral_zero] at h
  filter_upwards [htr.eventually (ge_mem_nhds hε)] with n hn
  -- the translation gap of the truncation at the level `n` tends to `0`
  have hK : ∀ t ω, |gm n t ω| ≤ n := fun t ω ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (min_le_left _ _)⟩
  have hgap := tendsto_translateGap' (P := P) (measurable_extendByZero (hgm n))
    (abs_extendByZero_le (Nat.cast_nonneg n) hK) (a := S) (b := T)
    fun x ω hx ↦ extendByZero_of_notMem _ hx ω
  obtain ⟨ρ, hρ, hρr⟩ := Metric.eventually_nhds_iff.1 (hgap.eventually (gt_mem_nhds hε))
  filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ
  have hgapδ : ∫⁻ r in Ico 0 δ, translateGap' (extendByZero S T (gm n)) P r ≤
      ε * ENNReal.ofReal δ := by
    calc _ ≤ ∫⁻ r in Ico 0 δ, ε := by
          refine setLIntegral_mono' measurableSet_Ico fun r hr ↦ (hρr ?_).le
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
          exact hr.2.trans hδ.2
      _ = ε * ENNReal.ofReal δ := by rw [setLIntegral_const, Real.volume_Ico, sub_zero]
  simp only [hprod]
  calc _ ≤ 2 * (∫⁻ r in Ico 0 δ, translateGap' (extendByZero S T (gm n)) P r) +
        2 * (∫⁻ z, ‖gm n z.1 z.2 - g z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P)) *
          ENNReal.ofReal δ := setLIntegral_sample_sub_le (hgm n) hg hδ.1
    _ ≤ 2 * (ε * ENNReal.ofReal δ) + 2 * ε * ENNReal.ofReal δ := by gcongr
    _ = (2 * ε + 2 * ε) * ENNReal.ofReal δ := by ring
    _ ≤ η * ENNReal.ofReal δ := by gcongr

/-! ### Finitely many processes on two spaces -/

set_option linter.unusedFintypeInType false in
/-- **Truncated samples on common shifted grids** (groundwork for Øksendal, Lemma 5.3.1, after
Karatzas–Shreve, proof of Lemma 3.2.4). Finitely many square integrable, jointly measurable
processes `f a` on `[S a, T a] × Ω` and `f' a` on `[S' a, T' a] × Ω'`, over two finite measure
spaces, are all approximated in `L²(dt ⊗ P)` by their truncations sampled on one common sequence
of shifted grids: there are levels `M N`, meshes `δ N > 0` and shifts `θ N` with
`E ∫ |f^{M N, δ N, θ N}_t - f_t|² dt → 0` for every process of both families. -/
theorem exists_gridErr_tendsto_zero {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] {α α' : Type*} [Fintype α] [Fintype α'] {S T : α → ℝ≥0}
    {S' T' : α' → ℝ≥0} {f : α → ℝ≥0 → Ω → ℝ} {f' : α' → ℝ≥0 → Ω' → ℝ}
    (hfm : ∀ a, Measurable (Function.uncurry (f a)))
    (hf'm : ∀ a, Measurable (Function.uncurry (f' a)))
    (hf2 : ∀ a, ∫⁻ ω, ∫⁻ t, ‖f a t ω‖ₑ ^ 2 ∂(timeVolume (S a) (T a)) ∂P < ∞)
    (hf'2 : ∀ a, ∫⁻ ω, ∫⁻ t, ‖f' a t ω‖ₑ ^ 2 ∂(timeVolume (S' a) (T' a)) ∂P' < ∞) :
    ∃ M δ θ : ℕ → ℝ, (∀ N, 0 < δ N) ∧
      (∀ a, Tendsto (fun N ↦ gridErr (S a) (T a) (M N) (δ N) (θ N) (f a) P) atTop (𝓝 0)) ∧
      ∀ a, Tendsto (fun N ↦ gridErr (S' a) (T' a) (M N) (δ N) (θ N) (f' a) P') atTop (𝓝 0) := by
  -- the sum of all the errors is small on average over the shifts
  have hF : SmallOnAverage ((∑ a, fun M δ θ ↦ gridErr (S a) (T a) M δ θ (f a) P) +
      ∑ a, fun M δ θ ↦ gridErr (S' a) (T' a) M δ θ (f' a) P') :=
    smallOnAverage_add (smallOnAverage_sum fun a _ ↦ smallOnAverage_gridErr (hfm a) (hf2 a))
      (smallOnAverage_sum fun a _ ↦ smallOnAverage_gridErr (hf'm a) (hf'2 a))
  -- so, for each `N`, one level, mesh and shift make every error at most `1 / (N + 1)`
  have key : ∀ N : ℕ, ∃ M δ θ : ℝ, 0 < δ ∧
      (∀ a, gridErr (S a) (T a) M δ θ (f a) P ≤ ((N : ℝ≥0∞) + 1)⁻¹) ∧
      ∀ a, gridErr (S' a) (T' a) M δ θ (f' a) P' ≤ ((N : ℝ≥0∞) + 1)⁻¹ := by
    intro N
    obtain ⟨n, δ, θ, hδ, hle⟩ := smallOnAverage_exists_le hF (ε := ((N : ℝ≥0∞) + 1)⁻¹)
      (by simp) (by simp)
    simp only [Pi.add_apply, Finset.sum_apply] at hle
    refine ⟨n, δ, θ, hδ, fun a ↦ le_trans ?_ hle, fun a ↦ le_trans ?_ hle⟩
    · exact (Finset.single_le_sum (f := fun a ↦ gridErr (S a) (T a) n δ θ (f a) P)
        (fun _ _ ↦ zero_le) (Finset.mem_univ a)).trans le_self_add
    · exact (Finset.single_le_sum (f := fun a ↦ gridErr (S' a) (T' a) n δ θ (f' a) P')
        (fun _ _ ↦ zero_le) (Finset.mem_univ a)).trans le_add_self
  choose M δ θ hδ hle hle' using key
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h
  refine ⟨M, δ, θ, hδ, fun a ↦ ?_, fun a ↦ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun N ↦ hle N a
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun N ↦ hle' N a

end AnalysisBase.Stochastic
