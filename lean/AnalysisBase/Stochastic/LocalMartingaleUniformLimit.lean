/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.HittingTimeContinuous
import AnalysisBase.Stochastic.OptionalSamplingContinuous
import AnalysisBase.Stochastic.NullSets

/-!
# Uniform limits of continuous martingales are local martingales

Let `M` be a real process indexed by `ℝ≥0`, measurable at each time and with continuous paths.
Suppose that for each horizon `T` there are martingales `I n` with continuous paths starting at `0`
that converge to `M` uniformly on `[0, T]` almost surely, under a finite measure. Then, when `ℱ_0`
contains the null sets (Øksendal, *Stochastic Differential Equations*, Definition 3.1.2), `M` is a
local martingale, localized by the times `τ_k` at which `|M|` first reaches `k + 1`.

This is groundwork for the localization of the Itô integral on the class `W` (Øksendal,
Section 3.3).

The proof has four steps.

* **Adaptedness.** `M t` is almost surely the limit of the `ℱ_t`-measurable `I n t`, so it has an
  `ℱ_t`-measurable version, and it is then `ℱ_t`-measurable since `ℱ_0` contains the null sets.
  Also `M 0 = 0` almost surely, since `I n 0 = 0`.
* **The stopped processes are martingales.** Uniform convergence alone gives no dominating
  function, so each `I n` is stopped twice: at `τ_k`, and when `|I n|` first reaches `k + 2`.
  These doubly stopped processes are martingales, by optional sampling for martingales with
  continuous paths, and they are bounded by `k + 2`. Once `I n` is within `1` of `M` on `[0, t]`,
  `|I n|` can't reach `k + 2` before `|M|` reaches `k + 1`. So at times `r ≤ t` the doubly stopped
  `I n` is `I n` stopped at `τ_k`, which converges to `M` stopped at `τ_k`. Dominated convergence
  then passes the martingale property to the limit.
* **Localization.** The `τ_k` increase with `k`. They tend to `∞` because a continuous path is
  bounded on each compact interval.
* **Mathlib's form.** `ProbabilityTheory.Locally` also multiplies the stopped process by the
  indicator of `{0 < τ_k}`. That event is almost sure, since `M 0 = 0` almost surely.

## Main results

* `AnalysisBase.Stochastic.stronglyAdapted_of_forall_tendstoUniformlyOn` and
  `AnalysisBase.Stochastic.adapted_of_forall_tendstoUniformlyOn`: `M` is adapted.
* `AnalysisBase.Stochastic.ae_eq_zero_of_forall_tendstoUniformlyOn`: `M 0 = 0` almost surely.
* `AnalysisBase.Stochastic.martingale_stoppedProcess_hittingAfter_of_forall_tendstoUniformlyOn`:
  `M`, stopped when `|M|` first reaches `k + 1`, is a martingale.
* `AnalysisBase.Stochastic.localMartingale_of_forall_tendstoUniformlyOn`: `M` is a local
  martingale, with an explicit localizing sequence.
* `AnalysisBase.Stochastic.locally_martingale_of_forall_tendstoUniformlyOn`: the same in the form
  of Mathlib's `ProbabilityTheory.Locally`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {M : ℝ≥0 → Ω → ℝ}

/-! ### Deterministic facts about paths -/

/-- The set `{x | c ≤ |x|}` is closed. -/
private lemma isClosed_setOf_le_abs (c : ℝ) : IsClosed {x : ℝ | c ≤ |x|} :=
  isClosed_le continuous_const continuous_abs

/-- The pointwise `limUnder` of real functions that are strongly measurable for a σ-algebra `m` is
`m`-strongly measurable. The σ-algebra is an implicit argument, so this applies to `ℱ t`. -/
private lemma stronglyMeasurable_limUnder_of_stronglyMeasurable {X : Type*}
    {m : MeasurableSpace X} {f : ℕ → X → ℝ} (hf : ∀ n, StronglyMeasurable[m] (f n)) :
    StronglyMeasurable[m] fun x ↦ limUnder atTop (f · x) :=
  StronglyMeasurable.limUnder hf

/-- A real process with continuous paths, stopped at a time `ρ` no later than its hitting time of
`{x | k ≤ |x|}`, stays bounded by `k`, or by its starting value if that is larger. -/
private lemma abs_stoppedProcess_le_of_le_hittingAfter {u : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ u t ω) {k : ℝ} {ρ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hρ : ρ ω ≤ hittingAfter u {x | k ≤ |x|} 0 ω) (r : ℝ≥0) :
    |stoppedProcess u ρ r ω| ≤ max k |u 0 ω| := by
  rcases le_total (r : WithTop ℝ≥0) (ρ ω) with h | h
  · rw [stoppedProcess_eq_of_le h]
    exact abs_le_of_le_hittingAfter hc (h.trans hρ)
  · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    rw [stoppedProcess_eq_of_ge h, ← hT]
    exact abs_le_of_le_hittingAfter hc (hT.le.trans hρ)

/-- Let continuous paths `I n` converge to the path of `M` uniformly on `[0, t]` at `ω`, with
`M 0 ω = 0`. Stop `M` when `|M|` first reaches `k + 1`, and `I n` at that time or when `|I n|`
first reaches `k + 2`, whichever comes first. Then at each time `r ≤ t` the stopped paths of `I n`
converge to the stopped path of `M`: once `I n` is within `1` of `M` on `[0, t]`, `|I n|` can't
reach `k + 2` before `|M|` reaches `k + 1`. -/
private lemma tendsto_stoppedProcess_min_hittingAfter {I : ℕ → ℝ≥0 → Ω → ℝ}
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hIc : ∀ n ω, Continuous fun t ↦ I n t ω) (k : ℕ)
    {t r : ℝ≥0} {ω : Ω}
    (hω : TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Icc 0 t))
    (hM0 : M 0 ω = 0) (hrt : r ≤ t) :
    Tendsto (fun n ↦ stoppedProcess (I n) (fun ω ↦ min (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω)
      (hittingAfter (I n) {x | (k : ℝ) + 2 ≤ |x|} 0 ω)) r ω) atTop
      (𝓝 (stoppedProcess M (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0) r ω)) := by
  -- the time `q = min r τ`, which is at most `t`
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top
    (min_le_left (r : WithTop ℝ≥0) (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω)))
  have hqr : (q : WithTop ℝ≥0) ≤ r := by
    rw [hq]
    exact min_le_left _ _
  have hqτ : (q : WithTop ℝ≥0) ≤ hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω := by
    rw [hq]
    exact min_le_right _ _
  have hqt : q ∈ Icc 0 t := ⟨zero_le, (WithTop.coe_le_coe.1 hqr).trans hrt⟩
  have hX : stoppedProcess M (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0) r ω = M q ω := by
    change M (min (r : WithTop ℝ≥0) (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω)).untopA ω =
      M q ω
    rw [← hq]
    rfl
  rw [hX]
  refine (hω.tendsto_at hqt).congr' ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hω 1 one_pos] with n hn
  -- `|I n|` does not reach `k + 2` on `[0, q]`
  have hlt : (q : WithTop ℝ≥0) < hittingAfter (I n) {x | (k : ℝ) + 2 ≤ |x|} 0 ω := by
    refine not_le.1 fun hle ↦ ?_
    obtain ⟨j, hj, hjs⟩ :=
      (hittingAfter_le_iff_of_continuous (hIc n) (isClosed_setOf_le_abs _)).1 hle
    have hjτ : (j : WithTop ℝ≥0) ≤ hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω :=
      (WithTop.coe_le_coe.2 hj.2).trans hqτ
    have hMj := abs_le_of_le_hittingAfter hMc hjτ
    rw [hM0, abs_zero, max_eq_left (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at hMj
    have hd : |I n j ω - M j ω| < 1 := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact hn j ⟨zero_le, hj.2.trans hqt.2⟩
    have hjs' : (k : ℝ) + 2 ≤ |I n j ω| := hjs
    have := abs_sub_abs_le_abs_sub (I n j ω) (M j ω)
    linarith
  have hmin : min (r : WithTop ℝ≥0) (min (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω)
      (hittingAfter (I n) {x | (k : ℝ) + 2 ≤ |x|} 0 ω)) = q := by
    rw [← min_assoc, ← hq, min_eq_left hlt.le]
  change I n q ω = I n (min (r : WithTop ℝ≥0) (min (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω)
      (hittingAfter (I n) {x | (k : ℝ) + 2 ≤ |x|} 0 ω))).untopA ω
  exact congrArg (fun x : WithTop ℝ≥0 ↦ I n x.untopA ω) hmin.symm

/-- The hitting times of `{x | k + 1 ≤ |x|}` increase with `k`, since these sets decrease. -/
private lemma monotone_hittingAfter_abs (ω : Ω) :
    Monotone fun k : ℕ ↦ hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω := by
  intro a b hab
  have hsub : {x : ℝ | (b : ℝ) + 1 ≤ |x|} ⊆ {x : ℝ | (a : ℝ) + 1 ≤ |x|} := by
    intro x hx
    change (b : ℝ) + 1 ≤ |x| at hx
    change (a : ℝ) + 1 ≤ |x|
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    linarith
  exact hittingAfter_apply_anti M 0 ω hsub

/-- Along a continuous path, the hitting times of `{x | k + 1 ≤ |x|}` tend to `∞` with `k`, since
the path is bounded on each interval `[0, i]`. -/
private lemma tendsto_hittingAfter_abs_top (hMc : ∀ ω, Continuous fun t ↦ M t ω) (ω : Ω) :
    Tendsto (fun k : ℕ ↦ hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω) atTop (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro i
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := i)).exists_bound_of_continuousOn
    (hMc ω).continuousOn
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop k₀] with k hk
  refine not_le.1 fun hle ↦ ?_
  obtain ⟨j, hj, hjs⟩ :=
    (hittingAfter_le_iff_of_continuous hMc (isClosed_setOf_le_abs _)).1 hle
  have h1 : ‖M j ω‖ ≤ C := hC j hj
  rw [Real.norm_eq_abs] at h1
  have h2 : (k₀ : ℝ) ≤ k := Nat.cast_le.2 hk
  have h3 : (k : ℝ) + 1 ≤ |M j ω| := hjs
  linarith

/-! ### Adaptedness and the initial value -/

/-- **The uniform limit is adapted.** If, for each horizon `T`, martingales `I n` converge to `M`
uniformly on `[0, T]` almost surely, then `M t` is `ℱ_t`-strongly measurable for every `t`, when
`ℱ_0` contains the null sets and each `M t` is measurable. -/
theorem stronglyAdapted_of_forall_tendstoUniformlyOn
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hMm : ∀ t, Measurable (M t))
    (hI : ∀ T : ℝ≥0, ∃ I : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, Martingale (I n) ℱ P) ∧
      (∀ n ω, Continuous fun t ↦ I n t ω) ∧ (∀ n ω, I n 0 ω = 0) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Set.Icc 0 T)) :
    StronglyAdapted ℱ M := by
  intro t
  obtain ⟨I, hmart, -, -, hconv⟩ := hI t
  have hL : StronglyMeasurable[ℱ t] fun ω ↦ limUnder atTop (fun n ↦ I n t ω) :=
    stronglyMeasurable_limUnder_of_stronglyMeasurable (m := ℱ t) (f := fun n ↦ I n t)
      fun n ↦ (hmart n).stronglyMeasurable t
  have hae : M t =ᵐ[P] fun ω ↦ limUnder atTop (fun n ↦ I n t ω) := by
    filter_upwards [hconv] with ω hω
    exact ((hω.tendsto_at ⟨zero_le, le_rfl⟩).limUnder_eq).symm
  exact stronglyMeasurable_of_aestronglyMeasurable_of_null (ℱ.le t)
    (fun s hs h0 ↦ ℱ.mono zero_le _ (hnull s hs h0)) (hMm t) ⟨_, hL, hae⟩

/-- **The uniform limit is adapted** (`Adapted` form of
`stronglyAdapted_of_forall_tendstoUniformlyOn`): `M t` is `ℱ_t`-measurable for every `t`. -/
theorem adapted_of_forall_tendstoUniformlyOn
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hMm : ∀ t, Measurable (M t))
    (hI : ∀ T : ℝ≥0, ∃ I : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, Martingale (I n) ℱ P) ∧
      (∀ n ω, Continuous fun t ↦ I n t ω) ∧ (∀ n ω, I n 0 ω = 0) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Set.Icc 0 T)) :
    Adapted ℱ M :=
  (stronglyAdapted_of_forall_tendstoUniformlyOn hnull hMm hI).adapted

/-- **The uniform limit starts at `0`**: if martingales `I n` starting at `0` converge to `M`
uniformly on `[0, 0]` almost surely, then `M 0 = 0` almost surely. -/
theorem ae_eq_zero_of_forall_tendstoUniformlyOn
    (hI : ∀ T : ℝ≥0, ∃ I : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, Martingale (I n) ℱ P) ∧
      (∀ n ω, Continuous fun t ↦ I n t ω) ∧ (∀ n ω, I n 0 ω = 0) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Set.Icc 0 T)) :
    M 0 =ᵐ[P] 0 := by
  obtain ⟨I, -, -, hI0, hconv⟩ := hI 0
  filter_upwards [hconv] with ω hω
  have h : Tendsto (fun n ↦ I n 0 ω) atTop (𝓝 (M 0 ω)) := hω.tendsto_at ⟨le_rfl, le_rfl⟩
  simp only [hI0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-! ### The stopped processes are martingales -/

variable [IsFiniteMeasure P]

/-- **The stopped uniform limit is a martingale.** If, for each horizon `T`, martingales `I n` with
continuous paths starting at `0` converge to `M` uniformly on `[0, T]` almost surely, then `M`
stopped when `|M|` first reaches `k + 1` is a martingale, when `ℱ_0` contains the null sets, each
`M t` is measurable and the paths of `M` are continuous. -/
theorem martingale_stoppedProcess_hittingAfter_of_forall_tendstoUniformlyOn
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hMm : ∀ t, Measurable (M t)) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hI : ∀ T : ℝ≥0, ∃ I : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, Martingale (I n) ℱ P) ∧
      (∀ n ω, Continuous fun t ↦ I n t ω) ∧ (∀ n ω, I n 0 ω = 0) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Set.Icc 0 T))
    (k : ℕ) :
    Martingale (stoppedProcess M (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0)) ℱ P := by
  set τ := hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 with hτ_def
  have hadM : StronglyAdapted ℱ M := stronglyAdapted_of_forall_tendstoUniformlyOn hnull hMm hI
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_hittingAfter_of_continuous hadM.adapted hMc (isClosed_setOf_le_abs _) 0
  have hM0 : M 0 =ᵐ[P] 0 := ae_eq_zero_of_forall_tendstoUniformlyOn hI
  have hadapt : StronglyAdapted ℱ (stoppedProcess M τ) := hadM.stoppedProcess hMc hτ
  -- the stopped process is bounded by `k + 1` almost surely
  have hint : ∀ r, Integrable (stoppedProcess M τ r) P := by
    intro r
    refine Integrable.of_bound ((hadapt r).mono (ℱ.le r)).aestronglyMeasurable ((k : ℝ) + 1) ?_
    filter_upwards [hM0] with ω hω
    have h := abs_stoppedProcess_hittingAfter_le hMc ((k : ℝ) + 1) r ω
    have h0 : M 0 ω = 0 := hω
    rw [h0, abs_zero, max_eq_left (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at h
    rwa [Real.norm_eq_abs]
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun A _ _ ↦ (hint s).integrableOn) ?_ (hadapt s).aestronglyMeasurable).symm
  intro A hA _
  obtain ⟨I, hImart, hIc, hI0, hconv⟩ := hI t
  -- `I n` stopped at `τ`, or when `|I n|` first reaches `k + 2` if that comes first
  set ρ : ℕ → Ω → WithTop ℝ≥0 :=
    fun n ω ↦ min (τ ω) (hittingAfter (I n) {x | (k : ℝ) + 2 ≤ |x|} 0 ω) with hρ_def
  have hρ : ∀ n, IsStoppingTime ℱ (ρ n) := fun n ↦
    hτ.min (isStoppingTime_hittingAfter_of_continuous (hImart n).stronglyAdapted.adapted (hIc n)
      (isClosed_setOf_le_abs _) 0)
  have hY : ∀ n, Martingale (stoppedProcess (I n) (ρ n)) ℱ P := fun n ↦
    martingale_stoppedProcess_of_continuous (hImart n) (hIc n) (hρ n)
  have hYb : ∀ n r ω, ‖stoppedProcess (I n) (ρ n) r ω‖ ≤ (k : ℝ) + 2 := by
    intro n r ω
    have h := abs_stoppedProcess_le_of_le_hittingAfter (hIc n) (k := (k : ℝ) + 2) (ρ := ρ n)
      (ω := ω) (min_le_right _ _) r
    rw [hI0, abs_zero, max_eq_left (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)] at h
    rwa [Real.norm_eq_abs]
  -- dominated convergence on `A`, at the times `s` and `t`
  have hlim : ∀ r ≤ t, Tendsto (fun n ↦ ∫ ω in A, stoppedProcess (I n) (ρ n) r ω ∂P) atTop
      (𝓝 (∫ ω in A, stoppedProcess M τ r ω ∂P)) := by
    intro r hrt
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (k : ℝ) + 2)
      (fun n ↦ ((hY n).integrable r).aestronglyMeasurable.restrict) (integrable_const _)
      (fun n ↦ ae_of_all _ (hYb n r)) (ae_restrict_of_ae ?_)
    filter_upwards [hconv, hM0] with ω hω hω0
    exact tendsto_stoppedProcess_min_hittingAfter hMc hIc k hω hω0 hrt
  exact tendsto_nhds_unique ((hlim s hst).congr fun n ↦ (hY n).setIntegral_eq hst hA)
    (hlim t le_rfl)

/-! ### Localization -/

/-- **A uniform limit of continuous martingales is a local martingale.** If, for each horizon `T`,
martingales `I n` with continuous paths starting at `0` converge to `M` uniformly on `[0, T]`
almost surely, then `M` is adapted, and the times `τ k` at which `|M|` first reaches `k + 1` are
stopping times, increase with `k`, tend to `∞`, and stop `M` into martingales. This holds when
`ℱ_0` contains the null sets, each `M t` is measurable and the paths of `M` are continuous. -/
theorem localMartingale_of_forall_tendstoUniformlyOn
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hMm : ∀ t, Measurable (M t)) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hI : ∀ T : ℝ≥0, ∃ I : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, Martingale (I n) ℱ P) ∧
      (∀ n ω, Continuous fun t ↦ I n t ω) ∧ (∀ n ω, I n 0 ω = 0) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Set.Icc 0 T)) :
    Adapted ℱ M ∧ ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ k, IsStoppingTime ℱ (τ k)) ∧
      (∀ ω, Monotone fun k ↦ τ k ω) ∧ (∀ ω, Tendsto (fun k ↦ τ k ω) atTop (𝓝 ⊤)) ∧
      ∀ k, Martingale (stoppedProcess M (τ k)) ℱ P := by
  have hadM : Adapted ℱ M := adapted_of_forall_tendstoUniformlyOn hnull hMm hI
  exact ⟨hadM, fun k ↦ hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0,
    fun k ↦ isStoppingTime_hittingAfter_of_continuous hadM hMc (isClosed_setOf_le_abs _) 0,
    monotone_hittingAfter_abs, tendsto_hittingAfter_abs_top hMc,
    martingale_stoppedProcess_hittingAfter_of_forall_tendstoUniformlyOn hnull hMm hMc hI⟩

/-- **A uniform limit of continuous martingales is a local martingale**, in the form of Mathlib's
`ProbabilityTheory.Locally`. The localizing sequence is that of
`localMartingale_of_forall_tendstoUniformlyOn`. Mathlib's definition also multiplies the stopped
process by the indicator of `{0 < τ k}`, an event of full measure since `M 0 = 0` almost surely. -/
theorem locally_martingale_of_forall_tendstoUniformlyOn
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hMm : ∀ t, Measurable (M t)) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hI : ∀ T : ℝ≥0, ∃ I : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, Martingale (I n) ℱ P) ∧
      (∀ n ω, Continuous fun t ↦ I n t ω) ∧ (∀ n ω, I n 0 ω = 0) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Set.Icc 0 T)) :
    Locally (fun X ↦ Martingale X ℱ P) ℱ M P := by
  have hadM : Adapted ℱ M := adapted_of_forall_tendstoUniformlyOn hnull hMm hI
  have hτ : ∀ k : ℕ, IsStoppingTime ℱ (hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0) := fun k ↦
    isStoppingTime_hittingAfter_of_continuous hadM hMc (isClosed_setOf_le_abs _) 0
  have hM0 : M 0 =ᵐ[P] 0 := ae_eq_zero_of_forall_tendstoUniformlyOn hI
  refine ⟨fun k ↦ hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0,
    { isStoppingTime := hτ
      tendsto_top := ae_of_all _ (tendsto_hittingAfter_abs_top hMc)
      mono := ae_of_all _ monotone_hittingAfter_abs }, fun k ↦ ?_⟩
  have hX := martingale_stoppedProcess_hittingAfter_of_forall_tendstoUniformlyOn hnull hMm hMc hI k
  beta_reduce
  rw [stoppedProcess_indicator_comm']
  -- the event `{0 < τ k}` is `ℱ_0`-measurable, and almost sure
  have hS : MeasurableSet[ℱ ⊥] {ω | ⊥ < hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω} :=
    (hτ k).measurableSet_gt ⊥
  refine hX.congr (fun r ↦ (hX.stronglyMeasurable r).indicator (ℱ.mono bot_le _ hS)) fun r ↦ ?_
  filter_upwards [hM0] with ω hω
  have hpos : ⊥ < hittingAfter M {x | (k : ℝ) + 1 ≤ |x|} 0 ω := by
    refine not_le.1 fun hle ↦ ?_
    obtain ⟨j, hj, hjs⟩ := (hittingAfter_le_iff_of_continuous hMc (isClosed_setOf_le_abs _)
      (i := 0)).1 (hle.trans bot_le)
    obtain rfl : j = 0 := le_antisymm hj.2 hj.1
    have h0 : M 0 ω = 0 := hω
    have h1 : (k : ℝ) + 1 ≤ |M 0 ω| := hjs
    rw [h0, abs_zero] at h1
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  exact (indicator_of_mem hpos _).symm

end AnalysisBase.Stochastic
