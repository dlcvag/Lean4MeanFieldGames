/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.ItoIntegralShift
import AnalysisBase.Stochastic.SDECoefficients
import AnalysisBase.Stochastic.SDEIntegrands
import AnalysisBase.Stochastic.SDEStability

/-! # Itô diffusions, solutions on bounded intervals, and the change of the starting time

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 7.1. An Itô diffusion
(`IsItoDiffusion`, Definition 7.1.1) started at time `0` is a process that solves the equation on
`[0, T]` (`IsSDESolution`) for every `T`. A diffusion started at `x` at time `s`, seen from time
`s`, is the diffusion started at `x` at time `0` for the Brownian motion `B_{s+v} - B_s` and the
filtration `ℱ_{s+v}` (7.1.6), and conversely.

The equation of `X` at time `s + v` and the equation of `v ↦ X_{s+v}` at time `v` have the same
right side, almost surely: `∫_s^{s+v} b(X_u) du = ∫_0^v b(X_{s+r}) dr`, since Lebesgue measure on
`[s, s + v]` is the translate of Lebesgue measure on `[0, v]` (`timeVolume_add_eq_map`), and
`∫_s^{s+v} σ(X_u) dB_u = ∫_0^v σ(X_{s+r}) d(B_{s+r} - B_s)` (`itoIntegralW_shift_ae`). The last
integrand is in the class `W(0, v)` because `σ` has linear growth and `E ∫_0^v |X_{s+r}|² dr < ∞`.

## Main results

* `AnalysisBase.Stochastic.IsItoDiffusion.isSDESolution`: a diffusion started at time `0` solves the
  equation on every `[0, T]`.
* `AnalysisBase.Stochastic.isItoDiffusion_of_forall_isSDESolution`: the converse.
* `AnalysisBase.Stochastic.IsItoDiffusion.shift`: (7.1.6), `v ↦ X_{s+v}` is a diffusion started at
  time `0`.
* `AnalysisBase.Stochastic.IsItoDiffusion.of_shift`: from a diffusion started at time `0` for
  `B_{s+v} - B_s` and `ℱ_{s+v}`, a diffusion started at time `s` for `B` and `ℱ`. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {s : ℝ≥0}
  {x : EuclideanSpace ℝ (Fin n)}

/-- **A diffusion started at time `0` solves the equation on every `[0, T]`** (Øksendal,
Definition 7.1.1 and Theorem 5.2.1). -/
theorem IsItoDiffusion.isSDESolution {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) (T : ℝ≥0) :
    IsSDESolution X (fun _ ↦ b) (fun _ ↦ σ) (fun _ ↦ x) B ℱ P T := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨C, hC⟩ := exists_growth_of_lipschitz hD
  obtain ⟨hbm, hσm⟩ := measurable_of_lipschitz hD
  -- The coefficients have linear growth componentwise, so along `X` they are in `W(0, T)`.
  have hbim : ∀ i, Measurable (Function.uncurry fun (_ : ℝ≥0) (y : EuclideanSpace ℝ (Fin n)) ↦
      b y i) := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hbm
  have hσim : ∀ i j, Measurable (Function.uncurry fun (_ : ℝ≥0) (y : EuclideanSpace ℝ (Fin n)) ↦
      σ y i j) := fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσm)
  have hbi : ∀ y i, |b y i| ≤ C * (1 + ‖y‖) := fun y i ↦ by
    have h1 : |b y i| ≤ ‖b y‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (b y) i
    exact h1.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hC y))
  have hσi : ∀ y i j, |σ y i j| ≤ C * (1 + ‖y‖) := fun y i j ↦ by
    refine (Real.abs_le_sqrt ?_).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC y))
    exact (Finset.single_le_sum (f := fun j ↦ σ y i j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, σ y i j ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hX2 := hX.lintegral_sq_lt_top T
  have hbW : ∀ i, (fun s ω ↦ b (X s ω) i) ∈ itoClassW ℱ P 0 T := fun i ↦
    mem_itoClassW_comp_process_of_le (h := fun _ y ↦ b y i) (hbim i) hX.measurable hX.adapted
      (fun _ _ y ↦ hbi y i) hX2
  exact
    { measurable := hX.measurable
      adapted := hX.adapted
      ae_continuousOn := hX.ae_continuousOn.mono fun _ h ↦ h.mono Set.Icc_subset_Ici_self
      lintegral_sq_lt_top := hX2
      measurable_drift := fun i ↦ (hbW i).1
      adapted_drift := fun i ↦ (hbW i).2.1
      ae_lintegral_drift_lt_top := fun i ↦ ae_lintegral_enorm_lt_top_of_mem_itoClassW (hbW i)
      mem_itoClassW := fun i j ↦
        mem_itoClassW_comp_process_of_le (h := fun _ y ↦ σ y i j) (hσim i j) hX.measurable
          hX.adapted (fun _ _ y ↦ hσi y i j) hX2
      ae_eq := fun t _ ↦ hX.ae_eq t zero_le }

/-- **A process that solves the equation on every `[0, T]` is a diffusion started at time `0`**
(Øksendal, Definition 7.1.1 and Theorem 5.2.1). -/
theorem isItoDiffusion_of_forall_isSDESolution {D : ℝ}
    (hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖)
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ T, IsSDESolution X (fun _ ↦ b) (fun _ ↦ σ) (fun _ ↦ x) B ℱ P T) :
    IsItoDiffusion X b σ 0 x B ℱ P where
  exists_lipschitz := ⟨D, hD⟩
  brownian := hB
  measurable_brownian := hBm
  ae_continuous_brownian := hBc
  measurable := (hX 0).measurable
  adapted := (hX 0).adapted
  ae_continuousOn := by
    filter_upwards [ae_all_iff.2 fun N : ℕ ↦ (hX N).ae_continuousOn] with ω hω t _
    obtain ⟨N, hN⟩ := exists_nat_gt t
    have hnhds : Set.Icc 0 (N : ℝ≥0) ∈ nhds t :=
      Filter.mem_of_superset (Iio_mem_nhds hN) fun r hr ↦ ⟨zero_le, (Set.mem_Iio.1 hr).le⟩
    exact ((hω N).continuousAt hnhds).continuousWithinAt
  lintegral_sq_lt_top T := (hX T).lintegral_sq_lt_top
  ae_eq t _ := (hX t).ae_eq t le_rfl

/-- `∫_s^{s+v} |X_t|² dt = ∫_0^v |X_{s+r}|² dr`. -/
private lemma lintegral_sq_timeVolume_add {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable (Function.uncurry X)) (s v : ℝ≥0) (ω : Ω) :
    ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume s (s + v)) =
      ∫⁻ r, ‖X (s + r) ω‖ₑ ^ 2 ∂(timeVolume 0 v) := by
  have h1 : Measurable fun t ↦ ‖X t ω‖ₑ ^ 2 :=
    (hX.comp measurable_prodMk_right).enorm.pow_const 2
  have h2 : Measurable fun r ↦ s + r := measurable_const.add measurable_id
  rw [timeVolume_add_eq_map, lintegral_map h1 h2]

/-- Along a process with `E ∫_0^v |Y_r|² dr < ∞`, the entries of a Lipschitz `σ` are in the class
`W(0, v)`. -/
private lemma comp_mem_itoClassW [IsFiniteMeasure P] {D : ℝ}
    (hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖)
    {𝒢 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable (Function.uncurry Y)) (hYa : Adapted 𝒢 Y) {v : ℝ≥0}
    (hY2 : ∫⁻ ω, ∫⁻ r, ‖Y r ω‖ₑ ^ 2 ∂(timeVolume 0 v) ∂P < ∞) (i : Fin n) (j : Fin m) :
    (fun r ω ↦ σ (Y r ω) i j) ∈ itoClassW 𝒢 P 0 v := by
  obtain ⟨C, hC⟩ := exists_growth_of_lipschitz hD
  have hσm : Measurable (Function.uncurry fun (_ : ℝ≥0) x ↦ σ x i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_of_lipschitz hD).2)
  have hσC : ∀ r ≤ v, ∀ x, |σ x i j| ≤ C * (1 + ‖x‖) := fun _ _ x ↦ by
    refine (Real.abs_le_sqrt ?_).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC x))
    exact (Finset.single_le_sum (f := fun j ↦ σ x i j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, σ x i j ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact mem_itoClassW_of_memLp (measurable_uncurry_comp_process hσm hY)
    (adapted_comp_process hσm hYa) (memLp_comp_process_of_le hσm hY hσC hY2)

/-- **(7.1.6)**: the right side of the equation on `[s, s + v]` is that of the equation for
`r ↦ X_{s+r}` on `[0, v]`, almost surely. -/
private lemma equation_shift_ae (hB : IsFilteredPreBrownianMotion B ℱ P) {D : ℝ}
    (hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable (Function.uncurry X))
    (hXa : Adapted (shiftFiltration ℱ s) fun r ω ↦ X (s + r) ω) {v : ℝ≥0}
    (hX2 : ∫⁻ ω, ∫⁻ r, ‖X (s + r) ω‖ₑ ^ 2 ∂(timeVolume 0 v) ∂P < ∞)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fun ω ↦ x i + ∫ r, b (X r ω) i ∂(timeVolume s (s + v)) +
        ∑ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P s (s + v) (fun r ω ↦ σ (X r ω) i j) ω) =ᵐ[P]
      fun ω ↦ x i + ∫ r, b (X (s + r) ω) i ∂(timeVolume 0 v) +
        ∑ j, itoIntegralW (fun r ω ↦ (B (s + r) ω - B s ω) j) (shiftFiltration ℱ s) P 0 v
          (fun r ω ↦ σ (X (s + r) ω) i j) ω := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hXs : Measurable (Function.uncurry fun r ω ↦ X (s + r) ω) :=
    hX.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hbi : Measurable fun x ↦ b x i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable.comp
      ((measurable_of_lipschitz hD).1.comp (measurable_const (a := (0 : ℝ≥0)).prodMk measurable_id))
  have hdrift : ∀ ω, ∫ r, b (X r ω) i ∂(timeVolume s (s + v)) =
      ∫ r, b (X (s + r) ω) i ∂(timeVolume 0 v) := fun ω ↦ by
    have h1 : Measurable fun r ↦ b (X r ω) i := hbi.comp (hX.comp measurable_prodMk_right)
    have h2 : Measurable fun r ↦ s + r := measurable_const.add measurable_id
    rw [timeVolume_add_eq_map, integral_map h2.aemeasurable h1.aestronglyMeasurable]
  have hito : ∀ᵐ ω ∂P, ∀ j,
      itoIntegralW (fun r ω ↦ B r ω j) ℱ P s (s + v) (fun r ω ↦ σ (X r ω) i j) ω =
        itoIntegralW (fun r ω ↦ (B (s + r) ω - B s ω) j) (shiftFiltration ℱ s) P 0 v
          (fun r ω ↦ σ (X (s + r) ω) i j) ω :=
    ae_all_iff.2 fun j ↦ itoIntegralW_shift_ae (hB.isFilteredPreBrownianReal_coord j) s v
      (f := fun r ω ↦ σ (X r ω) i j) (comp_mem_itoClassW hD hXs hXa hX2 i j)
  filter_upwards [hito] with ω hω
  simp only [hdrift, hω]

/-- The restarted Brownian motion `B_{s+v} - B_s` is jointly measurable if `B` is. -/
theorem measurable_uncurry_shift_sub (hBm : Measurable (Function.uncurry B)) :
    Measurable (Function.uncurry fun v ω ↦ B (s + v) ω - B s ω) :=
  (hBm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)).sub
    (hBm.comp (measurable_const.prodMk measurable_snd))

/-- The restarted Brownian motion `B_{s+v} - B_s` has almost surely continuous paths if `B` has. -/
theorem ae_continuous_shift_sub (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) :
    ∀ᵐ ω ∂P, Continuous fun v ↦ B (s + v) ω - B s ω :=
  hBc.mono fun _ hω ↦ (hω.comp (continuous_const.add continuous_id)).sub continuous_const

/-- **A diffusion seen from its starting time** (Øksendal, (7.1.6)): if `X` is the Itô diffusion
started at `x` at time `s`, then `v ↦ X_{s+v}` is the Itô diffusion started at `x` at time `0`, for
the Brownian motion `B_{s+v} - B_s` and the filtration `ℱ_{s+v}`. -/
theorem IsItoDiffusion.shift {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ s x B ℱ P) :
    IsItoDiffusion (fun v ω ↦ X (s + v) ω) b σ 0 x (fun v ω ↦ B (s + v) ω - B s ω)
      (shiftFiltration ℱ s) P := by
  have hXs : Adapted (shiftFiltration ℱ s) fun r ω ↦ X (s + r) ω := fun r ↦ hX.adapted (s + r)
  have hL2 : ∀ v, ∫⁻ ω, ∫⁻ r, ‖X (s + r) ω‖ₑ ^ 2 ∂(timeVolume 0 v) ∂P < ∞ := fun v ↦
    (lintegral_congr fun ω ↦ (lintegral_sq_timeVolume_add hX.measurable s v ω).symm).trans_lt
      (hX.lintegral_sq_lt_top (s + v))
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  refine ⟨⟨D, hD⟩, hX.brownian.shift s, measurable_uncurry_shift_sub hX.measurable_brownian,
    ae_continuous_shift_sub hX.ae_continuous_brownian,
    hX.measurable.comp ((measurable_const.add measurable_fst).prodMk measurable_snd), hXs, ?_, hL2,
    fun v _ i ↦ (hX.ae_eq (s + v) le_self_add i).trans
      (equation_shift_ae hX.brownian hD hX.measurable hXs (hL2 v) x i)⟩
  exact hX.ae_continuousOn.mono fun ω hω ↦
    hω.comp (continuous_const.add continuous_id).continuousOn fun _ _ ↦
      Set.mem_Ici.2 le_self_add

/-- **A diffusion from a later starting time** (Øksendal, (7.1.6), read from right to left): let `Y`
be the Itô diffusion started at `x` at time `0` for the Brownian motion `B_{s+v} - B_s` and the
filtration `ℱ_{s+v}`. Then `X_t = Y_{t-s}` for `t ≥ s`, and `X_t = x` for `t < s`, is the Itô
diffusion started at `x` at time `s` for `B` and `ℱ`. -/
theorem IsItoDiffusion.of_shift (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsItoDiffusion Y b σ 0 x (fun v ω ↦ B (s + v) ω - B s ω) (shiftFiltration ℱ s) P) :
    IsItoDiffusion (fun t ω ↦ if s ≤ t then Y (t - s) ω else x) b σ s x B ℱ P := by
  set X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ if s ≤ t then Y (t - s) ω else x with hX
  have hXs : (fun r ω ↦ X (s + r) ω) = Y := by
    funext r ω
    simp [hX]
  have hsub : Measurable fun t : ℝ≥0 ↦ t - s := (continuous_id.sub continuous_const).measurable
  have hXm : Measurable (Function.uncurry X) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (hY.measurable.comp ((hsub.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hL2 : ∀ v, ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume s (s + v)) ∂P < ∞ := fun v ↦ by
    refine (lintegral_congr fun ω ↦ ?_).trans_lt (hY.lintegral_sq_lt_top v)
    rw [lintegral_sq_timeVolume_add hXm, ← hXs]
  obtain ⟨D, hD⟩ := hY.exists_lipschitz
  refine ⟨⟨D, hD⟩, hB, hBm, hBc, hXm, fun t ↦ ?_, ?_, fun T ↦ ?_, fun t ht i ↦ ?_⟩
  · by_cases hst : s ≤ t
    · have h1 : Measurable[ℱ (s + (t - s))] (Y (t - s)) := hY.adapted (t - s)
      rw [add_tsub_cancel_of_le hst] at h1
      simpa [hX, hst] using h1
    · simp only [hX, hst, ite_false]
      exact measurable_const
  · refine hY.ae_continuousOn.mono fun ω hω ↦ ?_
    have h1 : ContinuousOn (fun t ↦ Y (t - s) ω) (Set.Ici s) :=
      hω.comp (continuous_id.sub continuous_const).continuousOn fun _ _ ↦ Set.mem_Ici.2 zero_le
    exact h1.congr fun t ht ↦ by simp only [hX, Set.mem_Ici.1 ht, ite_true]
  · rcases le_total s T with hsT | hTs
    · obtain ⟨v, rfl⟩ := exists_add_of_le hsT
      exact (hL2 v).trans_le' (lintegral_mono fun ω ↦ le_rfl)
    · refine (lintegral_mono fun ω ↦ lintegral_mono' ?_ le_rfl).trans_lt (hL2 0)
      exact Measure.restrict_mono (Set.Icc_subset_Icc_right (hTs.trans le_self_add)) le_rfl
  · obtain ⟨v, rfl⟩ := exists_add_of_le ht
    have hXa : Adapted (shiftFiltration ℱ s) fun r ω ↦ X (s + r) ω := by
      rw [hXs]
      exact hY.adapted
    have hX2 : ∫⁻ ω, ∫⁻ r, ‖X (s + r) ω‖ₑ ^ 2 ∂(timeVolume 0 v) ∂P < ∞ := by
      have h1 := hY.lintegral_sq_lt_top v
      rwa [← hXs] at h1
    have h1 := hY.ae_eq v zero_le i
    rw [← hXs] at h1
    exact h1.trans (equation_shift_ae hB hD hXm hXa hX2 x i).symm

end AnalysisBase.Stochastic
