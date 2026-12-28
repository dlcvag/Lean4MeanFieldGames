/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.ItoIntegralShift
import AnalysisBase.Stochastic.SDECoefficients

/-! # A solution of a stochastic differential equation restarted at a time `t`

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 7.1.2 (the Markov property of
Itô diffusions), whose proof starts from `X_r = X_t + ∫_t^r b(X_u) du + ∫_t^r σ(X_u) dB_u` for
`r ≥ t`.

For `v ≤ S`, subtract the equation of `X` at time `t` from the equation at time `t + v`. The drift
of the difference is `∫_t^{t+v} b(s, X_s) ds = ∫_0^v b(t + r, X_{t+r}) dr`, since Lebesgue measure
on `[t, t + v]` is the translate of Lebesgue measure on `[0, v]` (`timeVolume_add_eq_map`). By the
linear growth, the integrands `σ_ij(s, X_s)` are square integrable on `[0, t + v] × Ω`, so their
integrals against the coordinates of `B` are those of Definition 3.1.6, which are additive over
intervals (`itoIntegral_add_itoIntegral`). What remains is `∫_t^{t+v} σ_ij(s, X_s) dB_j(s)`, almost
surely equal to `∫_0^v σ_ij(t + r, X_{t+r}) d(B_j(t + r) - B_j(t))` (`itoIntegralW_shift_ae`). The
continuity of the paths and `E ∫_0^S |X_{t+v}|² dv < ∞` follow from the same properties of `X` on
`[0, T]`, since `t + S ≤ T`.

## Main results

* `AnalysisBase.Stochastic.IsSDESolution.shift`: if `X` is a solution on `[0, T]`, then
  `v ↦ X_{t+v}` is a solution on `[0, S]`, for `t + S ≤ T`, started at `X_t`, for the Brownian
  motion `v ↦ B_{t+v} - B_t` and the filtration `v ↦ ℱ_{t+v}`. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

/-- Lebesgue measure on `[a, c]` is the sum of Lebesgue measure on `[a, b]` and on `[b, c]`. -/
private lemma timeVolume_add_timeVolume_shift {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    timeVolume a b + timeVolume b c = timeVolume a c := by
  have h0 : Measure.comap ((↑) : ℝ≥0 → ℝ) volume {b} = 0 := by
    rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton]
    exact Real.volume_singleton
  simp only [timeVolume]
  rw [← Measure.restrict_union_add_inter _ measurableSet_Icc, Set.Icc_union_Icc_eq_Icc hab hbc,
    Set.Icc_inter_Icc_eq_singleton hab hbc, Measure.restrict_eq_zero.2 h0, add_zero]

/-- For `t + v ≤ T`, `∫_0^v g(t + r) dr ≤ ∫_0^T g(s) ds`, for a measurable `g ≥ 0`. -/
private lemma lintegral_timeVolume_const_add_le {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g)
    {t v T : ℝ≥0} (h : t + v ≤ T) :
    ∫⁻ r, g (t + r) ∂(timeVolume 0 v) ≤ ∫⁻ s, g s ∂(timeVolume 0 T) := by
  rw [← lintegral_map hg (measurable_const_add t), ← timeVolume_add_eq_map]
  exact lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc zero_le h) le_rfl) le_rfl

/-- `∫_0^{t+v} g(s) ds = ∫_0^t g(s) ds + ∫_0^v g(t + r) dr` for `g` integrable on `[0, t + v]`. -/
private lemma integral_timeVolume_zero_add {g : ℝ≥0 → ℝ} (hg : Measurable g) {t v : ℝ≥0}
    (hgi : Integrable g (timeVolume 0 (t + v))) :
    ∫ s, g s ∂(timeVolume 0 (t + v)) =
      ∫ s, g s ∂(timeVolume 0 t) + ∫ r, g (t + r) ∂(timeVolume 0 v) := by
  have hadd := timeVolume_add_timeVolume_shift zero_le (le_self_add : t ≤ t + v)
  rw [← hadd] at hgi
  rw [← hadd, integral_add_measure hgi.left_of_add_measure hgi.right_of_add_measure,
    timeVolume_add_eq_map,
    integral_map (measurable_const_add t).aemeasurable hg.aestronglyMeasurable]

/-- `∫_0^{t+v} f dB = ∫_0^t f dB + ∫_0^v f_{t+r} d(B_{t+r} - B_t)` a.s., for `f ∈ V(0, t + v)`. -/
private lemma itoIntegralW_zero_add_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {t v : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 (t + v)).prod P)) :
    itoIntegralW B ℱ P 0 (t + v) f =ᵐ[P] fun ω ↦ itoIntegralW B ℱ P 0 t f ω +
      itoIntegralW (fun r ω ↦ B (t + r) ω - B t ω) (shiftFiltration ℱ t) P 0 v
        (fun r ω ↦ f (t + r) ω) ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have htv : t ≤ t + v := le_self_add
  have hf₁ : MemLp (Function.uncurry f) 2 ((timeVolume 0 t).prod P) :=
    hf.mono_measure (timeVolume_prod_le le_rfl htv)
  have hf₂ : MemLp (Function.uncurry f) 2 ((timeVolume t (t + v)).prod P) :=
    hf.mono_measure (timeVolume_prod_le zero_le le_rfl)
  -- the integral of Definition 3.1.6 is additive over intervals
  have hadd : itoIntegral B ℱ P 0 (t + v) f =
      itoIntegral B ℱ P 0 t f + itoIntegral B ℱ P t (t + v) f := by
    rcases (zero_le : (0 : ℝ≥0) ≤ t).lt_or_eq with h0 | rfl
    · rcases htv.lt_or_eq with h1 | h1
      · exact itoIntegral_add_itoIntegral hB h0 h1 hfm hfa hf
      · rw [← h1, itoIntegral_self, add_zero]
    · rw [itoIntegral_self]
      exact (zero_add _).symm
  -- `r ↦ f (t + r)` is of the class `W(0, v)`
  have hW : (fun r ω ↦ f (t + r) ω) ∈ itoClassW (shiftFiltration ℱ t) P 0 v := by
    refine ⟨hfm.comp (((measurable_const_add t).comp measurable_fst).prodMk measurable_snd),
      fun r ↦ hfa (t + r), ?_⟩
    filter_upwards [(mem_itoClassW_of_memLp hfm hfa hf).2.2] with ω hω
    exact (lintegral_timeVolume_const_add_le
      ((hfm.comp measurable_prodMk_right).pow_const 2).ennreal_ofReal le_rfl).trans_lt hω
  filter_upwards [itoIntegralW_ae_eq_itoIntegral hB zero_le hfm hfa hf,
    itoIntegralW_ae_eq_itoIntegral hB zero_le hfm hfa hf₁,
    itoIntegralW_ae_eq_itoIntegral hB htv hfm hfa hf₂, itoIntegralW_shift_ae hB t v hW,
    Lp.coeFn_add (itoIntegral B ℱ P 0 t f) (itoIntegral B ℱ P t (t + v) f)] with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, hadd, h₅, Pi.add_apply, ← h₂, ← h₃, h₄]

end Helpers

/-- **A solution restarted at time `t`** (Øksendal, proof of Theorem 7.1.2): let `B` be an
`m`-dimensional Brownian motion for `ℱ`, and let `b` and `σ` be measurable, with linear growth
(5.2.1) for `t ≤ T`. If `X` solves `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`, `0 ≤ t ≤ T`, `X_0 = Z`,
and `t + S ≤ T`, then `v ↦ X_{t+v}` solves the equation with coefficients `b(t + v, x)`,
`σ(t + v, x)` on `[0, S]`, started at `X_t`, for the Brownian motion `v ↦ B_{t+v} - B_t` and the
filtration `v ↦ ℱ_{t+v}`. -/
theorem IsSDESolution.shift {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsSDESolution X b σ Z B ℱ P T) {t S : ℝ≥0} (htS : t + S ≤ T) :
    IsSDESolution (fun v ω ↦ X (t + v) ω) (fun v ↦ b (t + v)) (fun v ↦ σ (t + v)) (X t)
      (fun v ω ↦ B (t + v) ω - B t ω) (shiftFiltration ℱ t) P S := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  -- the coordinates of the coefficients, and their growth
  have hbi : ∀ i, Measurable (Function.uncurry fun s x ↦ b s x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hb
  have hσi : ∀ i j, Measurable (Function.uncurry fun s x ↦ σ s x i j) := fun i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)
  have hbC : ∀ i, ∀ s ≤ T, ∀ x, |b s x i| ≤ C * (1 + ‖x‖) := fun i s hs x ↦ by
    rw [← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le (b s x) i).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans (hC s hs x)
  have hσC : ∀ i j, ∀ s ≤ T, ∀ x, |σ s x i j| ≤ C * (1 + ‖x‖) := fun i j s hs x ↦ by
    refine (Real.abs_le_sqrt ?_).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC s hs x))
    exact (Finset.single_le_sum (f := fun j ↦ σ s x i j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, σ s x i j ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  refine
    { measurable := hX.measurable.comp
        (((measurable_const_add t).comp measurable_fst).prodMk measurable_snd)
      adapted := fun v ↦ hX.adapted (t + v)
      ae_continuousOn := ?_
      lintegral_sq_lt_top := ?_
      measurable_drift := fun i ↦ (hX.measurable_drift i).comp
        (((measurable_const_add t).comp measurable_fst).prodMk measurable_snd)
      adapted_drift := fun i v ↦ hX.adapted_drift i (t + v)
      ae_lintegral_drift_lt_top := fun i ↦ by
        filter_upwards [hX.ae_lintegral_drift_lt_top i] with ω hω
        exact (lintegral_timeVolume_const_add_le
          ((hX.measurable_drift i).comp measurable_prodMk_right).enorm htS).trans_lt hω
      mem_itoClassW := fun i j ↦ by
        obtain ⟨hm, ha, hsq⟩ := hX.mem_itoClassW i j
        refine ⟨hm.comp (((measurable_const_add t).comp measurable_fst).prodMk measurable_snd),
          fun v ↦ ha (t + v), ?_⟩
        filter_upwards [hsq] with ω hω
        exact (lintegral_timeVolume_const_add_le
          ((hm.comp measurable_prodMk_right).pow_const 2).ennreal_ofReal htS).trans_lt hω
      ae_eq := fun v hv i ↦ ?_ }
  · filter_upwards [hX.ae_continuousOn] with ω hω
    exact hω.comp (continuous_const.add continuous_id).continuousOn
      fun v hv ↦ ⟨zero_le, (add_le_add_right hv.2 t).trans htS⟩
  · refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hX.lintegral_sq_lt_top
    exact lintegral_timeVolume_const_add_le
      ((hX.measurable.comp measurable_prodMk_right).enorm.pow_const 2) htS
  · have hvT : t + v ≤ T := (add_le_add_right hv t).trans htS
    -- the coefficients along `X` are square integrable on `[0, t + v] × Ω`
    have hX2 : ∫⁻ ω, ∫⁻ s, ‖X s ω‖ₑ ^ 2 ∂(timeVolume 0 (t + v)) ∂P < ∞ :=
      lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono'
        (Measure.restrict_mono (Set.Icc_subset_Icc le_rfl hvT) le_rfl) le_rfl)
        hX.lintegral_sq_lt_top
    have hbL : MemLp (Function.uncurry fun s ω ↦ b s (X s ω) i) 2
        ((timeVolume 0 (t + v)).prod P) :=
      memLp_comp_process_of_le (hbi i) hX.measurable (fun s hs x ↦ hbC i s (hs.trans hvT) x) hX2
    have hσL : ∀ j, MemLp (Function.uncurry fun s ω ↦ σ s (X s ω) i j) 2
        ((timeVolume 0 (t + v)).prod P) := fun j ↦
      memLp_comp_process_of_le (hσi i j) hX.measurable
        (fun s hs x ↦ hσC i j s (hs.trans hvT) x) hX2
    have hbI : ∀ᵐ ω ∂P, Integrable (fun s ↦ b s (X s ω) i) (timeVolume 0 (t + v)) :=
      (hbL.integrable one_le_two).prod_left_ae
    -- the stochastic integrals over `[0, t + v]` split at `t`
    have hdB : ∀ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 (t + v) (fun s ω ↦ σ s (X s ω) i j)
        =ᵐ[P] fun ω ↦
          itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X s ω) i j) ω +
          itoIntegralW (fun r ω ↦ B (t + r) ω j - B t ω j) (shiftFiltration ℱ t) P 0 v
            (fun r ω ↦ σ (t + r) (X (t + r) ω) i j) ω := fun j ↦
      itoIntegralW_zero_add_ae (hB.isFilteredPreBrownianReal_coord j)
        (measurable_uncurry_comp_process (hσi i j) hX.measurable)
        (adapted_comp_process (hσi i j) hX.adapted) (hσL j)
    -- subtract the equation at time `t` from the equation at time `t + v`
    filter_upwards [hX.ae_eq t (le_self_add.trans hvT) i, hX.ae_eq (t + v) hvT i, hbI,
      ae_all_iff.2 hdB] with ω h₁ h₂ h₃ h₄
    have hbm : Measurable fun s ↦ b s (X s ω) i :=
      (measurable_uncurry_comp_process (hbi i) hX.measurable).comp measurable_prodMk_right
    simp only [PiLp.sub_apply]
    rw [h₂, h₁, integral_timeVolume_zero_add hbm h₃, Finset.sum_congr rfl fun j _ ↦ h₄ j,
      Finset.sum_add_distrib]
    ring

end AnalysisBase.Stochastic
