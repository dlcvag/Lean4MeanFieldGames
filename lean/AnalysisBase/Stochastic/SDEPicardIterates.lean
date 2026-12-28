/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.SDEEstimate
import AnalysisBase.Stochastic.SDEIterateBound
import AnalysisBase.Stochastic.SDEPicardStep

/-!
# The Picard iterates of a stochastic differential equation

Øksendal, *Stochastic Differential Equations*, proves the existence part of Theorem 5.2.1 with
the Picard iteration (5.2.12), `Y^{(0)}_t = Z` and
`Y^{(k+1)}_t = Z + ∫_0^t b(s, Y^{(k)}_s) ds + ∫_0^t σ(s, Y^{(k)}_s) dB_s`,
and bounds its increments by (5.2.13). This file builds the whole sequence of iterates, with
that bound in the geometric form `E|Y^{(k+1)}_t - Y^{(k)}_t|² ≤ K 4⁻ᵏ` for `t ≤ T`, in which
`exists_limit_of_lintegral_sq_sub_le` takes their limit.

`exists_sde_picard_step` gives one step of the iteration as a jointly measurable adapted process
with almost every path continuous on `[0, T]`, from such a process `Y` with
`E ∫_0^T |Y_t|² dt < ∞`. The growth condition (5.2.1) shows that the new iterate `X` keeps that
bound: by `lintegral_norm_sub_sq_le_of_sde_growth`,
`E|X_t - Z|² ≤ 2 (1 + T) C² ∫_0^T E(1 + |Y_s|)² ds` for every `t ≤ T`, so `E|X_t|²` is bounded
on `[0, T]` (`lintegral_lintegral_norm_sq_lt_top_of_sde`). The step can therefore be iterated.
The same estimate with `Y = Z` gives `E|Y^{(1)}_t - Y^{(0)}_t|² ≤ A t`, the estimate of the
uniqueness proof (`lintegral_norm_sub_sq_le_of_sde`) gives
`E|Y^{(k+2)}_t - Y^{(k+1)}_t|² ≤ A ∫_0^t E|Y^{(k+1)}_s - Y^{(k)}_s|² ds`, and
`le_ofReal_exp_mul_geometric` turns the two into `E|Y^{(k+1)}_t - Y^{(k)}_t|² ≤ e^{4AT} 4⁻ᵏ`.

## Main results

* `AnalysisBase.Stochastic.lintegral_lintegral_norm_sq_lt_top_of_sde`: a step of the Picard
  iteration keeps `E ∫_0^T |Y_t|² dt < ∞`.
* `AnalysisBase.Stochastic.exists_sde_picard_iterates`: the Picard iterates (5.2.12), jointly
  measurable, adapted, with almost every path continuous on `[0, T]` and
  `E ∫_0^T |Y^{(k)}_t|² dt < ∞`, and with `E|Y^{(k+1)}_t - Y^{(k)}_t|² ≤ K 4⁻ᵏ` for `t ≤ T`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

/-- The pointwise inequality `(1 + |x|)² ≤ 2 + 2 |x|²`, in `ℝ≥0∞`. -/
private lemma ofReal_one_add_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ((1 + ‖x‖) ^ 2) ≤ 2 + 2 * ‖x‖ₑ ^ 2 := by
  have h : (1 + ‖x‖) ^ 2 ≤ 2 + 2 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  calc ENNReal.ofReal ((1 + ‖x‖) ^ 2) ≤ ENNReal.ofReal (2 + 2 * ‖x‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 + 2 * ‖x‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The pointwise inequality `|x|² ≤ 2 |x - z|² + 2 |z|²`, in `ℝ≥0∞`. -/
private lemma enorm_sq_le_two_mul_enorm_sub_sq_add {E : Type*} [SeminormedAddCommGroup E]
    (x z : E) : ‖x‖ₑ ^ 2 ≤ 2 * ‖x - z‖ₑ ^ 2 + 2 * ‖z‖ₑ ^ 2 := by
  have h1 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by linarith [norm_sub_norm_le x z]
  have h2 : ‖x‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg x) h1 2, sq_nonneg (‖x - z‖ - ‖z‖)]
  have he : ∀ y : E, ‖y‖ₑ ^ 2 = ENNReal.ofReal (‖y‖ ^ 2) := fun y ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  calc ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := he x
    _ ≤ ENNReal.ofReal (2 * ‖x - z‖ ^ 2 + 2 * ‖z‖ ^ 2) := ENNReal.ofReal_le_ofReal h2
    _ = 2 * ‖x - z‖ₑ ^ 2 + 2 * ‖z‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, he, he]

/-- On a finite measure, `∫ (1 + |f|)² < ∞` when `∫ |f|² < ∞`, as lower integrals. -/
private lemma lintegral_ofReal_one_add_norm_sq_lt_top {α E : Type*} {mα : MeasurableSpace α}
    [SeminormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {f : α → E}
    (hf : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ∞) : ∫⁻ a, ENNReal.ofReal ((1 + ‖f a‖) ^ 2) ∂μ < ∞ := by
  calc ∫⁻ a, ENNReal.ofReal ((1 + ‖f a‖) ^ 2) ∂μ ≤ ∫⁻ a, (2 + 2 * ‖f a‖ₑ ^ 2) ∂μ :=
        lintegral_mono fun a ↦ ofReal_one_add_norm_sq_le (f a)
    _ = 2 * μ Set.univ + 2 * ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top _ _),
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf⟩

end Helpers

/-- **A step of the Picard iteration keeps (5.2.5)** (Øksendal, proof of Theorem 5.2.1): let `B`
be an `m`-dimensional Brownian motion for `ℱ`, let `b` and `σ` be measurable with linear growth
(5.2.1) on `[0, T]`, and let `Z` be measurable with `E|Z|² < ∞`. Let `Y` be a jointly measurable
adapted process with `E ∫_0^T |Y_t|² dt < ∞`. If a jointly measurable process `X` is, almost
surely for each `t ≤ T` and coordinate by coordinate,
`Z + ∫_0^t b(s, Y_s) ds + ∫_0^t σ(s, Y_s) dB_s`, then `E ∫_0^T |X_t|² dt < ∞`. -/
theorem lintegral_lintegral_norm_sq_lt_top_of_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : Measurable Z) (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hY : Measurable (Function.uncurry Y))
    (hYa : Adapted ℱ Y) (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable (Function.uncurry X))
    (hXY : ∀ t ≤ T, ∀ i, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦
      Z ω i + ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω) :
    ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞ := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  -- `∫_0^T E(1 + |Y_s|)² ds < ∞`, through the product measure
  have hM : ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂P ∂(timeVolume 0 T) < ∞ := by
    have hm : Measurable fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal ((1 + ‖Y p.1 p.2‖) ^ 2) :=
      ((measurable_const.add hY.norm).pow_const 2).ennreal_ofReal
    have hY2' : ∫⁻ p, ‖Y p.1 p.2‖ₑ ^ 2 ∂((timeVolume 0 T).prod P) < ∞ :=
      (lintegral_prod_symm _ (hY.enorm.pow_const 2).aemeasurable).trans_lt hY2
    exact (lintegral_prod _ hm.aemeasurable).symm.trans_lt
      (lintegral_ofReal_one_add_norm_sq_lt_top hY2')
  -- `E|X_t|²` is bounded on `[0, T]`
  have hXt : ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P ≤
      2 * (ENNReal.ofReal (2 * (1 + T) * C ^ 2) *
        ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂P ∂(timeVolume 0 T)) +
      2 * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P := by
    intro t ht
    have hXm : Measurable fun ω ↦ 2 * ‖X t ω - Z ω‖ₑ ^ 2 :=
      (((hX.comp measurable_prodMk_left).sub hZ).enorm.pow_const 2).const_mul 2
    have h1 := lintegral_norm_sub_sq_le_of_sde_growth hB hb hσ hC hY hYa hY2 ht (hXY t ht)
    have h2 : ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂P ∂(timeVolume 0 t) ≤
        ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂P ∂(timeVolume 0 T) :=
      lintegral_mono' (timeVolume_zero_mono ht) le_rfl
    calc ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, (2 * ‖X t ω - Z ω‖ₑ ^ 2 + 2 * ‖Z ω‖ₑ ^ 2) ∂P :=
          lintegral_mono fun ω ↦ enorm_sq_le_two_mul_enorm_sub_sq_add _ _
      _ = 2 * ∫⁻ ω, ‖X t ω - Z ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left hXm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ _ := by
          gcongr
          exact h1.trans (mul_le_mul_right h2 _)
  have hK : 2 * (ENNReal.ofReal (2 * (1 + T) * C ^ 2) *
      ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂P ∂(timeVolume 0 T)) +
      2 * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞ :=
    ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM),
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top hZ2⟩
  calc ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P
      = ∫⁻ t, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T) :=
        lintegral_lintegral_swap ((hX.comp measurable_swap).enorm.pow_const 2).aemeasurable
    _ ≤ ∫⁻ _, (2 * (ENNReal.ofReal (2 * (1 + T) * C ^ 2) *
          ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂P ∂(timeVolume 0 T)) +
          2 * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P) ∂(timeVolume 0 T) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(ae_restrict_mem measurableSet_Icc :
          ∀ᵐ s ∂(timeVolume 0 T), s ∈ Set.Icc (0 : ℝ≥0) T)] with t ht
        exact hXt t ht.2
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top hK (measure_lt_top _ _)

/-- **The Picard iterates of an SDE** (Øksendal, proof of Theorem 5.2.1, (5.2.12) and (5.2.13)):
let `B` be an `m`-dimensional Brownian motion for `ℱ`, jointly measurable with almost every path
continuous, let `b` and `σ` be jointly measurable with linear growth (5.2.1) and Lipschitz in the
space variable (5.2.2) on `[0, T]`, and let `Z` be `ℱ 0`-measurable with `E|Z|² < ∞`. There are
processes `Y k`, with `Y 0 = Z`, jointly measurable, adapted to `ℱ`, with almost every path
continuous on `[0, T]` and `E ∫_0^T |Y_k(t)|² dt < ∞`, such that, almost surely for each `t ≤ T`
and each coordinate `i`,
`Y_{k+1}(t)_i = Z_i + ∫_0^t b_i(s, Y_k(s)) ds + ∑_j ∫_0^t σ_ij(s, Y_k(s)) dB_j(s)`, and a
constant `K ≥ 0` with `E|Y_{k+1}(t) - Y_k(t)|² ≤ K 4⁻ᵏ` for every `k` and `t ≤ T`. The
filtration need not contain the null sets. -/
theorem exists_sde_picard_iterates {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : Measurable[ℱ 0] Z)
    (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞) :
    ∃ (Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (K : ℝ), 0 ≤ K ∧ Y 0 = (fun _ ↦ Z) ∧
      (∀ k, Measurable (Function.uncurry (Y k))) ∧ (∀ k, Adapted ℱ (Y k)) ∧
      (∀ k, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y k t ω) (Set.Icc 0 T)) ∧
      (∀ k, ∫⁻ ω, ∫⁻ t, ‖Y k t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) ∧
      (∀ k, ∀ t ≤ T, ∀ i, (fun ω ↦ Y (k + 1) t ω i) =ᵐ[P] fun ω ↦
        Z ω i + ∫ s, b s (Y k s ω) i ∂(timeVolume 0 t) +
          ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y k s ω) i j) ω) ∧
      ∀ k, ∀ t ≤ T,
        ∫⁻ ω, ‖Y (k + 1) t ω - Y k t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (K * (1 / 4) ^ k) := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hZm : Measurable Z := hZ.mono (ℱ.le 0) le_rfl
  -- one step of the iteration, on the processes with the properties of the iterates
  have hstep : ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
      (Measurable (Function.uncurry Y) ∧ Adapted ℱ Y ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T)) ∧
        ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) →
      ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
        (Measurable (Function.uncurry X) ∧ Adapted ℱ X ∧
          (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
          ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) ∧
        ∀ t ≤ T, ∀ i, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦
          Z ω i + ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) +
            ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω := by
    rintro Y ⟨hYm, hYa, hYc, hY2⟩
    obtain ⟨X, hXm, hXa, hXc, hXY⟩ :=
      exists_sde_picard_step hB hBm hBc hb hσ hC hD hZ hYm hYa hYc hY2
    exact ⟨X, ⟨hXm, hXa, hXc, lintegral_lintegral_norm_sq_lt_top_of_sde hB hb hσ hC hZm hZ2
      hYm hYa hY2 hXm hXY⟩, hXY⟩
  choose! g hgp hgf using hstep
  -- the iterates
  obtain ⟨Y, hY0, hYs⟩ : ∃ Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
      Y 0 = (fun _ ↦ Z) ∧ ∀ k, Y (k + 1) = g (Y k) :=
    ⟨fun k ↦ g^[k] (fun _ ↦ Z), rfl, fun k ↦ Function.iterate_succ_apply' g k _⟩
  have hp : ∀ k, Measurable (Function.uncurry (Y k)) ∧ Adapted ℱ (Y k) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y k t ω) (Set.Icc 0 T)) ∧
      ∫⁻ ω, ∫⁻ t, ‖Y k t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞ := by
    intro k
    induction k with
    | zero =>
      rw [hY0]
      refine ⟨hZm.comp measurable_snd, fun t ↦ hZ.mono (ℱ.mono zero_le) le_rfl,
        ae_of_all _ fun ω ↦ continuousOn_const, ?_⟩
      simp only [lintegral_const]
      rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]
      exact ENNReal.mul_lt_top hZ2 (measure_lt_top _ _)
    | succ k ih =>
      rw [hYs]
      exact hgp _ ih
  have hYf : ∀ k, ∀ t ≤ T, ∀ i, (fun ω ↦ Y (k + 1) t ω i) =ᵐ[P] fun ω ↦
      Z ω i + ∫ s, b s (Y k s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y k s ω) i j) ω := by
    intro k
    rw [hYs]
    exact hgf _ (hp k)
  -- the constants of (5.2.13)
  obtain ⟨c, hc_eq⟩ : ∃ c, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Z ω‖) ^ 2) ∂P = c := ⟨_, rfl⟩
  have hc : c < ∞ := by
    rw [← hc_eq]
    exact lintegral_ofReal_one_add_norm_sq_lt_top hZ2
  obtain ⟨A, hA₁, hA₂⟩ : ∃ A : ℝ, 2 * (1 + T) * C ^ 2 * c.toReal ≤ A ∧
      2 * (1 + T) * D ^ 2 ≤ A :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hA : 0 ≤ A := le_trans (by positivity) hA₂
  -- the first increment, from the growth condition (5.2.1)
  have hv0 : ∀ t ≤ T, ∫⁻ ω, ‖Y (0 + 1) t ω - Y 0 t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (A * t) := by
    intro t ht
    have h := lintegral_norm_sub_sq_le_of_sde_growth hB hb hσ hC (hp 0).1 (hp 0).2.1
      (hp 0).2.2.2 ht (hYf 0 t ht)
    have hY0' : ∀ s ω, Y 0 s ω = Z ω := fun s ω ↦ by rw [hY0]
    simp only [hY0', hc_eq, lintegral_const, timeVolume_univ, NNReal.coe_zero, sub_zero,
      ENNReal.ofReal_coe_nnreal] at h
    simp only [hY0']
    refine h.trans ?_
    calc ENNReal.ofReal (2 * (1 + T) * C ^ 2) * (c * (t : ℝ≥0∞))
        = ENNReal.ofReal (2 * (1 + T) * C ^ 2 * c.toReal * t) := by
          rw [ENNReal.ofReal_mul' (NNReal.coe_nonneg t), ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hc.ne, ENNReal.ofReal_coe_nnreal, ← mul_assoc]
      _ ≤ ENNReal.ofReal (A * t) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA₁ (NNReal.coe_nonneg t))
  -- the later increments, from the Lipschitz condition (5.2.2)
  have hvs : ∀ k, ∀ t ≤ T, ∫⁻ ω, ‖Y (k + 1 + 1) t ω - Y (k + 1) t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal A * ∫⁻ s, ∫⁻ ω, ‖Y (k + 1) s ω - Y k s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 t) := by
    intro k t ht
    exact (lintegral_norm_sub_sq_le_of_sde hB hb hσ hC hD (hp (k + 1)).1 (hp (k + 1)).2.1
      (hp (k + 1)).2.2.2 (hp k).1 (hp k).2.1 (hp k).2.2.2 ht (hYf (k + 1) t ht)
      (hYf k t ht)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hA₂) _)
  have hv := le_ofReal_exp_mul_geometric hA
    (v := fun k t ↦ ∫⁻ ω, ‖Y (k + 1) t ω - Y k t ω‖ₑ ^ 2 ∂P) hv0 hvs
  exact ⟨Y, Real.exp (4 * A * T), (Real.exp_pos _).le, hY0, fun k ↦ (hp k).1,
    fun k ↦ (hp k).2.1, fun k ↦ (hp k).2.2.1, fun k ↦ (hp k).2.2.2, hYf, hv⟩

end AnalysisBase.Stochastic
