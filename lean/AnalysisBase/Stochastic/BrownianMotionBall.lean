/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.FirstExitTime
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.FirstExitTimeMeasurability
import AnalysisBase.Stochastic.FirstExitTimePath
import AnalysisBase.Stochastic.GeneratorExamples
import AnalysisBase.Stochastic.HittingDistribution
import AnalysisBase.Stochastic.ItoProcess

/-! # Brownian motion and balls: exit, recurrence and transience

Øksendal, *Stochastic Differential Equations*, Example 7.4.2. The Brownian motion `a + B_t` in `ℝⁿ`
started at a point `a` of the ball `K = {x ; |x| < R}` leaves `K` after the expected time
`(R² - |a|²) / n`. Started at a point `a` with `|a| > R`, it hits `K` almost surely if `n = 2`, and
with probability `(|a| / R)^(2 - n) < 1` if `n > 2`.

**Proof.** At `x`, the generator `½ Δ` of `a + B_t` is `n φ'(|x|²) + 2 |x|² φ''(|x|²)` on a radial
function `φ(|x|²)`. On `|x|²` it is `n`, so Dynkin's formula at the time `min(k, τ_K)`, up to which
the motion stays in the closed ball, gives `n E[min(k, τ_K)] ≤ R² - |a|²`. Monotone convergence
gives `E[τ_K] < ∞`, so `τ_K < ∞` almost surely, and Dynkin's formula at `τ_K`, where the motion is
on the sphere of radius `R`, is (7.4.2).

Let now `0 < r < |a| < ρ`, and let `p` be the probability that the motion leaves the annulus
`{r < |x| < ρ}` at a point with `|x| = r`. It leaves the annulus no later than the ball of radius
`ρ`, so after a time with finite expectation. The functions `φ(|x|²)` with `φ = log` for `n = 2`,
and with `φ(s) = s^((2 - n) / 2)` for `n > 2`, are harmonic off the origin, so Dynkin's formula on
the closed annulus gives `φ(|a|²) = p φ(r²) + (1 - p) φ(ρ²)`, which is (7.4.3). As `ρ → ∞`, `p`
tends to the probability that the motion reaches the closed ball of radius `r` at a time `t > 0`,
since a continuous path is bounded up to the time at which it does. So this probability is `1` for
`n = 2`, where `φ(ρ²) → ∞`, and `(|a| / r)^(2 - n)` for `n > 2`, where `φ(ρ²) → 0`. For the open
ball `K`, take `r = R / 2` if `n = 2`, and let `r` increase to `R` if `n > 2`.

## Main results

* `AnalysisBase.Stochastic.ae_firstExitTime_ball_add_brownian_ne_top`,
  `AnalysisBase.Stochastic.lintegral_firstExitTime_ball_add_brownian`: the exit from `K`, (7.4.2).
* `AnalysisBase.Stochastic.ae_exists_add_brownian_mem_ball`: recurrence in `ℝ²`, (7.4.5).
* `AnalysisBase.Stochastic.measure_exists_add_brownian_mem_ball`: transience in `ℝⁿ`, `n > 2`. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-! ### Radial functions -/

/-- **The operator `½ Δ` on a radial function**: at `x`, the operator of `dX = dB` on the function
`y ↦ φ(|y|²)` is `n φ'(|x|²) + 2 |x|² φ''(|x|²)`. -/
private lemma diffusionOperator_radial {n : ℕ} {φ φ' : ℝ → ℝ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h1 : ∀ᶠ s in 𝓝 (‖x‖ ^ 2), HasDerivAt φ (φ' s) s)
    (h2 : HasDerivAt φ' c (‖x‖ ^ 2)) :
    diffusionOperator (fun _ ↦ 0) (fun _ i j ↦ if i = j then (1 : ℝ) else 0)
      (fun y ↦ φ (‖y‖ ^ 2)) x = n * φ' (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * c := by
  have hN : ∀ y : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ y) y :=
    fun y ↦ (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hf : ∀ i, (fun y ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (‖y‖ ^ 2)) y
      (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] fun y ↦ φ' (‖y‖ ^ 2) * (2 * y i) := by
    intro i
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x :=
      (continuous_norm.pow 2).continuousAt
    filter_upwards [hc.eventually h1] with y hy
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (‖y‖ ^ 2))
        (φ' (‖y‖ ^ 2) • (2 • innerSL ℝ y)) y := hy.comp_hasFDerivAt y (hN y)
    rw [h.fderiv]
    simp [EuclideanSpace.inner_single_right]
  have hs : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (‖y‖ ^ 2)) y
      (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
        2 * φ' (‖x‖ ^ 2) + 4 * c * x i ^ 2 := by
    intro i
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * y i)
        ((2 : ℝ) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.const_mul 2
    have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ' (‖y‖ ^ 2))
        (c • (2 • innerSL ℝ x)) x := h2.comp_hasFDerivAt x (hN x)
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ' (‖y‖ ^ 2) * (2 * y i))
        (φ' (‖x‖ ^ 2) • ((2 : ℝ) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) +
          (2 * x i) • (c • (2 • innerSL ℝ x))) x := hq.mul hp
    rw [(hf i).fderiv_eq, hd.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring
  have h : diffusionOperator (fun _ ↦ 0) (fun _ i j ↦ if i = j then (1 : ℝ) else 0)
      (fun y ↦ φ (‖y‖ ^ 2)) x =
        (∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (‖y‖ ^ 2)) y
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) / 2 := by
    unfold diffusionOperator
    simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ite_mul, Finset.sum_ite_eq]
  rw [h, Finset.sum_congr rfl fun i _ ↦ hs i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  ring

/-! ### The exit from a ball -/

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a : EuclideanSpace ℝ (Fin n)}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

/-- The finite value of a time `T ≤ ∞` that is the number `t`. -/
private lemma untopA_eq_of_coe_eq {T : WithTop ℝ≥0} {t : ℝ≥0} (h : (t : WithTop ℝ≥0) = T) :
    T.untopA = t := by
  rw [← h]
  exact WithTop.untopD_coe _ t

/-- The expectation of a random time, as a real integral of its finite values. -/
private lemma integral_untopA_eq_toReal {τ : Ω → WithTop ℝ≥0} (hτm : AEMeasurable τ P)
    (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P ≠ ∞) :
    ∫ ω, ((τ ω).untopA : ℝ) ∂P = (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  have hm : AEMeasurable (fun ω ↦ (τ ω : ℝ≥0∞)) P := hτm
  have hlt := ae_lt_top' hm hτi
  rw [← integral_toReal hm hlt]
  refine integral_congr_ae (hlt.mono fun ω hω ↦ ?_)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω.ne
  have h : ENNReal.toReal (τ ω) = t := by rw [← ht]; rfl
  simp only [untopA_eq_of_coe_eq ht, h]

/-- **Dynkin's formula for `|x|²`**: if a Brownian motion `X` started at `a` stays in a closed ball
up to the random time `τ`, and `E[τ] < ∞`, then `E[|X_τ|²] = |a|² + n E[τ]`. -/
private lemma integral_norm_sq_comp_eq
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) {R : ℝ}
    {τ : Ω → WithTop ℝ≥0}
    (hτ : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] ({ω | τ ω < t} : Set Ω))
    (hτm : AEMeasurable τ P) (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞)
    (hmem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ Metric.closedBall 0 R) :
    ∫ ω, ‖X (τ ω).untopA ω‖ ^ 2 ∂P = ‖a‖ ^ 2 + n * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  have h := integral_comp_stoppedValue_eq_of_forall_mem hX (isCompact_closedBall 0 R) isOpen_univ
    (Set.subset_univ _) (f := fun y ↦ ‖y‖ ^ 2) (contDiff_norm_sq ℝ).contDiffOn hτ hτi hmem
  have hL : ∀ x : EuclideanSpace ℝ (Fin n), diffusionOperator (fun _ ↦ 0)
      (fun _ i j ↦ if i = j then (1 : ℝ) else 0) (fun y ↦ ‖y‖ ^ 2) x = n := fun x ↦ by
    have := diffusionOperator_radial (φ := fun s ↦ s) (φ' := fun _ ↦ 1) (c := 0) (x := x)
      (Eventually.of_forall fun s ↦ hasDerivAt_id' s) (hasDerivAt_const _ _)
    simpa using this
  have hT : ∀ T : ℝ≥0, ∫ _, (n : ℝ) ∂(timeVolume 0 T) = n * T := fun T ↦ by
    rw [integral_const, measureReal_def, timeVolume_univ]
    simp [mul_comm]
  simp only [hL, hT, integral_const_mul] at h
  rw [integral_untopA_eq_toReal hτm hτi.ne] at h
  exact h

/-- Up to its first exit time from a ball, a Brownian motion started in the ball is in the closed
ball. -/
private lemma ae_mem_closedBall_of_le
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) {R : ℝ}
    (ha : ‖a‖ < R) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ firstExitTime (Metric.ball 0 R) 0 (fun t ↦ X t ω) →
      X s ω ∈ Metric.closedBall 0 R := by
  filter_upwards [hX.ae_continuous, hX.ae_eq_initial] with ω hc h0 s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [h0, mem_closedBall_zero_iff]
    exact ha.le
  · exact Metric.closure_ball_subset_closedBall
      (mem_closure_of_le_firstExitTime hc (pos_iff_ne_zero.2 hs0) hs)

/-- The expected exit time from a ball is at most `(R² - |a|²) / n`: Dynkin's formula at the time
`min(k, τ)`, and `k → ∞`. -/
private lemma lintegral_firstExitTime_ball_le (hn : 0 < n)
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) {R : ℝ}
    (ha : ‖a‖ < R) :
    ∫⁻ ω, (firstExitTime (Metric.ball 0 R) 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((R ^ 2 - ‖a‖ ^ 2) / n) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ t, Measurable (X t) := fun t ↦ hX.measurable.comp measurable_prodMk_left
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hR2 : 0 ≤ (R ^ 2 - ‖a‖ ^ 2) / n :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg a) ha.le 2)) hn'.le
  set τ : Ω → WithTop ℝ≥0 := fun ω ↦ firstExitTime (Metric.ball 0 R) 0 fun t ↦ X t ω
  have hτm : AEMeasurable (fun ω ↦ (τ ω : ℝ≥0∞)) P :=
    aemeasurable_firstExitTime hXm hX.ae_continuous measurableSet_ball 0
  have hmem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ Metric.closedBall 0 R :=
    ae_mem_closedBall_of_le hX ha
  have hk : ∀ k : ℕ, ∫⁻ ω, min (k : ℝ≥0∞) (τ ω) ∂P ≤ ENNReal.ofReal ((R ^ 2 - ‖a‖ ^ 2) / n) := by
    intro k
    set σ : Ω → WithTop ℝ≥0 := fun ω ↦ min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω) with hσdef
    have hσeq : ∫⁻ ω, min (k : ℝ≥0∞) (τ ω) ∂P = ∫⁻ ω, (σ ω : ℝ≥0∞) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      change min (k : ℝ≥0∞) (τ ω) = min ((k : ℝ≥0) : ℝ≥0∞) (τ ω)
      rw [ENNReal.coe_natCast]
    have hσm : AEMeasurable σ P :=
      (aemeasurable_const (b := ((k : ℝ≥0) : ℝ≥0∞))).min hτm
    have hσi : ∫⁻ ω, (σ ω : ℝ≥0∞) ∂P < ∞ := by
      refine (lintegral_mono (g := fun _ ↦ ((k : ℝ≥0) : ℝ≥0∞)) fun ω ↦ min_le_left _ _).trans_lt ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.coe_lt_top
    have hσ : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] ({ω | σ ω < t} : Set Ω) := by
      intro t
      rcases lt_or_ge (k : ℝ≥0) t with hkt | hkt
      · refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
        have : ({ω | σ ω < t} : Set Ω) = Set.univ :=
          Set.eq_univ_of_forall fun ω ↦ (min_le_left _ _).trans_lt (WithTop.coe_lt_coe.2 hkt)
        rw [this]
      · obtain ⟨C, hC, hCe⟩ := exists_measurableSet_ae_eq_firstExitTime_lt hX.adapted
          hX.ae_continuous (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := R)) 0 t
        refine ⟨C, hC, ?_⟩
        have : ({ω | σ ω < t} : Set Ω) = {ω | τ ω < t} := by
          ext ω
          simp only [Set.mem_ofPred_eq, hσdef, min_lt_iff]
          exact or_iff_right fun h ↦ hkt.not_gt (WithTop.coe_lt_coe.1 h)
        rw [this]
        exact hCe
    have hσt : ∀ ω, σ ω ≠ ⊤ := fun ω ↦
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    have hD := integral_norm_sq_comp_eq hX hσ hσm hσi
      (hmem.mono fun ω hω s hs ↦ hω s (hs.trans (min_le_right _ _)))
    have hle : ∫ ω, ‖X (σ ω).untopA ω‖ ^ 2 ∂P ≤ R ^ 2 := by
      have h : ∫ ω, ‖X (σ ω).untopA ω‖ ^ 2 ∂P ≤ ∫ _, R ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _) ?_
        filter_upwards [hmem] with ω hω
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hσt ω)
        have h : X t ω ∈ Metric.closedBall 0 R := hω t (ht.le.trans (min_le_right _ _))
        simp only [untopA_eq_of_coe_eq ht]
        exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 h) 2
      simpa using h
    rw [hσeq, ENNReal.le_ofReal_iff_toReal_le hσi.ne hR2, le_div_iff₀ hn']
    linarith
  have hsup : ∀ x : ℝ≥0∞, ⨆ k : ℕ, min (k : ℝ≥0∞) x = x := fun x ↦ by
    have h := iSup_inf_eq (fun k : ℕ ↦ (k : ℝ≥0∞)) x
    rw [ENNReal.iSup_natCast, top_inf_eq] at h
    exact h.symm
  calc ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P = ∫⁻ ω, ⨆ k : ℕ, min (k : ℝ≥0∞) (τ ω) ∂P :=
        lintegral_congr fun ω ↦ (hsup _).symm
    _ = ⨆ k : ℕ, ∫⁻ ω, min (k : ℝ≥0∞) (τ ω) ∂P :=
        lintegral_iSup' (fun k ↦ aemeasurable_const.min hτm)
          (ae_of_all _ fun ω i j hij ↦ min_le_min_right _ (Nat.cast_le.2 hij))
    _ ≤ _ := iSup_le hk

/-- A Brownian motion started in a ball leaves it almost surely. -/
private lemma ae_firstExitTime_ball_ne_top (hn : 0 < n)
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) {R : ℝ}
    (ha : ‖a‖ < R) : ∀ᵐ ω ∂P, firstExitTime (Metric.ball 0 R) 0 (fun t ↦ X t ω) ≠ ⊤ := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ t, Measurable (X t) := fun t ↦ hX.measurable.comp measurable_prodMk_left
  have hm : AEMeasurable
      (fun ω ↦ (firstExitTime (Metric.ball 0 R) 0 (fun t ↦ X t ω) : ℝ≥0∞)) P :=
    aemeasurable_firstExitTime hXm hX.ae_continuous measurableSet_ball 0
  exact (ae_lt_top' hm ((lintegral_firstExitTime_ball_le hn hX ha).trans_lt
    ENNReal.ofReal_lt_top).ne).mono fun ω hω ↦ hω.ne

/-- The expected exit time of a Brownian motion from a ball is `(R² - |a|²) / n`: Dynkin's formula
at the exit time, where `|X_τ| = R`. -/
private lemma lintegral_firstExitTime_ball_eq (hn : 0 < n)
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) {R : ℝ}
    (ha : ‖a‖ < R) :
    ∫⁻ ω, (firstExitTime (Metric.ball 0 R) 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal ((R ^ 2 - ‖a‖ ^ 2) / n) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ t, Measurable (X t) := fun t ↦ hX.measurable.comp measurable_prodMk_left
  have hR : 0 < R := (norm_nonneg a).trans_lt ha
  have hlt := (lintegral_firstExitTime_ball_le hn hX ha).trans_lt ENNReal.ofReal_lt_top
  have hD := integral_norm_sq_comp_eq hX
    (exists_measurableSet_ae_eq_firstExitTime_lt hX.adapted hX.ae_continuous measurableSet_ball 0)
    (aemeasurable_firstExitTime hXm hX.ae_continuous measurableSet_ball 0) hlt
    (ae_mem_closedBall_of_le hX ha)
  have hsph : ∀ᵐ ω ∂P,
      ‖X (firstExitTime (Metric.ball 0 R) 0 fun t ↦ X t ω).untopA ω‖ ^ 2 = R ^ 2 := by
    filter_upwards [hX.ae_continuous, hX.ae_eq_initial, ae_firstExitTime_ball_ne_top hn hX ha]
      with ω hc h0 ht
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ht
    have h := mem_frontier_of_firstExitTime_eq hc
      (by rw [h0]; exact mem_ball_zero_iff.2 ha) ht.symm
    rw [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at h
    rw [untopA_eq_of_coe_eq ht, h]
  rw [integral_congr_ae hsph, integral_const, probReal_univ, one_smul] at hD
  rw [← ENNReal.ofReal_toReal hlt.ne]
  congr 1
  rw [eq_div_iff (Nat.cast_ne_zero.2 hn.ne')]
  linarith

/-! ### The exit from an annulus -/

/-- Up to its first exit from the annulus `{r < |x| < ρ}`, a continuous path that starts in it is in
the closed annulus. -/
private lemma norm_mem_Icc_of_le_firstExitTime {w : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hw : Continuous w) {r ρ : ℝ} (h0 : ‖w 0‖ ∈ Set.Ioo r ρ) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 w) :
    ‖w s‖ ∈ Set.Icc r ρ := by
  rcases eq_or_ne s 0 with rfl | hs0
  · exact Set.Ioo_subset_Icc_self h0
  · exact closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_norm)
      (mem_closure_of_le_firstExitTime hw (pos_iff_ne_zero.2 hs0) hs)

/-- A continuous path that starts in the annulus `{r < |x| < ρ}` leaves it at a point with `|x| = r`
or `|x| = ρ`. -/
private lemma norm_eq_or_eq_of_firstExitTime_eq {w : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hw : Continuous w) {r ρ : ℝ} (h0 : ‖w 0‖ ∈ Set.Ioo r ρ) {t : ℝ≥0}
    (ht : firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 w = t) : ‖w t‖ = r ∨ ‖w t‖ = ρ := by
  have h1 := norm_mem_Icc_of_le_firstExitTime hw h0 ht.ge
  have h2 := mem_frontier_of_firstExitTime_eq hw h0 ht
  rw [(isOpen_Ioo.preimage continuous_norm).frontier_eq] at h2
  by_contra h
  rw [not_or] at h
  exact h2.2 ⟨lt_of_le_of_ne h1.1 (Ne.symm h.1), lt_of_le_of_ne h1.2 h.2⟩

/-- If a continuous path started at a point with `|x| > r` reaches the closed ball of radius `r`,
then for every large `ρ` it leaves the annulus `{r < |x| < ρ}` at a point with `|x| = r`, since it
is bounded up to the time at which it reaches that ball. -/
private lemma eventually_norm_comp_firstExitTime_eq {w : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hw : Continuous w) {r : ℝ} (hr : r < ‖w 0‖) (h : ∃ t > 0, ‖w t‖ ≤ r) :
    ∀ᶠ ρ in atTop, ‖w (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 w).untopA‖ = r := by
  obtain ⟨t, ht, hwt⟩ := h
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hw.continuousOn
  filter_upwards [eventually_gt_atTop (max M ‖w 0‖)] with ρ hρ
  have hle : firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 w ≤ t :=
    firstExitTime_le ht fun h ↦ hwt.not_gt h.1
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hut : u ≤ t := WithTop.coe_le_coe.1 (hu.le.trans hle)
  rw [untopA_eq_of_coe_eq hu]
  refine (norm_eq_or_eq_of_firstExitTime_eq hw ⟨hr, (le_max_right _ _).trans_lt hρ⟩
    hu.symm).resolve_right fun h ↦ ?_
  exact ((hM u ⟨zero_le, hut⟩).trans_lt ((le_max_left _ _).trans_lt hρ)).ne h

/-- The annulus `{r < |x| < ρ}` is in the ball of radius `ρ`. -/
private lemma norm_preimage_Ioo_subset_ball (r ρ : ℝ) :
    (norm ⁻¹' Set.Ioo r ρ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 ρ :=
  fun _ hx ↦ mem_ball_zero_iff.2 hx.2

/-- A Brownian motion started in an annulus leaves it after a time with finite expectation. -/
private lemma lintegral_firstExitTime_annulus_lt_top (hn : 0 < n)
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) (r : ℝ)
    {ρ : ℝ} (ha : ‖a‖ < ρ) :
    ∫⁻ ω, (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞ :=
  (lintegral_mono fun ω ↦ firstExitTime_mono (norm_preimage_Ioo_subset_ball r ρ) 0
    fun t ↦ X t ω).trans_lt
      ((lintegral_firstExitTime_ball_le hn hX ha).trans_lt ENNReal.ofReal_lt_top)

/-- A Brownian motion started in an annulus leaves it almost surely. -/
private lemma ae_firstExitTime_annulus_ne_top (hn : 0 < n)
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) (r : ℝ)
    {ρ : ℝ} (ha : ‖a‖ < ρ) :
    ∀ᵐ ω ∂P, firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 (fun t ↦ X t ω) ≠ ⊤ :=
  (ae_firstExitTime_ball_ne_top hn hX ha).mono fun ω hω ↦ ne_top_of_le_ne_top hω
    (firstExitTime_mono (norm_preimage_Ioo_subset_ball r ρ) 0 fun t ↦ X t ω)

/-- **Dynkin's formula for a radial harmonic function** (Øksendal, (7.4.3)): let `φ(|x|²)` be
harmonic away from the origin, that is `n φ'(s) + 2 s φ''(s) = 0` for `s > 0`. If `p` is the
probability that a Brownian motion started at `a` leaves the annulus `{r < |x| < ρ}` at a point with
`|x| = r`, then `φ(|a|²) = p φ(r²) + (1 - p) φ(ρ²)`. -/
private lemma comp_norm_sq_eq_of_annulus (hn : 0 < n)
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (h1 : ∀ s, 0 < s → HasDerivAt φ (φ' s) s) (h2 : ∀ s, 0 < s → HasDerivAt φ' (φ'' s) s)
    (h3 : ∀ s, 0 < s → n * φ' s + 2 * s * φ'' s = 0) {r ρ : ℝ} (hr : 0 < r) (hra : r < ‖a‖)
    (haρ : ‖a‖ < ρ) :
    φ (‖a‖ ^ 2) = φ (ρ ^ 2) + (φ (r ^ 2) - φ (ρ ^ 2)) *
      P.real {ω | ‖X (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 fun t ↦ X t ω).untopA ω‖ = r} := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ t, Measurable (X t) := fun t ↦ hX.measurable.comp measurable_prodMk_left
  have hG : MeasurableSet (norm ⁻¹' Set.Ioo r ρ : Set (EuclideanSpace ℝ (Fin n))) :=
    (isOpen_Ioo.preimage continuous_norm).measurableSet
  have hK : IsCompact (norm ⁻¹' Set.Icc r ρ : Set (EuclideanSpace ℝ (Fin n))) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm)
      ((Metric.isBounded_closedBall (x := 0) (r := ρ)).subset
        fun _ hx ↦ mem_closedBall_zero_iff.2 hx.2)
  have hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) →
      0 < ‖x‖ ^ 2 := fun x hx ↦ pow_pos (norm_pos_iff.2 hx) 2
  have hKU : (norm ⁻¹' Set.Icc r ρ : Set (EuclideanSpace ℝ (Fin n))) ⊆ {0}ᶜ := fun x hx ↦
    norm_pos_iff.1 (hr.trans_le hx.1)
  have hf : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (‖y‖ ^ 2)) {0}ᶜ :=
    hφ.comp (contDiff_norm_sq ℝ).contDiffOn fun x hx ↦ hpos x hx
  have hmem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (s : WithTop ℝ≥0) ≤ firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 (fun t ↦ X t ω) →
        X s ω ∈ (norm ⁻¹' Set.Icc r ρ : Set (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hX.ae_continuous, hX.ae_eq_initial] with ω hc h0 s hs
    exact norm_mem_Icc_of_le_firstExitTime hc (by rw [h0]; exact ⟨hra, haρ⟩) hs
  have hD := integral_comp_stoppedValue_eq_of_forall_mem hX hK isOpen_compl_singleton hKU hf
    (exists_measurableSet_ae_eq_firstExitTime_lt hX.adapted hX.ae_continuous hG 0)
    (lintegral_firstExitTime_annulus_lt_top hn hX r haρ) hmem
  -- the operator vanishes along the path, up to the exit time
  have hL : ∫ ω, ∫ s, diffusionOperator (fun _ ↦ 0) (fun _ i j ↦ if i = j then (1 : ℝ) else 0)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (‖y‖ ^ 2)) (X s ω)
        ∂(timeVolume 0 (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 fun t ↦ X t ω).untopA) ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hmem, ae_firstExitTime_annulus_ne_top hn hX r haρ] with ω hω ht
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ht
    rw [untopA_eq_of_coe_eq ht]
    refine integral_eq_zero_of_ae ?_
    have hIcc : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
    filter_upwards [hIcc] with s hs
    have hp := hpos _ (hKU (hω s ((WithTop.coe_le_coe.2 hs.2).trans ht.le)))
    rw [diffusionOperator_radial ((eventually_gt_nhds hp).mono h1) (h2 _ hp), h3 _ hp]
    rfl
  -- the two values of `φ(|x|²)` at the place of exit
  have hA : NullMeasurableSet
      {ω | ‖X (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 fun t ↦ X t ω).untopA ω‖ = r} P :=
    (aemeasurable_comp_firstExitTime hXm hX.ae_continuous hG 0).norm.nullMeasurableSet_preimage
      (measurableSet_singleton r)
  have hsplit : (fun ω ↦
      φ (‖X (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 fun t ↦ X t ω).untopA ω‖ ^ 2)) =ᵐ[P]
        fun ω ↦ φ (ρ ^ 2) + Set.indicator
          {ω | ‖X (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 fun t ↦ X t ω).untopA ω‖ = r}
          (fun _ ↦ φ (r ^ 2) - φ (ρ ^ 2)) ω := by
    filter_upwards [hX.ae_continuous, hX.ae_eq_initial,
      ae_firstExitTime_annulus_ne_top hn hX r haρ] with ω hc h0 ht
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ht
    by_cases hω : ‖X (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 fun t ↦ X t ω).untopA ω‖ = r
    · rw [Set.indicator_of_mem (by exact hω), hω]
      ring
    · rw [Set.indicator_of_notMem (by exact hω), add_zero]
      have h := norm_eq_or_eq_of_firstExitTime_eq hc (by rw [h0]; exact ⟨hra, haρ⟩) ht.symm
      rw [untopA_eq_of_coe_eq ht] at hω ⊢
      rw [h.resolve_left hω]
  have hI : ∫ ω, φ (‖X (firstExitTime (norm ⁻¹' Set.Ioo r ρ) 0 fun t ↦ X t ω).untopA ω‖ ^ 2) ∂P =
      φ (‖a‖ ^ 2) := by
    rw [hL, add_zero] at hD
    exact hD
  rw [← hI, integral_congr_ae hsplit, integral_add (integrable_const _)
    ((integrable_const _).indicator₀ hA), integral_const, integral_indicator₀ hA,
    setIntegral_const, probReal_univ, one_smul, smul_eq_mul, mul_comm]

/-- **The outer radius tends to infinity**: the probability that a Brownian motion started at `a`,
`|a| > r`, leaves the annulus `{r < |x| < ρ}` at a point with `|x| = r` tends to the probability
that it reaches the closed ball of radius `r`. -/
private lemma tendsto_measureReal_annulus (hn : 0 < n)
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) {r : ℝ}
    (hr : r < ‖a‖) :
    Tendsto (fun k : ℕ ↦ P.real {ω | ‖X (firstExitTime (norm ⁻¹' Set.Ioo r (‖a‖ + 1 + k)) 0
      fun t ↦ X t ω).untopA ω‖ = r}) atTop (𝓝 (P.real {ω | ∃ t > 0, ‖X t ω‖ ≤ r})) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  set A : ℕ → Set Ω := fun k ↦ {ω | ‖X (firstExitTime (norm ⁻¹' Set.Ioo r (‖a‖ + 1 + k)) 0
    fun t ↦ X t ω).untopA ω‖ = r}
  set H : Set Ω := {ω | ∃ t > 0, ‖X t ω‖ ≤ r}
  have hρ : ∀ k : ℕ, ‖a‖ < ‖a‖ + 1 + k := fun k ↦ by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hAH : ∀ k, P (A k) ≤ P H := by
    intro k
    refine measure_mono_ae ?_
    filter_upwards [hX.ae_eq_initial, ae_firstExitTime_annulus_ne_top hn hX r (hρ k)]
      with ω h0 ht hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ht
    have hω' : ‖X (firstExitTime (norm ⁻¹' Set.Ioo r (‖a‖ + 1 + k)) 0
      fun t ↦ X t ω).untopA ω‖ = r := hω
    rw [untopA_eq_of_coe_eq ht] at hω'
    refine ⟨t, pos_iff_ne_zero.2 ?_, hω'.le⟩
    rintro rfl
    rw [h0] at hω'
    exact hr.ne' hω'
  have hHA : P H ≤ P (⋃ m, ⋂ k ≥ m, A k) := by
    refine measure_mono_ae ?_
    filter_upwards [hX.ae_continuous, hX.ae_eq_initial] with ω hc h0 hω
    have hev := eventually_norm_comp_firstExitTime_eq hc (by rw [h0]; exact hr) hω
    have ht : Tendsto (fun k : ℕ ↦ ‖a‖ + 1 + (k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually hev)
    exact Set.mem_iUnion.2 ⟨m, Set.mem_iInter₂.2 fun k hk ↦ hm k hk⟩
  have hmono : Monotone fun m ↦ ⋂ k ≥ m, A k := fun m m' hmm' ↦
    Set.subset_iInter₂ fun k hk ↦ Set.iInter₂_subset k (hmm'.trans hk)
  have hBA : ∀ m, P (⋂ k ≥ m, A k) ≤ P (A m) := fun m ↦
    measure_mono (Set.iInter₂_subset m le_rfl)
  have hlim : Tendsto (fun m ↦ P (⋂ k ≥ m, A k)) atTop (𝓝 (P (⋃ m, ⋂ k ≥ m, A k))) :=
    tendsto_measure_iUnion_atTop hmono
  have heq : P (⋃ m, ⋂ k ≥ m, A k) = P H :=
    le_antisymm (le_of_tendsto' hlim fun m ↦ (hBA m).trans (hAH m)) hHA
  rw [heq] at hlim
  exact (ENNReal.tendsto_toReal (measure_ne_top P H)).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hBA hAH)

/-- The event that a Brownian motion reaches a closed ball at a positive time is measurable, up to a
null set. -/
private lemma nullMeasurableSet_exists_norm_le
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) (r : ℝ) :
    NullMeasurableSet {ω | ∃ t > 0, ‖X t ω‖ ≤ r} P := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ t, Measurable (X t) := fun t ↦ hX.measurable.comp measurable_prodMk_left
  have h := (aemeasurable_firstExitTime hXm hX.ae_continuous
    (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := r)).measurableSet.compl
      0).nullMeasurableSet_preimage (measurableSet_singleton ⊤).compl
  convert h using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
  rw [← ne_eq, firstExitTime_ne_top_iff]
  simp only [Set.mem_compl_iff, not_not, mem_closedBall_zero_iff, gt_iff_lt]

/-- A planar Brownian motion started at `a`, `|a| > r > 0`, reaches the closed ball of radius `r`
with probability `1` (Øksendal, (7.4.4)): in (7.4.3) with `φ = log`, `1 - p → 0` as `ρ → ∞`. -/
private lemma measureReal_exists_norm_le_eq_one {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    {a : EuclideanSpace ℝ (Fin 2)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) {r : ℝ}
    (hr : 0 < r) (hra : r < ‖a‖) : P.real {ω | ∃ t > 0, ‖X t ω‖ ≤ r} = 1 := by
  have ht := tendsto_measureReal_annulus two_pos hX hra
  set p : ℕ → ℝ := fun k ↦ P.real {ω | ‖X (firstExitTime (norm ⁻¹' Set.Ioo r (‖a‖ + 1 + k)) 0
    fun t ↦ X t ω).untopA ω‖ = r}
  have hlog : ∀ k : ℕ, Real.log (‖a‖ ^ 2) = Real.log ((‖a‖ + 1 + k) ^ 2) +
      (Real.log (r ^ 2) - Real.log ((‖a‖ + 1 + k) ^ 2)) * p k := fun k ↦ by
    refine comp_norm_sq_eq_of_annulus two_pos hX (φ' := fun s ↦ s⁻¹) (φ'' := fun s ↦ -(s ^ 2)⁻¹)
      (Real.contDiffOn_log.mono fun s hs ↦ (ne_of_gt hs : s ≠ 0))
      (fun s hs ↦ Real.hasDerivAt_log hs.ne') (fun s hs ↦ hasDerivAt_inv hs.ne')
      (fun s hs ↦ ?_) hr hra ?_
    · have := hs.ne'
      push_cast
      field_simp
      ring
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hρ : Tendsto (fun k : ℕ ↦ Real.log ((‖a‖ + 1 + k) ^ 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
  have h0 : Tendsto (fun k ↦ 1 - p k) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := Real.log (‖a‖ ^ 2))).sub
      (ht.const_mul (Real.log (r ^ 2)))).div_atTop hρ |>.congr' ?_
    filter_upwards [hρ.eventually_gt_atTop 0] with k hk
    rw [div_eq_iff hk.ne', hlog k]
    ring
  have h1 := tendsto_nhds_unique (tendsto_const_nhds.sub ht) h0
  linarith

/-- For `n > 2`, a Brownian motion started at `a`, `|a| > r > 0`, reaches the closed ball of radius
`r` with probability `(|a| / r)^(2 - n)`: in (7.4.3) with `φ(s) = s^((2 - n) / 2)`,
`φ(ρ²) = ρ^(2 - n) → 0` as `ρ → ∞`. -/
private lemma measureReal_exists_norm_le_eq (hn : 2 < n)
    (hX : IsItoDiffusion X (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 a B ℱ P) {r : ℝ}
    (hr : 0 < r) (hra : r < ‖a‖) :
    P.real {ω | ∃ t > 0, ‖X t ω‖ ≤ r} = (‖a‖ / r) ^ (2 - (n : ℤ)) := by
  have ht := tendsto_measureReal_annulus (two_pos.trans hn) hX hra
  set p : ℕ → ℝ := fun k ↦ P.real {ω | ‖X (firstExitTime (norm ⁻¹' Set.Ioo r (‖a‖ + 1 + k)) 0
    fun t ↦ X t ω).untopA ω‖ = r}
  set q : ℝ := (2 - n) / 2 with hq
  have hn2 : (2 : ℝ) < n := by exact_mod_cast hn
  have hpow : ∀ s : ℝ, 0 < s → (s ^ 2) ^ q = s ^ (2 - (n : ℤ)) := fun s hs ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_intCast]
    congr 1
    push_cast
    rw [hq]
    ring
  have hφ : ∀ k : ℕ, (‖a‖ ^ 2) ^ q = ((‖a‖ + 1 + k) ^ 2) ^ q +
      ((r ^ 2) ^ q - ((‖a‖ + 1 + k) ^ 2) ^ q) * p k := fun k ↦ by
    refine comp_norm_sq_eq_of_annulus (two_pos.trans hn) hX (φ := fun s ↦ s ^ q)
      (φ' := fun s ↦ q * s ^ (q - 1)) (φ'' := fun s ↦ q * ((q - 1) * s ^ (q - 1 - 1)))
      (fun s hs ↦ (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hs)).contDiffWithinAt)
      (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
      (fun s hs ↦ (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul q)
      (fun s hs ↦ ?_) hr hra ?_
    · have h : s * s ^ (q - 1 - 1) = s ^ (q - 1) := by
        rw [Real.rpow_sub_one hs.ne' (q - 1)]
        field_simp
      have h' : 2 * s * (q * ((q - 1) * s ^ (q - 1 - 1))) = 2 * q * (q - 1) * s ^ (q - 1) := by
        rw [← h]
        ring
      rw [h', hq]
      ring
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hρ : Tendsto (fun k : ℕ ↦ ((‖a‖ + 1 + k) ^ 2) ^ q) atTop (𝓝 0) := by
    have h : q = -((n - 2) / 2) := by rw [hq]; ring
    rw [h]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
  have hlim := hρ.add ((tendsto_const_nhds (x := (r ^ 2) ^ q)).sub hρ |>.mul ht)
  have h1 := tendsto_nhds_unique (tendsto_const_nhds (x := (‖a‖ ^ 2) ^ q))
    (hlim.congr fun k ↦ (hφ k).symm)
  rw [zero_add, sub_zero, hpow r hr, hpow _ (hr.trans hra)] at h1
  rw [div_zpow, h1, mul_div_cancel_left₀ _ (zpow_pos hr _).ne']

end

/-- **Brownian motion leaves every ball** (Øksendal, Example 7.4.2): for `n ≥ 1` and `|a| < R`, the
first exit time `τ_K = inf {t > 0 ; a + B_t ∉ K}` of the Brownian motion started at `a` from the
ball `K = {x ; |x| < R}` of `ℝⁿ` is finite almost surely. -/
theorem ae_firstExitTime_ball_add_brownian_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 0 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (ha : ‖a‖ < R) :
    ∀ᵐ ω ∂P, firstExitTime (Metric.ball 0 R) 0 (fun t ↦ a + B t ω) ≠ ⊤ :=
  ae_firstExitTime_ball_ne_top hn (isItoDiffusion_add_brownian hB hBm hBc a) ha

/-- **The expected exit time of Brownian motion from a ball** (Øksendal, (7.4.2)): for `n ≥ 1` and
`|a| < R`, the first exit time `τ_K` of the Brownian motion started at `a` from the ball
`K = {x ; |x| < R}` of `ℝⁿ` satisfies `E[τ_K] = (R² - |a|²) / n`. -/
theorem lintegral_firstExitTime_ball_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 0 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (ha : ‖a‖ < R) :
    ∫⁻ ω, (firstExitTime (Metric.ball 0 R) 0 (fun t ↦ a + B t ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal ((R ^ 2 - ‖a‖ ^ 2) / n) :=
  lintegral_firstExitTime_ball_eq hn (isItoDiffusion_add_brownian hB hBm hBc a) ha

/-- **Brownian motion is recurrent in the plane** (Øksendal, (7.4.5)): for `|a| > R > 0`, the
Brownian motion in `ℝ²` started at `a` hits the ball `K = {x ; |x| < R}` almost surely. -/
theorem ae_exists_add_brownian_mem_ball {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    (ha : R < ‖a‖) : ∀ᵐ ω ∂P, ∃ t > 0, a + B t ω ∈ Metric.ball 0 R := by
  have hX := isItoDiffusion_add_brownian hB hBm hBc a
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have h1 := measureReal_exists_norm_le_eq_one hX (half_pos hR) ((half_lt_self hR).trans ha)
  have h2 : P {ω | ∃ t > 0, ‖a + B t ω‖ ≤ R / 2} = 1 := by
    rw [← ofReal_measureReal, h1, ENNReal.ofReal_one]
  filter_upwards [(mem_ae_iff_prob_eq_one₀ (nullMeasurableSet_exists_norm_le hX _)).2 h2]
    with ω ⟨t, ht, h⟩
  exact ⟨t, ht, mem_ball_zero_iff.2 (h.trans_lt (half_lt_self hR))⟩

/-- **Brownian motion is transient in `ℝⁿ`, `n > 2`** (Øksendal, Example 7.4.2): for `|a| > R > 0`,
the Brownian motion in `ℝⁿ` started at `a` hits the ball `K = {x ; |x| < R}` with probability
`(|a| / R)^(2 - n)`, which is less than `1`. -/
theorem measure_exists_add_brownian_mem_ball {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 2 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (ha : R < ‖a‖) :
    P {ω | ∃ t > 0, a + B t ω ∈ Metric.ball 0 R} =
      ENNReal.ofReal ((‖a‖ / R) ^ (2 - (n : ℤ))) := by
  have hX := isItoDiffusion_add_brownian hB hBm hBc a
  have := hB.iIndepFun_coord.isProbabilityMeasure
  rw [← ofReal_measureReal]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [← measureReal_exists_norm_le_eq hn hX hR ha]
    exact measureReal_mono fun ω ⟨t, ht, h⟩ ↦ ⟨t, ht, (mem_ball_zero_iff.1 h).le⟩
  · have hc : ContinuousAt (fun r : ℝ ↦ (‖a‖ / r) ^ (2 - (n : ℤ))) R :=
      (continuousAt_const.div continuousAt_id hR.ne').zpow₀ _
        (Or.inl (div_pos (hR.trans ha) hR).ne')
    refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio R))) ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    rw [← measureReal_exists_norm_le_eq hn hX hr.1 (hr.2.trans ha)]
    exact measureReal_mono fun ω ⟨t, ht, h⟩ ↦ ⟨t, ht, mem_ball_zero_iff.2 (h.trans_lt hr.2)⟩

end AnalysisBase.Stochastic
