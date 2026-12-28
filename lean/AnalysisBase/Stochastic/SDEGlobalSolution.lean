/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.ItoIntegralWCongr
import AnalysisBase.Stochastic.SDECoefficients
import AnalysisBase.Stochastic.SDEStability
import AnalysisBase.Stochastic.SDEUniqueness
import AnalysisBase.Stochastic.StochasticDifferentialEquation

/-! # Solutions of stochastic differential equations for all times

Groundwork for Øksendal, *Stochastic Differential Equations*, Definition 7.1.1, where Itô diffusions
live on `[s, ∞)`: Theorem 5.2.1 gives solutions on bounded intervals `[0, T]`.

For each `N ∈ ℕ`, let `X^N` be a solution on `[0, N]`. If `N ≤ M`, then `X^M` is also a solution on
`[0, N]`, so `X^N = X^M` on `[0, N]` almost surely, by uniqueness, and almost surely for all the
countably many pairs `N ≤ M` at once. The solutions are glued to `X_t = X^{⌈t⌉}_t`, which is jointly
measurable and adapted since every `X^N` is. Almost surely, `X = X^N` on `[0, T]` for `N = ⌈T⌉`,
since `t ≤ ⌈t⌉ ≤ N` for `t ≤ T`.

So `X` solves the equation on `[0, T]`, because a jointly measurable, adapted process that agrees
with a solution on `[0, T]`, almost surely, is a solution on `[0, T]`: the continuity of the paths,
`E ∫_0^T |X_t|² dt < ∞` and the drift integrals depend only on the paths on `[0, T]`, for almost
every `ω`, and so do the Itô integrals (`itoIntegralW_congr_ae`).

## Main results

* `AnalysisBase.Stochastic.exists_forall_isSDESolution`: one process that solves the equation on
  `[0, T]` for every `T`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- A jointly measurable, adapted process that a.s. agrees with a solution on `[0, T]` is one. -/
private lemma IsSDESolution.congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {Z : Ω → EuclideanSpace ℝ (Fin n)}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsSDESolution X b σ Z B ℱ P T)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYX : ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω = X t ω) : IsSDESolution Y b σ Z B ℱ P T := by
  -- almost surely, the paths agree at almost every time of `[0, t]`, for `t ≤ T`
  have hae : ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeVolume 0 t), Y s ω = X s ω := fun t ht ↦ by
    filter_upwards [hYX] with ω hω
    filter_upwards [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t)] with s hs
    exact hω s (hs.2.trans ht)
  have hbi : ∀ i, Measurable (Function.uncurry fun s x ↦ b s x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hb
  have hσi : ∀ i j, Measurable (Function.uncurry fun s x ↦ σ s x i j) := fun i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)
  refine ⟨hYm, hYa, ?_, ?_, fun i ↦ measurable_uncurry_comp_process (hbi i) hYm,
    fun i ↦ adapted_comp_process (hbi i) hYa, fun i ↦ ?_,
    fun i j ↦ ⟨measurable_uncurry_comp_process (hσi i j) hYm,
      adapted_comp_process (hσi i j) hYa, ?_⟩, fun t ht i ↦ ?_⟩
  · filter_upwards [hX.ae_continuousOn, hYX] with ω hc hω
    exact hc.congr fun t ht ↦ hω t ht.2
  · refine (lintegral_congr_ae ?_).trans_lt hX.lintegral_sq_lt_top
    filter_upwards [hae T le_rfl] with ω hω
    exact lintegral_congr_ae (hω.mono fun s hs ↦ by simp only [hs])
  · filter_upwards [hX.ae_lintegral_drift_lt_top i, hae T le_rfl] with ω hω hωs
    exact (lintegral_congr_ae (hωs.mono fun s hs ↦ by simp only [hs])).trans_lt hω
  · filter_upwards [(hX.mem_itoClassW i j).2.2, hae T le_rfl] with ω hω hωs
    exact (lintegral_congr_ae (hωs.mono fun s hs ↦ by simp only [hs])).trans_lt hω
  · -- the Itô integrals are the same, as functions of `ω`
    have hI : ∀ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) =
        itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X s ω) i j) := fun j ↦
      itoIntegralW_congr_ae ((hae t ht).mono fun ω hω ↦ hω.mono fun s hs ↦ by simp only [hs])
    filter_upwards [hX.ae_eq t ht i, hYX, hae t ht] with ω hω hωt hωs
    have hdrift : ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) = ∫ s, b s (X s ω) i ∂(timeVolume 0 t) :=
      integral_congr_ae (hωs.mono fun s hs ↦ by simp only [hs])
    simp only [hI]
    rw [hωt t ht, hdrift, hω]

/-- **Existence for all times** (Øksendal, Theorem 5.2.1 and Definition 7.1.1): let `B` be an
`m`-dimensional Brownian motion for `ℱ`, jointly measurable with almost every path continuous, and
let `b` and `σ` be measurable, with linear growth (5.2.1) and Lipschitz (5.2.2) in `x` for `t ≤ T`,
with constants that may depend on `T`, for every `T`. For an `ℱ_0`-measurable `Z` with `E|Z|² < ∞`,
one process `X` solves `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`, `X_0 = Z`, on `[0, T]` for every
`T`. -/
theorem exists_forall_isSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hC : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x,
      ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ T : ℝ≥0, ∃ D : ℝ, ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : Measurable[ℱ 0] Z)
    (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), ∀ T, IsSDESolution X b σ Z B ℱ P T := by
  -- a solution on `[0, N]`, for each `N`
  choose C hC using hC
  choose D hD using hD
  choose Xs hXs using fun N : ℕ ↦
    exists_isSDESolution hB hBm hBc (T := N) hb hσ (hC N) (hD N) hZ hZ2
  -- for `N ≤ M`, the solutions on `[0, N]` and on `[0, M]` agree on `[0, N]`
  have hcons : ∀ᵐ ω ∂P, ∀ N M : ℕ, N ≤ M → ∀ t ≤ (N : ℝ≥0), Xs N t ω = Xs M t ω :=
    ae_all_iff.2 fun N ↦ ae_all_iff.2 fun M ↦ ae_all_iff.2 fun hNM ↦
      ae_eq_of_isSDESolution hB hb hσ (hC N) (hD N) (hXs N) ((hXs M).mono (Nat.cast_le.2 hNM))
  -- the glued process is the solution on `[0, N]` at the times of `(N - 1, N]`
  refine ⟨fun t ω ↦ Xs ⌈t⌉₊ t ω, fun T ↦ ((hXs ⌈T⌉₊).mono (Nat.le_ceil T)).congr hb hσ ?_
    (fun t ↦ (hXs ⌈t⌉₊).adapted t) ?_⟩
  · have hΦ : Measurable fun p : (ℝ≥0 × Ω) × ℕ ↦ Function.uncurry (Xs p.2) p.1 :=
      measurable_from_prod_countable_left fun N ↦ (hXs N).measurable
    exact hΦ.comp (measurable_id.prodMk (Nat.measurable_ceil.comp measurable_fst))
  · filter_upwards [hcons] with ω hω t ht
    exact hω ⌈t⌉₊ ⌈T⌉₊ (Nat.ceil_le_ceil ht) t (Nat.le_ceil t)

end AnalysisBase.Stochastic
