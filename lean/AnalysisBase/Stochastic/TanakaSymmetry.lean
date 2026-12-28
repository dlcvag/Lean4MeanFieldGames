/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FilteredBrownianMotionNeg
import AnalysisBase.Stochastic.GridSampleApprox
import AnalysisBase.Stochastic.GridSum
import AnalysisBase.Stochastic.GridSumLimit
import AnalysisBase.Stochastic.LawLimit
import AnalysisBase.Stochastic.ProcessLaw

/-! # The reflection symmetry of Tanaka's integrals

Groundwork for Øksendal, *Stochastic Differential Equations*, Example 5.3.2: Tanaka's equation
`dX_t = sign(X_t) dB_t` has no strong solution. Øksendal's sign is `sign(x) = 1` for `x ≥ 0` and
`sign(x) = -1` for `x < 0`, written out here since Mathlib's `Real.sign 0 = 0`.

For a real Brownian motion `X` for a filtration `ℱ`, the reflection `-X` is again a Brownian motion
for `ℱ` (`IsFilteredPreBrownianReal.neg`), so `X` and `-X` have the same law as random paths. The
Itô integrals `∫_0^s sign(X_r) dX_r` are, along one sequence of Doob's shifted grids, limits in
probability of grid sums (`tendstoInMeasure_gridSum_itoIntegralW`), and a grid sum is the same
measurable function of the path for `X` and for `-X`. Equality of laws passes to limits in
probability (`map_eq_map_of_tendstoInMeasure`), so the joint law of `X_t` and finitely many of the
integrals `∫_0^{s_i} sign(X) dX` is that of `-X_t` and the integrals `∫_0^{s_i} sign(-X) d(-X)`.

## Main results

* `AnalysisBase.Stochastic.map_prod_itoIntegralW_sign_eq_neg`: the joint law of `X_t` and the
  integrals `∫_0^{s_i} sign(X) dX` is that of `-X_t` and the integrals `∫_0^{s_i} sign(-X) d(-X)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The grid functional of a path `y`: its value at `t`, and the grid sums of `sign(y)` against
`y` on `[0, s_i]` along the grid of mesh `δ` and shift `θ`, truncated at the level `M`. -/
private noncomputable def signGrid {ι : Type*} (t : ℝ≥0) (s : ι → ℝ≥0) (M δ θ : ℝ)
    (y : ℝ≥0 → ℝ) : ℝ × (ι → ℝ) :=
  (y t, fun i ↦ gridSum 0 (s i) M δ θ (fun r ↦ if 0 ≤ y r then 1 else -1) y)

/-- Øksendal's sign, `1` on `[0, ∞)` and `-1` elsewhere, is measurable. -/
private lemma measurable_signOne : Measurable fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else -1 :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

/-- The grid functional is measurable on the path space, with the product σ-algebra. -/
private lemma measurable_signGrid {ι : Type*} (t : ℝ≥0) (s : ι → ℝ≥0) (M δ θ : ℝ) :
    Measurable (signGrid t s M δ θ) :=
  (measurable_pi_apply t).prodMk (Measurable.of_eval fun _ ↦
    measurable_gridSum _ _ _ _ _ (fun r ↦ measurable_signOne.comp (measurable_pi_apply r))
      fun r ↦ measurable_pi_apply r)

/-- Øksendal's sign has square norm `1`. -/
private lemma enorm_signOne_sq (x : ℝ) : ‖(if 0 ≤ x then (1 : ℝ) else -1)‖ₑ ^ 2 = 1 := by
  split_ifs <;> simp

/-- The sign of a process is square integrable on `[0, T] × Ω`, for a finite measure. -/
private lemma lintegral_signOne_sq_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) :
    ∫⁻ ω, ∫⁻ r, ‖(if 0 ≤ W r ω then (1 : ℝ) else -1)‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞ := by
  simp only [enorm_signOne_sq, lintegral_const, one_mul]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

/-- **One side.** For a real Brownian motion `W` for `ℱ`, along levels `M_N`, meshes `δ_N > 0` and
shifts `θ_N` for which the truncated grid samples of `sign(W)` approximate it on each `[0, s_i]`,
the grid functionals of the paths of `W` converge in probability to `W_t` and the Itô integrals
`∫_0^{s_i} sign(W) dW`. -/
private lemma tendstoInMeasure_signGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal W ℱ P) (hWm : Measurable (Function.uncurry W))
    (t : ℝ≥0) {ι : Type*} [Fintype ι] (s : ι → ℝ≥0) {M δ θ : ℕ → ℝ} (hδ : ∀ N, 0 < δ N)
    (herr : ∀ i, Tendsto (fun N ↦ gridErr 0 (s i) (M N) (δ N) (θ N)
      (fun r ω ↦ if 0 ≤ W r ω then 1 else -1) P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun N ↦ signGrid t s (M N) (δ N) (θ N) ∘ fun ω r ↦ W r ω) atTop
      (fun ω ↦ (W t ω, fun i ↦ itoIntegralW W ℱ P 0 (s i)
        (fun r ω ↦ if 0 ≤ W r ω then 1 else -1) ω)) := by
  have hfm : Measurable (Function.uncurry fun r ω ↦ if 0 ≤ W r ω then (1 : ℝ) else -1) :=
    measurable_signOne.comp hWm
  have hfa : Adapted ℱ fun r ω ↦ if 0 ≤ W r ω then (1 : ℝ) else -1 :=
    fun r ↦ measurable_signOne.comp (hW.adapted r)
  have hI : TendstoInMeasure P (fun N ω (i : ι) ↦ gridSum 0 (s i) (M N) (δ N) (θ N)
      (fun r ↦ if 0 ≤ W r ω then (1 : ℝ) else -1) fun r ↦ W r ω) atTop
      (fun ω i ↦ itoIntegralW W ℱ P 0 (s i) (fun r ω ↦ if 0 ≤ W r ω then 1 else -1) ω) :=
    tendstoInMeasure_pi fun i ↦
      tendstoInMeasure_gridSum_itoIntegralW hW zero_le hfm hfa hδ (herr i)
  exact tendstoInMeasure_prodMk (tendstoInMeasure_const_self _) hI

/-- **The reflection symmetry of Tanaka's integrals** (groundwork for Øksendal, Example 5.3.2). For
a real Brownian motion `X` for `ℱ`, jointly measurable, a time `t` and finitely many times `s_i`,
the joint law of `X_t` and the Itô integrals `∫_0^{s_i} sign(X_r) dX_r` equals the joint law of
`-X_t` and the Itô integrals `∫_0^{s_i} sign(-X_r) d(-X_r)`, where `sign(x) = 1` for `x ≥ 0` and
`sign(x) = -1` for `x < 0`. -/
theorem map_prod_itoIntegralW_sign_eq_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hX : IsFilteredPreBrownianReal X ℱ P) (hXm : Measurable (Function.uncurry X))
    (t : ℝ≥0) {ι : Type*} [Finite ι] (s : ι → ℝ≥0) :
    P.map (fun ω ↦ (X t ω, fun i ↦ itoIntegralW X ℱ P 0 (s i)
        (fun r ω ↦ if 0 ≤ X r ω then 1 else -1) ω)) =
      P.map (fun ω ↦ (-X t ω, fun i ↦ itoIntegralW (fun r ω ↦ -X r ω) ℱ P 0 (s i)
        (fun r ω ↦ if 0 ≤ -X r ω then 1 else -1) ω)) := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  have := Fintype.ofFinite ι
  have hXn := hX.neg
  have hXnm : Measurable (Function.uncurry fun r ω ↦ -X r ω) := hXm.neg
  -- the paths of `X` and `-X` have the same law
  have hΓ : Measurable fun ω (r : ℝ≥0) ↦ X r ω :=
    Measurable.of_eval fun _ ↦ hXm.of_uncurry_left
  have hΓ' : Measurable fun ω (r : ℝ≥0) ↦ -X r ω :=
    Measurable.of_eval fun _ ↦ hXnm.of_uncurry_left
  have hlaw : P.map (fun ω (r : ℝ≥0) ↦ X r ω) = P.map (fun ω (r : ℝ≥0) ↦ -X r ω) :=
    map_eq_map_of_forall_finset hΓ hΓ' fun I ↦
      (hX.hasLaw I).map_eq.trans (hXn.hasLaw I).map_eq.symm
  -- one sequence of shifted grids for the signs of both processes
  obtain ⟨M, δ, θ, hδ, herr, herr'⟩ := exists_gridErr_tendsto_zero (P := P) (P' := P)
    (S := fun _ : ι ↦ 0) (T := s) (S' := fun _ : ι ↦ 0) (T' := s)
    (f := fun _ r ω ↦ if 0 ≤ X r ω then (1 : ℝ) else -1)
    (f' := fun _ r ω ↦ if 0 ≤ -X r ω then (1 : ℝ) else -1)
    (fun _ ↦ measurable_signOne.comp hXm) (fun _ ↦ measurable_signOne.comp hXnm)
    (fun i ↦ lintegral_signOne_sq_lt_top (s i) X)
    (fun i ↦ lintegral_signOne_sq_lt_top (s i) fun r ω ↦ -X r ω)
  -- the grid functionals of the paths have the same law, and converge in probability
  refine map_eq_map_of_tendstoInMeasure (tendstoInMeasure_signGrid hX hXm t s hδ herr)
    (tendstoInMeasure_signGrid hXn hXnm t s hδ herr')
    (fun N ↦ ((measurable_signGrid t s _ _ _).comp hΓ).aemeasurable)
    (fun N ↦ ((measurable_signGrid t s _ _ _).comp hΓ').aemeasurable) fun N ↦ ?_
  rw [← Measure.map_map (measurable_signGrid t s _ _ _) hΓ,
    ← Measure.map_map (measurable_signGrid t s _ _ _) hΓ', hlaw]

end AnalysisBase.Stochastic
