/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.ProcessLaw
import AnalysisBase.Stochastic.SDEConditioning
import AnalysisBase.Stochastic.SDEStability
import AnalysisBase.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.WeakUniqueness

/-! # The law of a solution of a stochastic differential equation, given its initial value

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 7.1.2 (the Markov property of
Itô diffusions). Let `Y^y` solve `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t` on `[0, T]` from the point
`y`, for each `y`, all on one probability space `(Ω', P')`, and let `V` solve the same equation,
with another Brownian motion on another space `(Ω, P)`, from an `ℱ_0`-measurable `ξ ∈ L²(P)`. Then
for times `h_1, …, h_k ≤ T` and a bounded continuous `F`, with
`u(y) = E'[F(Y^y_{h_1}, …, Y^y_{h_k})]`,

`∫_A F(V_{h_1}, …, V_{h_k}) dP = ∫_A u(ξ) dP` for every `A ∈ ℱ_0`:

given `ℱ_0`, the solution `V` has the law of a solution from the point `ξ`.

The book proves this by writing the solution as a measurable function `F(x, t, s, ω)` of the
starting point. Here no joint measurability in the starting point is needed:

* solutions from `Z_N → Z` in `L²` converge in probability at each time, by the stability estimate
  `lintegral_norm_sub_sq_le_of_isSDESolution`. So `u` is continuous;
* if `ξ` has finitely many values, then on the event `{ξ = y} ∈ ℱ_0` the process `V` is a solution
  from `y` under `P(· | ξ = y)`, and weak uniqueness (Lemma 5.3.1) gives its law;
* in general `ξ` is the limit in `L²` of `g_N(ξ)` with `g_N` simple, and both sides pass to the
  limit;
* for `A ∈ ℱ_0`, apply this under `P(· | A)`.

## Main results

* `AnalysisBase.Stochastic.tendstoInMeasure_of_isSDESolution_initial`: convergence of the initial
  values in `L²` gives convergence in probability of the solutions at each time.
* `AnalysisBase.Stochastic.tendsto_integral_comp_of_isSDESolution`: and convergence of the
  expectations of bounded continuous functions of the solution at finitely many times.
* `AnalysisBase.Stochastic.continuous_integral_comp_of_isSDESolution`: `u` is continuous.
* `AnalysisBase.Stochastic.integral_comp_eq_of_isSDESolution`: `E[F(V_h)] = E[u(ξ)]`.
* `AnalysisBase.Stochastic.setIntegral_comp_eq_of_isSDESolution`: the same over `A ∈ ℱ_0`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal BoundedContinuousFunction

namespace AnalysisBase.Stochastic

section Convergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}

/-- **Convergence of the initial values gives convergence of the solutions**: if `X^N` and `X` solve
`dX_t = b(t, X_t) dt + σ(t, X_t) dB_t` on `[0, T]` from `Z_N` and `Z`, and `E|Z_N - Z|² → 0`, then
`X^N_t → X_t` in probability for `t ≤ T`. -/
theorem tendstoInMeasure_of_isSDESolution_initial (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {Zs : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable Z) (hZs : ∀ N, Measurable (Zs N))
    (hlim : Tendsto (fun N ↦ ∫⁻ ω, ‖Zs N ω - Z ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Xs : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsSDESolution X b σ Z B ℱ P T) (hXs : ∀ N, IsSDESolution (Xs N) b σ (Zs N) B ℱ P T)
    {t : ℝ≥0} (ht : t ≤ T) : TendstoInMeasure P (fun N ↦ Xs N t) atTop (X t) := by
  -- `E|X^N_t - X_t|² → 0`
  have h0 : Tendsto (fun N ↦ ∫⁻ ω, ‖Xs N t ω - X t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have hK := ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (2 * Real.exp (4 * (1 + T) * D ^ 2 * T))) hlim
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hK
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun _ ↦ zero_le)
      fun N ↦ lintegral_norm_sub_sq_le_of_isSDESolution hB hb hσ hC hD (hZs N) hZ (hXs N) hX ht
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  have h : ∀ N, eLpNorm (Xs N t - X t) 2 P =
      (∫⁻ ω, ‖Xs N t ω - X t ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := fun N ↦ by
    have hm : AEStronglyMeasurable (Xs N t - X t) P :=
      ((hXs N).measurable.of_uncurry_left.sub
        hX.measurable.of_uncurry_left).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
      ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [Pi.sub_apply, ENNReal.rpow_two]
  refine Tendsto.congr (fun N ↦ (h N).symm) ?_
  have h2 := h0.ennrpow_const (1 / 2 : ℝ)
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h2

/-- **Convergence of the initial values gives convergence of the expectations**: in the setting of
`tendstoInMeasure_of_isSDESolution_initial`, `E[F(X^N_{h_1}, …, X^N_{h_k})]` tends to
`E[F(X_{h_1}, …, X_{h_k})]` for times `h_i ≤ T` and `F` bounded and continuous. -/
theorem tendsto_integral_comp_of_isSDESolution (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {Zs : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable Z) (hZs : ∀ N, Measurable (Zs N))
    (hlim : Tendsto (fun N ↦ ∫⁻ ω, ‖Zs N ω - Z ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Xs : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsSDESolution X b σ Z B ℱ P T) (hXs : ∀ N, IsSDESolution (Xs N) b σ (Zs N) B ℱ P T)
    {k : ℕ} {h : Fin k → ℝ≥0} (hh : ∀ i, h i ≤ T)
    (F : (Fin k → EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ ω, F (fun i ↦ Xs N (h i) ω) ∂P) atTop
      (𝓝 (∫ ω, F (fun i ↦ X (h i) ω) ∂P)) := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hm : TendstoInMeasure P (fun N ω i ↦ Xs N (h i) ω) atTop fun ω i ↦ X (h i) ω :=
    tendstoInMeasure_pi fun i ↦
      tendstoInMeasure_of_isSDESolution_initial hB hb hσ hC hD hZ hZs hlim hX hXs (hh i)
  have hmeas : ∀ N, AEMeasurable (fun ω i ↦ Xs N (h i) ω) P := fun N ↦
    (measurable_pi_iff.2 fun i ↦ (hXs N).measurable.of_uncurry_left).aemeasurable
  have hmeas' : AEMeasurable (fun ω i ↦ X (h i) ω) P :=
    (measurable_pi_iff.2 fun i ↦ hX.measurable.of_uncurry_left).aemeasurable
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeas hmeas').1
    (hm.tendstoInDistribution hmeas) F

/-- **The expectation is continuous in the starting point**: if `Y^y` solves
`dX_t = b(t, X_t) dt + σ(t, X_t) dB_t` on `[0, T]` from the point `y`, for each `y`, then
`y ↦ E[F(Y^y_{h_1}, …, Y^y_{h_k})]` is continuous for times `h_i ≤ T` and `F` bounded and
continuous. -/
theorem continuous_integral_comp_of_isSDESolution (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsSDESolution (Y y) b σ (fun _ ↦ y) B ℱ P T)
    {k : ℕ} {h : Fin k → ℝ≥0} (hh : ∀ i, h i ≤ T)
    (F : (Fin k → EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    Continuous fun y ↦ ∫ ω, F (fun i ↦ Y y (h i) ω) ∂P := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  refine continuous_iff_seqContinuous.2 fun ys y hys ↦ ?_
  refine tendsto_integral_comp_of_isSDESolution hB hb hσ hC hD measurable_const
    (fun _ ↦ measurable_const) ?_ (hY y) (fun N ↦ hY (ys N)) hh F
  simp only [lintegral_const, measure_univ, mul_one]
  have h1 : Tendsto (fun N ↦ ‖ys N - y‖ₑ) atTop (𝓝 0) := by
    simpa [edist_eq_enorm_sub] using tendsto_iff_edist_tendsto_0.1 hys
  simpa using ENNReal.Tendsto.pow (n := 2) h1

end Convergence

section Mixture

/-- The integral over an event is its probability times the expectation given the event. -/
private lemma setIntegral_eq_mul_integral_cond {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {A : Set Ω} (hPA : P A ≠ 0) (G : Ω → ℝ) :
    ∫ ω in A, G ω ∂P = P.real A * ∫ ω, G ω ∂(P[|A]) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def, mul_inv_cancel_left₀]
  exact ENNReal.toReal_ne_zero.2 ⟨hPA, measure_ne_top _ _⟩

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {n m : ℕ} {T : ℝ≥0}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}

/-- **Finitely many initial values**: if `V` solves the equation from an `ℱ_0`-measurable `Z` with
finitely many values, then `E[F(V_h)] = E[u(Z)]`, where `u(y) = E'[F(Y^y_h)]`. On `{Z = y} ∈ ℱ_0`
the process `V` is a solution from `y` under `P(· | Z = y)`, whose law weak uniqueness gives. -/
private lemma integral_comp_eq_of_finite_range (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable[ℱ 0] Z) (hZf : (Set.range Z).Finite)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hV : IsSDESolution V b σ Z B ℱ P T)
    (hB' : IsFilteredPreBrownianMotion B' ℱ' P') (hBm' : Measurable (Function.uncurry B'))
    (hBc' : ∀ᵐ ω ∂P', Continuous fun t ↦ B' t ω)
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsSDESolution (Y y) b σ (fun _ ↦ y) B' ℱ' P' T)
    {k : ℕ} {h : Fin k → ℝ≥0} (hh : ∀ i, h i ≤ T)
    (F : (Fin k → EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    ∫ ω, F (fun i ↦ V (h i) ω) ∂P = ∫ ω, ∫ ω', F (fun i ↦ Y (Z ω) (h i) ω') ∂P' ∂P := by
  have hP := hB.iIndepFun_coord.isProbabilityMeasure
  have hP' := hB'.iIndepFun_coord.isProbabilityMeasure
  have hFm : Measurable F := F.continuous.measurable
  have hVm : Measurable fun ω i ↦ V (h i) ω :=
    measurable_pi_iff.2 fun i ↦ hV.measurable.of_uncurry_left
  have hYm : ∀ y, Measurable fun ω' i ↦ Y y (h i) ω' := fun y ↦
    measurable_pi_iff.2 fun i ↦ (hY y).measurable.of_uncurry_left
  have hZc : ∀ y, MeasurableSet[ℱ 0] (Z ⁻¹' {y}) := fun y ↦ hZ (measurableSet_singleton y)
  set u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∫ ω', F (fun i ↦ Y y (h i) ω') ∂P' with hu
  -- the identity on each event `{Z = y}`
  have hcell : ∀ y, ∫ ω in Z ⁻¹' {y}, F (fun i ↦ V (h i) ω) ∂P = ∫ ω in Z ⁻¹' {y}, u (Z ω) ∂P := by
    intro y
    set A := Z ⁻¹' {y} with hA
    have hAm : MeasurableSet A := ℱ.le 0 _ (hZc y)
    by_cases hPA : P A = 0
    · rw [setIntegral_measure_zero _ hPA, setIntegral_measure_zero _ hPA]
    have hQ : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPA
    have hZy : Z =ᵐ[P[|A]] fun _ ↦ y := ae_cond_of_forall_mem hAm fun ω hω ↦ hω
    -- weak uniqueness under `P(· | Z = y)`
    have hlaw := map_eq_map_of_isSDESolution hb hσ hC hD (hB.cond (hZc y) hPA) hBm
      (cond_absolutelyContinuous.ae_le hBc) hZ
      (by
        rw [lintegral_congr_ae (g := fun _ ↦ ‖y‖ₑ ^ 2)
          (hZy.mono fun ω hω ↦ by simp only [hω])]
        simp)
      (hV.cond hB hσ hC (hZc y) hPA) hB' hBm' hBc' (Z' := fun _ ↦ y) measurable_const
      (by rw [Measure.map_congr hZy, Measure.map_const, Measure.map_const, measure_univ,
        measure_univ]) (hY y) h hh
    have hE : ∫ ω, F (fun i ↦ V (h i) ω) ∂(P[|A]) = u y := by
      have h1 := congrArg (fun μ ↦ ∫ x, F x ∂μ) hlaw
      rwa [integral_map hVm.aemeasurable hFm.aestronglyMeasurable,
        integral_map (hYm y).aemeasurable hFm.aestronglyMeasurable] at h1
    have hE' : ∫ ω, u (Z ω) ∂(P[|A]) = u y := by
      rw [integral_congr_ae (g := fun _ ↦ u y) (hZy.mono fun ω hω ↦ by simp only [hω])]
      simp
    rw [setIntegral_eq_mul_integral_cond hPA, setIntegral_eq_mul_integral_cond hPA, hE, hE']
  -- sum over the finitely many values
  have hunion : (⋃ y ∈ hZf.toFinset, Z ⁻¹' {y}) = Set.univ := by
    ext ω
    simp
  have hmeas : ∀ y ∈ hZf.toFinset, MeasurableSet (Z ⁻¹' {y}) := fun y _ ↦ ℱ.le 0 _ (hZc y)
  have hdisj : Set.Pairwise ↑hZf.toFinset (Function.onFun Disjoint fun y ↦ Z ⁻¹' {y}) :=
    fun y _ z _ hyz ↦ Disjoint.preimage _ (Set.disjoint_singleton.2 hyz)
  have hub : ∀ y, ‖u y‖ ≤ ‖F‖ := fun y ↦ by
    have h1 : ‖u y‖ ≤ ‖F‖ * P'.real Set.univ :=
      norm_integral_le_of_norm_le_const (.of_forall fun ω' ↦ F.norm_coe_le_norm _)
    simpa using h1
  have huc : Continuous u := continuous_integral_comp_of_isSDESolution hB' hb hσ hC hD hY hh F
  have hi1 : Integrable (fun ω ↦ F (fun i ↦ V (h i) ω)) P :=
    Integrable.of_bound (hFm.comp hVm).aestronglyMeasurable ‖F‖
      (.of_forall fun ω ↦ F.norm_coe_le_norm _)
  have hi2 : Integrable (fun ω ↦ u (Z ω)) P :=
    Integrable.of_bound (huc.measurable.comp (hZ.mono (ℱ.le 0) le_rfl)).aestronglyMeasurable ‖F‖
      (.of_forall fun ω ↦ hub _)
  change _ = ∫ ω, u (Z ω) ∂P
  rw [← setIntegral_univ (f := fun ω ↦ F fun i ↦ V (h i) ω),
    ← setIntegral_univ (f := fun ω ↦ u (Z ω)), ← hunion,
    integral_biUnion_finset _ hmeas hdisj fun _ _ ↦ hi1.integrableOn,
    integral_biUnion_finset _ hmeas hdisj fun _ _ ↦ hi2.integrableOn]
  exact Finset.sum_congr rfl fun y _ ↦ hcell y

/-- **The law of a solution is the mixture of the laws from its initial values**: let `Y^y` solve
`dX_t = b(t, X_t) dt + σ(t, X_t) dB'_t` on `[0, T]` from the point `y`, for each `y`, on
`(Ω', P')`, and let `V` solve the equation on `(Ω, P)` from an `ℱ_0`-measurable `ξ` with
`E|ξ|² < ∞`. Then `E[F(V_{h_1}, …, V_{h_k})] = E[u(ξ)]` with
`u(y) = E'[F(Y^y_{h_1}, …, Y^y_{h_k})]`, for times `h_i ≤ T` and `F` bounded and continuous. -/
theorem integral_comp_eq_of_isSDESolution (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable[ℱ 0] ξ) (hξ2 : ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P < ∞)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hV : IsSDESolution V b σ ξ B ℱ P T)
    (hB' : IsFilteredPreBrownianMotion B' ℱ' P') (hBm' : Measurable (Function.uncurry B'))
    (hBc' : ∀ᵐ ω ∂P', Continuous fun t ↦ B' t ω)
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsSDESolution (Y y) b σ (fun _ ↦ y) B' ℱ' P' T)
    {k : ℕ} {h : Fin k → ℝ≥0} (hh : ∀ i, h i ≤ T)
    (F : (Fin k → EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    ∫ ω, F (fun i ↦ V (h i) ω) ∂P = ∫ ω, ∫ ω', F (fun i ↦ Y (ξ ω) (h i) ω') ∂P' ∂P := by
  have hP := hB.iIndepFun_coord.isProbabilityMeasure
  have hP' := hB'.iIndepFun_coord.isProbabilityMeasure
  have hξm : Measurable ξ := hξ.mono (ℱ.le 0) le_rfl
  set u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∫ ω', F (fun i ↦ Y y (h i) ω') ∂P' with hu
  have huc : Continuous u := continuous_integral_comp_of_isSDESolution hB' hb hσ hC hD hY hh F
  have hub : ∀ y, ‖u y‖ ≤ ‖F‖ := fun y ↦ by
    have h1 : ‖u y‖ ≤ ‖F‖ * P'.real Set.univ :=
      norm_integral_le_of_norm_le_const (.of_forall fun ω' ↦ F.norm_coe_le_norm _)
    simpa using h1
  -- simple functions `g_N → id`, with `|g_N(x) - x| ≤ |x|`
  let g : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _)
  have hg : ∀ x, Tendsto (fun N ↦ g N x) atTop (𝓝 x) := fun x ↦
    SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (by simp)
  have hgle : ∀ N x, ‖g N x - x‖ₑ ≤ ‖x‖ₑ := fun N x ↦ by
    have h1 := SimpleFunc.edist_approxOn_le measurable_id
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) x N
    simpa [edist_eq_enorm_sub] using h1
  have hgm : ∀ N, Measurable[ℱ 0] fun ω ↦ g N (ξ ω) := fun N ↦ (g N).measurable.comp hξ
  have hgf : ∀ N, (Set.range fun ω ↦ g N (ξ ω)).Finite := fun N ↦
    (g N).finite_range.subset (Set.range_comp_subset_range ξ (g N))
  -- a random variable with finitely many values is square integrable
  have hg2 : ∀ N, ∫⁻ ω, ‖g N (ξ ω)‖ₑ ^ 2 ∂P < ∞ := fun N ↦ by
    obtain ⟨M, hM⟩ := (g N).exists_forall_norm_le
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal M ^ 2) fun ω ↦ ?_).trans_lt (by
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    rw [← ofReal_norm]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hM _)) 2
  have hlim : Tendsto (fun N ↦ ∫⁻ ω, ‖g N (ξ ω) - ξ ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_of_dominated_convergence (μ := P)
      (F := fun N ω ↦ ‖g N (ξ ω) - ξ ω‖ₑ ^ 2) (f := fun _ ↦ 0) (fun ω ↦ ‖ξ ω‖ₑ ^ 2)
      (fun N ↦ (((g N).measurable.comp hξm).sub hξm).enorm.pow_const 2)
      (fun N ↦ .of_forall fun ω ↦ pow_le_pow_left' (hgle N _) 2) hξ2.ne (.of_forall fun ω ↦ ?_)
    · simpa using h1
    · have h2 : Tendsto (fun N ↦ ‖g N (ξ ω) - ξ ω‖ₑ) atTop (𝓝 0) := by
        simpa [edist_eq_enorm_sub] using tendsto_iff_edist_tendsto_0.1 (hg (ξ ω))
      simpa using ENNReal.Tendsto.pow (n := 2) h2
  -- the solutions from `g_N(ξ)`
  choose Vs hVs using fun N ↦ exists_isSDESolution hB hBm hBc hb hσ hC hD (hgm N) (hg2 N)
  have h1 : Tendsto (fun N ↦ ∫ ω, F (fun i ↦ Vs N (h i) ω) ∂P) atTop
      (𝓝 (∫ ω, F (fun i ↦ V (h i) ω) ∂P)) :=
    tendsto_integral_comp_of_isSDESolution hB hb hσ hC hD hξm
      (fun N ↦ (g N).measurable.comp hξm) hlim hV hVs hh F
  have h2 : Tendsto (fun N ↦ ∫ ω, u (g N (ξ ω)) ∂P) atTop (𝓝 (∫ ω, u (ξ ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖F‖)
      (fun N ↦ (huc.measurable.comp ((g N).measurable.comp hξm)).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ .of_forall fun ω ↦ hub _)
      (.of_forall fun ω ↦ (huc.tendsto _).comp (hg _))
  have h3 : ∀ N, ∫ ω, F (fun i ↦ Vs N (h i) ω) ∂P = ∫ ω, u (g N (ξ ω)) ∂P := fun N ↦
    integral_comp_eq_of_finite_range hb hσ hC hD hB hBm hBc (hgm N) (hgf N) (hVs N) hB' hBm' hBc'
      hY hh F
  exact tendsto_nhds_unique h1 (by simpa only [h3] using h2)

/-- **The law of a solution given `ℱ_0`**: in the setting of `integral_comp_eq_of_isSDESolution`,
`∫_A F(V_{h_1}, …, V_{h_k}) dP = ∫_A u(ξ) dP` for every `A ∈ ℱ_0`, with
`u(y) = E'[F(Y^y_{h_1}, …, Y^y_{h_k})]`. -/
theorem setIntegral_comp_eq_of_isSDESolution (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable[ℱ 0] ξ) (hξ2 : ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P < ∞)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hV : IsSDESolution V b σ ξ B ℱ P T)
    (hB' : IsFilteredPreBrownianMotion B' ℱ' P') (hBm' : Measurable (Function.uncurry B'))
    (hBc' : ∀ᵐ ω ∂P', Continuous fun t ↦ B' t ω)
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsSDESolution (Y y) b σ (fun _ ↦ y) B' ℱ' P' T)
    {k : ℕ} {h : Fin k → ℝ≥0} (hh : ∀ i, h i ≤ T)
    (F : (Fin k → EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    ∫ ω in A, F (fun i ↦ V (h i) ω) ∂P =
      ∫ ω in A, ∫ ω', F (fun i ↦ Y (ξ ω) (h i) ω') ∂P' ∂P := by
  have hP := hB.iIndepFun_coord.isProbabilityMeasure
  by_cases hPA : P A = 0
  · rw [setIntegral_measure_zero _ hPA, setIntegral_measure_zero _ hPA]
  have hξ2' : ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂(P[|A]) < ∞ := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hPA))
      ((setLIntegral_le_lintegral A _).trans_lt hξ2)
  rw [setIntegral_eq_mul_integral_cond hPA, setIntegral_eq_mul_integral_cond hPA,
    integral_comp_eq_of_isSDESolution hb hσ hC hD (hB.cond hA hPA) hBm
      (cond_absolutelyContinuous.ae_le hBc) hξ hξ2' (hV.cond hB hσ hC hA hPA) hB' hBm' hBc' hY
      hh F]

end Mixture

end AnalysisBase.Stochastic
