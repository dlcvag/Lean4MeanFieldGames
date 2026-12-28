/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Conditional expectation as an orthogonal projection (Øksendal, Section 6.1)

Øksendal, *Stochastic Differential Equations*, Lemma 6.1.1 and Theorem 6.1.2, on a probability
space `(Ω, ℱ, P)`.

## Main results

* `starProjection_lpMeas_ae_eq_condExp`: the orthogonal projection of `X ∈ L²(P)` onto the
  subspace of `H`-measurable functions is `E[X | H]` (Lemma 6.1.1);
* `condExp_meanSquareError_le`: `E[X | 𝒢]` minimizes the mean square error among the
  `𝒢`-measurable square integrable estimates (Theorem 6.1.2, existence);
* `ae_eq_condExp_of_meanSquareError_le`: a minimizer is `E[X | 𝒢]` almost surely (uniqueness);
* `starProjection_lpMeas_ae_eq_condExp_euclidean`: the projection statement for values in `ℝⁿ`.
-/

open MeasureTheory

namespace AnalysisBase.Stochastic

section Aux

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared `L²` norm is the integral of the squared pointwise norm. -/
private theorem integral_norm_sq_eq_of_ae_eq (g : Lp E 2 P) {h : Ω → E} (hg : h =ᵐ[P] g) :
    ∫ ω, ‖h ω‖ ^ 2 ∂P = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg] with ω hω
  rw [real_inner_self_eq_norm_sq, hω]

end Aux

/-- **Conditional expectation is an orthogonal projection** (Øksendal, Lemma 6.1.1): let
`H ⊆ ℱ` be a σ-algebra and `X ∈ L²(P)`. Put `N = {Y ∈ L²(P); Y is H-measurable}` and let `P_N`
be the orthogonal projection of the Hilbert space `L²(P)` onto `N`. Then `P_N(X) = E[X | H]`. -/
theorem starProjection_lpMeas_ae_eq_condExp {Ω : Type*} {H mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hH : H ≤ mΩ)
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    haveI : Fact (H ≤ mΩ) := ⟨hH⟩
    ((lpMeas ℝ ℝ H 2 P).starProjection (hX.toLp X) : Ω → ℝ) =ᵐ[P] P[X | H] :=
  hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) hH

/-- **The best estimate is a projection** (Øksendal, Theorem 6.1.2, `X̂ = P_K(X) = E[X | 𝒢]`):
for `X ∈ L²(P)` with values in `ℝⁿ` and a σ-algebra `𝒢 ⊆ ℱ`, the orthogonal projection of `X`
onto the subspace `K` of `L²(P)` of the `𝒢`-measurable functions is `E[X | 𝒢]`. -/
theorem starProjection_lpMeas_ae_eq_condExp_euclidean {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (h𝒢 : 𝒢 ≤ mΩ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) :
    haveI : Fact (𝒢 ≤ mΩ) := ⟨h𝒢⟩
    ((lpMeas (EuclideanSpace ℝ (Fin n)) ℝ 𝒢 2 P).starProjection (hX.toLp X) :
      Ω → EuclideanSpace ℝ (Fin n)) =ᵐ[P] P[X | 𝒢] :=
  hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) h𝒢

section Euclidean

variable {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}

omit [IsProbabilityMeasure P] in
/-- Pythagoras for the projection onto the `𝒢`-measurable functions of `L²`. -/
private theorem pythagoras_aux [Fact (𝒢 ≤ mΩ)] (hX : MemLp X 2 P)
    (y : Lp (EuclideanSpace ℝ (Fin n)) 2 P)
    (hy : y ∈ lpMeas (EuclideanSpace ℝ (Fin n)) ℝ 𝒢 2 P) :
    ‖hX.toLp X - y‖ ^ 2 =
      ‖hX.toLp X - (lpMeas (EuclideanSpace ℝ (Fin n)) ℝ 𝒢 2 P).starProjection (hX.toLp X)‖ ^ 2
      + ‖(lpMeas (EuclideanSpace ℝ (Fin n)) ℝ 𝒢 2 P).starProjection (hX.toLp X) - y‖ ^ 2 := by
  set K := lpMeas (EuclideanSpace ℝ (Fin n)) ℝ 𝒢 2 P
  set f := hX.toLp X
  have hp : K.starProjection f - y ∈ K :=
    K.sub_mem (Submodule.starProjection_apply_mem K f) hy
  have h0 := Submodule.starProjection_inner_eq_zero (K := K) f _ hp
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  have e : f - y = (f - K.starProjection f) + (K.starProjection f - y) := by abel
  rw [e]
  simpa only [sq] using h1

omit [IsProbabilityMeasure P] in
/-- A `𝒢`-measurable square integrable function gives an element of the subspace. -/
private theorem toLp_mem_lpMeas {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : Measurable[𝒢] Y)
    (hYL : MemLp Y 2 P) : hYL.toLp Y ∈ lpMeas (EuclideanSpace ℝ (Fin n)) ℝ 𝒢 2 P := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  exact (hY.stronglyMeasurable.aestronglyMeasurable).congr hYL.coeFn_toLp.symm

end Euclidean

/-- **The conditional expectation is a best estimate** (Øksendal, Theorem 6.1.2, existence):
for `X ∈ L²(P)` with values in `ℝⁿ` and a σ-algebra `𝒢 ⊆ ℱ`, `E[X | 𝒢]` is `𝒢`-measurable and
in `L²(P)`, and `E|X - E[X | 𝒢]|² ≤ E|X - Y|²` for every `𝒢`-measurable `Y ∈ L²(P)`: it attains
the infimum (6.1.8) over the set `K` of (6.1.9). -/
theorem condExp_meanSquareError_le {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (h𝒢 : 𝒢 ≤ mΩ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) :
    Measurable[𝒢] (P[X | 𝒢]) ∧ MemLp (P[X | 𝒢]) 2 P ∧
      ∀ Y : Ω → EuclideanSpace ℝ (Fin n), Measurable[𝒢] Y → MemLp Y 2 P →
        ∫ ω, ‖X ω - P[X | 𝒢] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  have : Fact (𝒢 ≤ mΩ) := ⟨h𝒢⟩
  refine ⟨stronglyMeasurable_condExp.measurable,
    hX.condExp (by norm_num), fun Y hY hYL => ?_⟩
  set K := lpMeas (EuclideanSpace ℝ (Fin n)) ℝ 𝒢 2 P
  have hpe := starProjection_lpMeas_ae_eq_condExp_euclidean h𝒢 hX
  have h1 : ∫ ω, ‖X ω - P[X | 𝒢] ω‖ ^ 2 ∂P = ‖hX.toLp X - K.starProjection (hX.toLp X)‖ ^ 2 := by
    refine integral_norm_sq_eq_of_ae_eq _ ?_
    filter_upwards [hX.coeFn_toLp, hpe, Lp.coeFn_sub (hX.toLp X)
      (K.starProjection (hX.toLp X))] with ω h1 h2 h3
    rw [h3, Pi.sub_apply, h1, ← h2]
  have h2 : ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P = ‖hX.toLp X - hYL.toLp Y‖ ^ 2 := by
    refine integral_norm_sq_eq_of_ae_eq _ ?_
    filter_upwards [hX.coeFn_toLp, hYL.coeFn_toLp, Lp.coeFn_sub (hX.toLp X)
      (hYL.toLp Y)] with ω h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  rw [h1, h2, pythagoras_aux hX _ (toLp_mem_lpMeas hY hYL)]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **The best estimate is the conditional expectation** (Øksendal, Theorem 6.1.2, uniqueness):
for `X ∈ L²(P)` with values in `ℝⁿ` and a σ-algebra `𝒢 ⊆ ℱ`, if `X̂` is `𝒢`-measurable, in
`L²(P)`, and `E|X - X̂|² ≤ E|X - Y|²` for every `𝒢`-measurable `Y ∈ L²(P)` (the problem (6.1.8)),
then `X̂ = E[X | 𝒢]` almost surely. -/
theorem ae_eq_condExp_of_meanSquareError_le {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (h𝒢 : 𝒢 ≤ mΩ)
    {X Xhat : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    (hXhatm : Measurable[𝒢] Xhat) (hXhat : MemLp Xhat 2 P)
    (hmin : ∀ Y : Ω → EuclideanSpace ℝ (Fin n), Measurable[𝒢] Y → MemLp Y 2 P →
      ∫ ω, ‖X ω - Xhat ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) :
    Xhat =ᵐ[P] P[X | 𝒢] := by
  have : Fact (𝒢 ≤ mΩ) := ⟨h𝒢⟩
  obtain ⟨hm, hL, -⟩ := condExp_meanSquareError_le h𝒢 hX
  set K := lpMeas (EuclideanSpace ℝ (Fin n)) ℝ 𝒢 2 P
  have hpe := starProjection_lpMeas_ae_eq_condExp_euclidean h𝒢 hX
  have h0 := hmin _ hm hL
  have h1 : ∫ ω, ‖X ω - P[X | 𝒢] ω‖ ^ 2 ∂P = ‖hX.toLp X - K.starProjection (hX.toLp X)‖ ^ 2 := by
    refine integral_norm_sq_eq_of_ae_eq _ ?_
    filter_upwards [hX.coeFn_toLp, hpe, Lp.coeFn_sub (hX.toLp X)
      (K.starProjection (hX.toLp X))] with ω h1 h2 h3
    rw [h3, Pi.sub_apply, h1, ← h2]
  have h2 : ∫ ω, ‖X ω - Xhat ω‖ ^ 2 ∂P = ‖hX.toLp X - hXhat.toLp Xhat‖ ^ 2 := by
    refine integral_norm_sq_eq_of_ae_eq _ ?_
    filter_upwards [hX.coeFn_toLp, hXhat.coeFn_toLp, Lp.coeFn_sub (hX.toLp X)
      (hXhat.toLp Xhat)] with ω h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  rw [h1, h2, pythagoras_aux hX _ (toLp_mem_lpMeas hXhatm hXhat)] at h0
  have h3 : ‖K.starProjection (hX.toLp X) - hXhat.toLp Xhat‖ ^ 2 ≤ 0 := by linarith
  have h4 : K.starProjection (hX.toLp X) - hXhat.toLp Xhat = 0 := by
    have := le_antisymm h3 (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
  have h5 : hXhat.toLp Xhat = K.starProjection (hX.toLp X) := (sub_eq_zero.mp h4).symm
  filter_upwards [hXhat.coeFn_toLp, hpe] with ω h1 h2
  rw [← h1, h5, h2]

end AnalysisBase.Stochastic
