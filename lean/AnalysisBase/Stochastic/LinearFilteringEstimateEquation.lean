/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianClosedSpan
import AnalysisBase.Stochastic.LinearFilteringInnovationBrownian
import AnalysisBase.Stochastic.LinearFilteringInnovationGronwall

/-! # The equation of the estimate in the linear filtering problem

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 6.2.8. In the one-dimensional
linear filtering problem `dX = F X dt + C dU`, `dZ = G X dt + D dV`, let `X̂` be a version of the
estimate `P_{L(Z, t)}(X_t)`, `N` the innovation process, `dN = G (X - X̂) dt + D dV`, and
`S(t) = E[(X_t - X̂_t)²]`. Then
`X̂_t = E[X_0] + ∫_0^t F X̂ ds + ∫_0^t K dN`, with `K = G S / D²`.

The difference of the two sides lies in `L(Z, t)`, and is orthogonal to `1` and to every integral
`∫_0^t f dN` of a deterministic `f`, so to the innovations `N_b`, `b ≤ t`. Since `L(N, t) = L(Z, t)`
(Lemma 6.2.5 (iii)), it is `0`. For the orthogonality, the product rule in expectation gives
`E[X_t ∫_0^t f dN] = ∫_0^t F E[X_s ∫_0^s f dN] ds + ∫_0^t f G S ds`, and
`E[X̂_s ∫_0^t f dN] = E[X_s ∫_0^s f dN]`, while `E[(∫_0^t K dN) (∫_0^t f dN)] = ∫_0^t K f D² ds`.

## Main results

* `AnalysisBase.Stochastic.integral_starProjection_mul_eq`: `E[P_L(x) ξ] = E[x ξ]` for `ξ ∈ L`.

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblem`:

* `integral_mul_estimate_mem_linearClosedSpan`: `∫_0^T H X̂ ds ∈ L(Z, T)`.
* `ae_integral_estimate_mul_innovationIntegral`: `E[X̂_s ∫_0^T f dN] = E[X_s ∫_0^s f dN]` for
  almost every `s ≤ T`.
* `measurable_gain`, `exists_abs_gain_le`: `K = G S / D²` is measurable and bounded on `[0, T]`.
* `starProjection_state_ae_eq_innovationIntegral`: the equation of the estimate.
* `integral_estimate_sq_eq`: the second moment of the estimate. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Projections and integrals -/

/-- **The projection against an element of the subspace**: if `Y ∈ L²(P)` is the class of `x` and
the class of `ξ` lies in the subspace `L`, then `E[P_L(Y) ξ] = E[x ξ]`. -/
theorem integral_starProjection_mul_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {L : Submodule ℝ (Lp ℝ 2 P)} [L.HasOrthogonalProjection] {x : Ω → ℝ} {Y : Lp ℝ 2 P}
    (hY : (Y : Ω → ℝ) =ᵐ[P] x) {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) (hmem : hξ.toLp ξ ∈ L) :
    ∫ ω, (L.starProjection Y : Ω → ℝ) ω * ξ ω ∂P = ∫ ω, x ω * ξ ω ∂P := by
  have h0 := Submodule.inner_left_of_mem_orthogonal hmem
    (Submodule.sub_starProjection_mem_orthogonal (K := L) Y)
  rw [inner_sub_left, sub_eq_zero, L2.inner_def, L2.inner_def] at h0
  simp only [Real.inner_apply] at h0
  refine Eq.trans ?_ (h0.symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [hξ.coeFn_toLp] with ω h2
    rw [h2]
  · refine integral_congr_ae ?_
    filter_upwards [hY, hξ.coeFn_toLp] with ω h1 h2
    rw [h1, h2]

/-- Almost every time of `timeVolume 0 t` lies in `[0, t]`. (The same as the private
`ae_mem_Icc_timeVolume` of `AnalysisBase.Stochastic.LinearFilteringGaussian`.) -/
private lemma ae_mem_Icc_timeVolume_eqn (t : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Icc 0 t :=
  ae_restrict_mem measurableSet_Icc

/-- A measurable function bounded on `[0, t]` is in `L²[0, t]`. (The same as the private
`memLp_two_timeVolume_of_le` of `AnalysisBase.Stochastic.LinearFilteringGaussian`.) -/
private lemma memLp_two_timeVolume_of_le_eqn {H : ℝ≥0 → ℝ} (hH : Measurable H) {t : ℝ≥0}
    {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) : MemLp H 2 (timeVolume 0 t) :=
  MemLp.of_bound hH.aestronglyMeasurable M
    ((ae_mem_Icc_timeVolume_eqn t).mono fun s hs ↦ by simpa using hHM s hs.2)

/-- For `Y` jointly measurable and square integrable on `[0, t] × Ω` and `H` measurable and bounded
on `[0, t]`, the process `H Y` is jointly measurable and square integrable on `[0, t] × Ω`. (The
same as the private lemma of `AnalysisBase.Stochastic.LinearFilteringInnovationCovariance`.) -/
private lemma memLp_uncurry_mul_eqn {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hYm : Measurable (Function.uncurry Y)) {t : ℝ≥0}
    (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 t).prod P)) {H : ℝ≥0 → ℝ}
    (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) :
    Measurable (Function.uncurry fun s ω ↦ H s * Y s ω) ∧
      MemLp (Function.uncurry fun s ω ↦ H s * Y s ω) 2 ((timeVolume 0 t).prod P) := by
  have hm : Measurable (Function.uncurry fun s ω ↦ H s * Y s ω) :=
    (hH.comp measurable_fst).mul hYm
  refine ⟨hm, hY.of_le_mul (c := M) hm.aestronglyMeasurable ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 t) (ν := P)).ae
    (ae_mem_Icc_timeVolume_eqn t)] with z hz
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using hHM z.1 hz.2) (norm_nonneg _)

section Filtering

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {Xhat : ℝ≥0 → Ω → ℝ}

/-- **Time integrals of the estimate lie in the closed span of the observations**: in the linear
filtering problem, for a deterministic `H`, measurable and bounded on `[0, T]`, the class of
`∫_0^T H X̂ ds` in `L²(P)` lies in `L(Z, T)`. -/
theorem IsLinearFilteringProblem.integral_mul_estimate_mem_linearClosedSpan
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {H : ℝ≥0 → ℝ} (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ T, |H s| ≤ M) :
    (memLp_integral_mul_timeVolume hXhat.measurable (h.memLp_uncurry_estimate hXhat T) hH
      hHM).toLp (fun ω ↦ ∫ s, H s * Xhat s ω ∂(timeVolume 0 T)) ∈ linearClosedSpan Z P T := by
  have hXh := h.memLp_uncurry_estimate hXhat T
  have hL := memLp_integral_mul_timeVolume hXhat.measurable hXh hH hHM
  refine mem_topologicalClosure_span_iff.2 fun ξ hξ ↦ ?_
  have hcongr : ∫ ω, ξ ω * (hL.toLp _ : Ω → ℝ) ω ∂P =
      ∫ ω, ξ ω * ∫ s, H s * Xhat s ω ∂(timeVolume 0 T) ∂P :=
    integral_congr_ae (hL.coeFn_toLp.mono fun ω hω ↦ by simp only [hω])
  rw [hcongr, (integral_mul_integral_timeVolume (Lp.memLp ξ) hXh hH hHM).2]
  -- `E[ξ X̂_s] = 0` for almost every `s ≤ T`, as `X̂_s ∈ L(Z, s) ⊆ L(Z, T)`
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hXhat.ae_memLp_and_orthogonal T, ae_mem_Icc_timeVolume_eqn T] with s hs hsT
  obtain ⟨-, -, -, ⟨W, hW, hWX⟩, -⟩ := hs
  have h0 := mem_topologicalClosure_span_iff.1 (linearClosedSpan_mono Z hsT.2 hW) ξ hξ
  have hc : (fun ω ↦ ξ ω * W ω) =ᵐ[P] fun ω ↦ ξ ω * Xhat s ω :=
    hWX.mono fun ω hω ↦ by simp only [hω]
  rw [← integral_congr_ae hc, h0, mul_zero, Pi.zero_apply]

/-- **The estimate against a later integral with respect to the innovation process**: in the linear
filtering problem, for `f` measurable and bounded on `[0, T]`,
`E[X̂_s ∫_0^T f dN] = E[X̂_s ∫_0^s f dN] = E[X_s ∫_0^s f dN]` for almost every `s ≤ T`. -/
theorem IsLinearFilteringProblem.ae_integral_estimate_mul_innovationIntegral
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hfm : Measurable f) {M : ℝ} (hfM : ∀ s ≤ T, |f s| ≤ M) :
    ∀ᵐ s ∂(timeVolume 0 T),
      ∫ ω, Xhat s ω * innovationIntegral X Xhat V G D ℱ P T f ω ∂P =
        ∫ ω, X s ω * innovationIntegral X Xhat V G D ℱ P s f ω ∂P := by
  have hfL : ∀ s ≤ T, MemLp f 2 (timeVolume 0 s) := fun s hs ↦
    memLp_two_timeVolume_of_le_eqn hfm fun r hr ↦ hfM r (hr.trans hs)
  filter_upwards [hXhat.ae_memLp_and_orthogonal T, ae_mem_Icc_timeVolume_eqn T,
    h.ae_integral_error_mul_innovationIntegral_eq_zero hXhat hfm hfM] with s hs hsT herr
  obtain ⟨hXs, -, -, ⟨W, hW, hWX⟩, -⟩ := hs
  have hJT := h.memLp_innovationIntegral hXhat hfm (hfL T le_rfl)
  have hJs := h.memLp_innovationIntegral hXhat hfm (hfL s hsT.2)
  have hi1 : Integrable (fun ω ↦ Xhat s ω * innovationIntegral X Xhat V G D ℱ P T f ω) P :=
    hXs.integrable_mul hJT
  have hi2 : Integrable (fun ω ↦ Xhat s ω * innovationIntegral X Xhat V G D ℱ P s f ω) P :=
    hXs.integrable_mul hJs
  have hi3 : Integrable (fun ω ↦ X s ω * innovationIntegral X Xhat V G D ℱ P s f ω) P :=
    (h.memLp_state s).integrable_mul hJs
  have h1 : ∫ ω, Xhat s ω * (innovationIntegral X Xhat V G D ℱ P T f ω -
      innovationIntegral X Xhat V G D ℱ P s f ω) ∂P = 0 := by
    rw [← h.integral_mul_innovationIntegral_sub_eq_zero hXhat hsT.2 hfm (hfL T le_rfl) hW]
    exact integral_congr_ae (hWX.mono fun ω hω ↦ by simp only [hω])
  simp_rw [mul_sub] at h1
  rw [integral_sub hi1 hi2] at h1
  simp_rw [sub_mul] at herr
  rw [integral_sub hi3 hi2] at herr
  linarith

/-- **The mean of the estimate at almost every time**: in the linear filtering problem,
`E[X̂_s] = E[X_s]` for almost every `s ≤ T`, as `1 ∈ L(Z, s)`. -/
private lemma IsLinearFilteringProblem.ae_integral_estimate_eqn
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (T : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, Xhat s ω ∂P = ∫ ω, X s ω ∂P := by
  filter_upwards [hXhat.ae_memLp_and_orthogonal T] with s hs
  obtain ⟨hXs, -, -, -, horth⟩ := hs
  have h0 := horth _ (toLp_const_mem_linearClosedSpan Z s 1)
  have h1 : ∫ ω, (X s ω - Xhat s ω) ∂P = 0 := by
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P).coeFn_toLp] with ω hω
    rw [hω, one_mul]
  rw [integral_sub ((h.memLp_state s).integrable one_le_two) (hXs.integrable one_le_two)] at h1
  linarith

omit [IsProbabilityMeasure P] in
/-- **The gain of the filter is measurable**: in the linear filtering problem, `K = G S / D²` is
measurable if `S` is. -/
theorem IsLinearFilteringProblem.measurable_gain
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {S : ℝ≥0 → ℝ} (hSm : Measurable S) :
    Measurable fun s ↦ G s * S s / D s ^ 2 :=
  (h.measurable_G.mul hSm).div (h.measurable_D.pow_const 2)

omit [IsProbabilityMeasure P] in
/-- **The gain of the filter is bounded on bounded intervals**: in the linear filtering problem,
`K = G S / D²` is bounded on `[0, T]` if `S` is. -/
theorem IsLinearFilteringProblem.exists_abs_gain_le
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0} {S : ℝ≥0 → ℝ} {M : ℝ}
    (hSM : ∀ s ≤ T, |S s| ≤ M) : ∃ M' : ℝ, ∀ s ≤ T, |G s * S s / D s ^ 2| ≤ M' := by
  obtain ⟨B, hB⟩ := h.bounded T
  obtain ⟨B', hB'⟩ := h.exists_abs_inv_le T
  refine ⟨B * M * B' ^ 2, fun s hs ↦ ?_⟩
  rw [div_eq_mul_inv, ← inv_pow, abs_mul, abs_mul, abs_pow]
  have h1 := (hB s hs).2.2.1
  have h2 := hSM s hs
  have h3 := hB' s hs
  have h4 : 0 ≤ B := (abs_nonneg _).trans h1
  have h5 : 0 ≤ M := (abs_nonneg _).trans h2
  gcongr

/-- **The equation of the estimate** (Øksendal, Theorem 6.2.8, in terms of the innovation process):
in the linear filtering problem, let `S(s) = E[(X_s - X̂_s)²]` for almost every `s ≤ T`, with `S`
measurable and bounded on `[0, T]`, and `K = G S / D²`. Then
`P_{L(Z, T)}(X_T) = E[X_0] + ∫_0^T F X̂ ds + ∫_0^T K dN` almost surely. Here `Y` is the class of
`X_T` in `L²(P)`. -/
theorem IsLinearFilteringProblem.starProjection_state_ae_eq_innovationIntegral
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {S : ℝ≥0 → ℝ} (hSm : Measurable S) {M : ℝ} (hSM : ∀ s ≤ T, |S s| ≤ M)
    (hS : ∀ᵐ s ∂(timeVolume 0 T), S s = ∫ ω, (X s ω - Xhat s ω) ^ 2 ∂P) {Y : Lp ℝ 2 P}
    (hY : (Y : Ω → ℝ) =ᵐ[P] X T) :
    ((linearClosedSpan Z P T).starProjection Y : Ω → ℝ) =ᵐ[P] fun ω ↦
      ∫ ω', X 0 ω' ∂P + ∫ s, F s * Xhat s ω ∂(timeVolume 0 T) +
        innovationIntegral X Xhat V G D ℱ P T (fun s ↦ G s * S s / D s ^ 2) ω := by
  obtain ⟨B, hB⟩ := h.bounded T
  have hFB : ∀ s ≤ T, |F s| ≤ B := fun s hs ↦ (hB s hs).1
  have hXh := h.memLp_uncurry_estimate hXhat T
  -- the gain `K = G S / D²` is measurable and bounded on `[0, T]`
  have hKm := h.measurable_gain hSm
  obtain ⟨M', hKM⟩ := h.exists_abs_gain_le hSM
  have hKL := memLp_two_timeVolume_of_le_eqn hKm hKM
  -- the four terms, all in `L(Z, T)`
  have hJ := h.memLp_innovationIntegral hXhat hKm hKL
  have hA := memLp_integral_mul_timeVolume hXhat.measurable hXh h.measurable_F hFB
  set L := linearClosedSpan Z P T with hLdef
  set W : Lp ℝ 2 P := L.starProjection Y with hWdef
  set c : ℝ := ∫ ω', X 0 ω' ∂P with hc
  have hcL : MemLp (fun _ : Ω ↦ c) 2 P := memLp_const c
  set Δ : Lp ℝ 2 P := W - hcL.toLp _ - hA.toLp _ - hJ.toLp _ with hΔ
  have hΔmem : Δ ∈ L :=
    sub_mem (sub_mem (sub_mem (L.starProjection_apply_mem Y)
      (toLp_const_mem_linearClosedSpan Z T c))
      (h.integral_mul_estimate_mem_linearClosedSpan hXhat h.measurable_F hFB))
      (h.innovationIntegral_mem_linearClosedSpan hXhat hKm hKL)
  have hΔcoe : (Δ : Ω → ℝ) =ᵐ[P] fun ω ↦ W ω - c - ∫ s, F s * Xhat s ω ∂(timeVolume 0 T) -
      innovationIntegral X Xhat V G D ℱ P T (fun s ↦ G s * S s / D s ^ 2) ω := by
    filter_upwards [Lp.coeFn_sub (W - hcL.toLp _ - hA.toLp _) (hJ.toLp _),
      Lp.coeFn_sub (W - hcL.toLp _) (hA.toLp _), Lp.coeFn_sub W (hcL.toLp _), hcL.coeFn_toLp,
      hA.coeFn_toLp, hJ.coeFn_toLp] with ω h1 h2 h3 h4 h5 h6
    rw [hΔ, h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, h5, h6]
  suffices hΔ0 : Δ = 0 by
    filter_upwards [hΔcoe, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
    rw [hΔ0, h2, Pi.zero_apply] at h1
    linarith
  -- `E[Δ ξ]` for `ξ ∈ L(Z, T)`
  have hpair : ∀ {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P), hξ.toLp ξ ∈ L →
      ∫ ω, Δ ω * ξ ω ∂P = ∫ ω, X T ω * ξ ω ∂P - c * ∫ ω, ξ ω ∂P -
        ∫ ω, ξ ω * ∫ s, F s * Xhat s ω ∂(timeVolume 0 T) ∂P -
          ∫ ω, innovationIntegral X Xhat V G D ℱ P T (fun s ↦ G s * S s / D s ^ 2) ω * ξ ω ∂P := by
    intro ξ hξ hmem
    have hi1 : Integrable (fun ω ↦ W ω * ξ ω) P := (Lp.memLp W).integrable_mul hξ
    have hi2 : Integrable (fun ω ↦ c * ξ ω) P := (hξ.integrable one_le_two).const_mul c
    have hi3 : Integrable (fun ω ↦ ξ ω * ∫ s, F s * Xhat s ω ∂(timeVolume 0 T)) P :=
      hξ.integrable_mul hA
    have hi4 : Integrable (fun ω ↦
        innovationIntegral X Xhat V G D ℱ P T (fun s ↦ G s * S s / D s ^ 2) ω * ξ ω) P :=
      hJ.integrable_mul hξ
    have hi12 : Integrable (fun ω ↦ W ω * ξ ω - c * ξ ω) P := hi1.sub hi2
    have hi123 : Integrable (fun ω ↦ W ω * ξ ω - c * ξ ω -
        ξ ω * ∫ s, F s * Xhat s ω ∂(timeVolume 0 T)) P := hi12.sub hi3
    rw [← integral_starProjection_mul_eq hY hξ hmem, ← integral_const_mul c ξ, ← hWdef,
      ← integral_sub hi1 hi2, ← integral_sub hi12 hi3, ← integral_sub hi123 hi4]
    refine integral_congr_ae ?_
    filter_upwards [hΔcoe] with ω hω
    rw [hω]
    ring
  refine h.eq_zero_of_mem_of_orthogonal_innovation hXhat (h.memLp_uncurry_estimate hXhat) hΔmem
    ?_ fun b hb ↦ ?_
  · -- `E[Δ] = 0`
    have h1 := hpair (memLp_const (1 : ℝ)) (toLp_const_mem_linearClosedSpan Z T 1)
    have hFub := (integral_mul_integral_timeVolume (ξ := fun _ : Ω ↦ (1 : ℝ)) (memLp_const 1) hXh
      h.measurable_F hFB).2
    have hmean : ∫ s, F s * ∫ ω, Xhat s ω ∂P ∂(timeVolume 0 T) =
        ∫ s, F s * ∫ ω, X s ω ∂P ∂(timeVolume 0 T) := by
      refine integral_congr_ae ?_
      filter_upwards [h.ae_integral_estimate_eqn hXhat T] with s hs
      rw [hs]
    simp only [one_mul] at hFub
    simp only [mul_one, one_mul, integral_const, probReal_univ, one_smul] at h1
    rw [h1, hFub, hmean, h.integral_innovationIntegral_eq_zero hXhat hKm hKL, h.integral_state_eq T]
    ring
  · -- `E[Δ N_b] = 0`, with `N_b = ∫_0^T 1_{[0, b)} dN`
    have hfm : Measurable ((Iio b).indicator (1 : ℝ≥0 → ℝ)) :=
      measurable_one.indicator measurableSet_Iio
    have hfM : ∀ s ≤ T, |(Iio b).indicator (1 : ℝ≥0 → ℝ) s| ≤ 1 := fun s _ ↦ by
      by_cases hs : s ∈ Iio b
      · simp [indicator_of_mem hs]
      · simp [indicator_of_notMem hs]
    have hfL := memLp_two_timeVolume_of_le_eqn hfm hfM
    have hJf := h.memLp_innovationIntegral hXhat hfm hfL
    have hN : innovation Z Xhat G b =ᵐ[P]
        innovationIntegral X Xhat V G D ℱ P T ((Iio b).indicator 1) :=
      (h.innovation_ae_eq_innovationIntegral hXhat b).trans
        (h.innovationIntegral_indicator_Iio_ae_eq (Xhat := Xhat) hb measurable_one
          (memLp_const 1)).symm
    have hNΔ : ∫ ω, Δ ω * innovation Z Xhat G b ω ∂P =
        ∫ ω, Δ ω * innovationIntegral X Xhat V G D ℱ P T ((Iio b).indicator 1) ω ∂P :=
      integral_congr_ae (hN.mono fun ω hω ↦ by simp only [hω])
    have h1 := hpair hJf (h.innovationIntegral_mem_linearClosedSpan hXhat hfm hfL)
    have hFub := (integral_mul_integral_timeVolume hJf hXh h.measurable_F hFB).2
    have hdrift : ∫ s, F s * ∫ ω, innovationIntegral X Xhat V G D ℱ P T ((Iio b).indicator 1) ω *
        Xhat s ω ∂P ∂(timeVolume 0 T) = ∫ s, F s * ∫ ω, X s ω *
          innovationIntegral X Xhat V G D ℱ P s ((Iio b).indicator 1) ω ∂P ∂(timeVolume 0 T) := by
      refine integral_congr_ae ?_
      filter_upwards [h.ae_integral_estimate_mul_innovationIntegral hXhat hfm hfM] with s hs
      rw [← hs]
      simp_rw [mul_comm (Xhat s _)]
    have hgain : ∫ s, (G s * S s / D s ^ 2) * (Iio b).indicator 1 s * D s ^ 2 ∂(timeVolume 0 T) =
        ∫ s, (Iio b).indicator 1 s * G s * ∫ ω, (X s ω - Xhat s ω) ^ 2 ∂P ∂(timeVolume 0 T) := by
      refine integral_congr_ae ?_
      filter_upwards [hS] with s hs
      have hD := h.D_ne_zero s
      rw [← hs]
      field_simp
    rw [hNΔ, h1, hFub, hdrift, (h.integral_state_mul_innovationIntegral hXhat hfm hfM).2,
      h.integral_innovationIntegral_eq_zero hXhat hfm hfL,
      h.integral_innovationIntegral_mul_innovationIntegral hXhat hKm hfm hKM hfM, hgain]
    ring

/-- **The second moment of the estimate**: in the linear filtering problem, if
`X̂_t = c + ∫_0^t F X̂ ds + ∫_0^t K dN` almost surely for every `t ≤ T`, with a constant `c` and `K`
measurable and bounded on `[0, T]`, then
`E[X̂_T²] = c² + 2 ∫_0^T F(s) E[X̂_s²] ds + ∫_0^T K(s)² D(s)² ds`. -/
theorem IsLinearFilteringProblem.integral_estimate_sq_eq
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {K : ℝ≥0 → ℝ} (hKm : Measurable K) {M : ℝ} (hKM : ∀ s ≤ T, |K s| ≤ M) {c : ℝ}
    (hfilter : ∀ t ≤ T, Xhat t =ᵐ[P] fun ω ↦ c + ∫ s, F s * Xhat s ω ∂(timeVolume 0 t) +
      innovationIntegral X Xhat V G D ℱ P t K ω) :
    Integrable (fun s ↦ F s * ∫ ω, Xhat s ω ^ 2 ∂P) (timeVolume 0 T) ∧
      ∫ ω, Xhat T ω ^ 2 ∂P = c ^ 2 +
        2 * ∫ s, F s * ∫ ω, Xhat s ω ^ 2 ∂P ∂(timeVolume 0 T) +
          ∫ s, K s ^ 2 * D s ^ 2 ∂(timeVolume 0 T) := by
  obtain ⟨B, hB⟩ := h.bounded T
  have hKL : ∀ s ≤ T, MemLp K 2 (timeVolume 0 s) := fun s hs ↦
    memLp_two_timeVolume_of_le_eqn hKm fun r hr ↦ hKM r (hr.trans hs)
  obtain ⟨hum, hu⟩ := memLp_uncurry_mul_eqn hXhat.measurable (h.memLp_uncurry_estimate hXhat T)
    h.measurable_F fun s hs ↦ (hB s hs).1
  -- `X̂_s` is orthogonal to the increments of `∫ K dN` after `s`
  have hinc : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, F s * Xhat s ω *
      (innovationIntegral X Xhat V G D ℱ P T K ω -
        innovationIntegral X Xhat V G D ℱ P s K ω) ∂P = 0 := by
    filter_upwards [hXhat.ae_memLp_and_orthogonal T, ae_mem_Icc_timeVolume_eqn T] with s hs hsT
    obtain ⟨-, -, -, ⟨W, hW, hWX⟩, -⟩ := hs
    have h1 : ∫ ω, Xhat s ω * (innovationIntegral X Xhat V G D ℱ P T K ω -
        innovationIntegral X Xhat V G D ℱ P s K ω) ∂P = 0 := by
      rw [← h.integral_mul_innovationIntegral_sub_eq_zero hXhat hsT.2 hKm (hKL T le_rfl) hW]
      exact integral_congr_ae (hWX.mono fun ω hω ↦ by simp only [hω])
    simp_rw [mul_assoc]
    rw [integral_const_mul, h1, mul_zero]
  have h0 : ∫ ω, c * innovationIntegral X Xhat V G D ℱ P T K ω ∂P = 0 := by
    rw [integral_const_mul, h.integral_innovationIntegral_eq_zero hXhat hKm (hKL T le_rfl),
      mul_zero]
  have hprod := integral_mul_eq_of_ae_eq_add_integral_add (P := P) (T := T)
    (y₁ := fun _ ↦ c) (y₂ := fun _ ↦ c) (Y₁ := Xhat) (Y₂ := Xhat)
    (M₁ := fun s ω ↦ innovationIntegral X Xhat V G D ℱ P s K ω)
    (M₂ := fun s ω ↦ innovationIntegral X Xhat V G D ℱ P s K ω)
    hum hu hum hu (memLp_const c) (memLp_const c)
    (fun s hs ↦ h.memLp_innovationIntegral hXhat hKm (hKL s hs))
    (fun s hs ↦ h.memLp_innovationIntegral hXhat hKm (hKL s hs)) hfilter hfilter hinc hinc h0 h0
  have hint := integrable_integral_mul_of_ae_eq_add_integral_add (P := P) (T := T)
    (M := fun s ω ↦ innovationIntegral X Xhat V G D ℱ P s K ω)
    hum hu hu (memLp_const c) (fun s hs ↦ h.memLp_innovationIntegral hXhat hKm (hKL s hs))
    hfilter hinc
  have hiso := h.integral_innovationIntegral_mul_innovationIntegral hXhat hKm hKm hKM hKM
  have e1 : ∀ s, ∫ ω, F s * Xhat s ω * Xhat s ω ∂P = F s * ∫ ω, Xhat s ω ^ 2 ∂P := fun s ↦ by
    rw [← integral_const_mul]
    congr 1
    funext ω
    ring
  simp_rw [e1] at hprod hint
  refine ⟨hint, ?_⟩
  have e2 : ∫ ω, Xhat T ω ^ 2 ∂P = ∫ ω, Xhat T ω * Xhat T ω ∂P := by simp_rw [sq]
  rw [e2, hprod, hiso]
  simp only [integral_const, probReal_univ, one_smul, ← sq]
  ring

end Filtering

end AnalysisBase.Stochastic
