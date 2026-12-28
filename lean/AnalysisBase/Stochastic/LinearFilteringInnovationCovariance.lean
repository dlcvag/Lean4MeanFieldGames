/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegralInner
import AnalysisBase.Stochastic.ItoIntegralMatrixIsometry
import AnalysisBase.Stochastic.LinearFilteringInnovationIntegral
import AnalysisBase.Stochastic.ProductRuleExpectation

/-! # Second moments in the linear filtering problem

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 6.2, Steps 3 to 5. In the
one-dimensional linear filtering problem `dX = F X dt + C dU`, `dZ = G X dt + D dV`, with the
innovation process `dN = G (X - X̂) dt + D dV`, the product rule in expectation
(`AnalysisBase.Stochastic.integral_mul_eq_of_ae_eq_add_integral_add`) gives the second moments of
the state `X` and of the integrals `∫ f dN` of deterministic functions
(`AnalysisBase.Stochastic.innovationIntegral`). Three orthogonality relations remove the mixed
terms: `X_s - X̂_s` is orthogonal to `L(Z, s)`, which contains `∫_0^s f dN`; the increments of the
integrals against `U` and `V` after `s` are orthogonal to what is `ℱ_s`-measurable; and the
integrals against `V` are orthogonal to the state and to the integrals against `U`.

## Main results

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblem`:

* `integral_innovationIntegral_mul_innovationIntegral`:
  `E[(∫_0^T f dN) (∫_0^T g dN)] = ∫_0^T f g D² ds`.
* `integral_state_mul_innovationIntegral`:
  `E[X_T ∫_0^T f dN] = ∫_0^T F E[X_s ∫_0^s f dN] ds + ∫_0^T f G E[(X_s - X̂_s)²] ds`.
* `integral_state_eq` and `integral_state_sq_eq`: the mean and the second moment of the state. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Preliminaries -/

/-- Almost every time of `timeVolume 0 t` lies in `[0, t]`. (The same as the private
`ae_mem_Icc_timeVolume` of `AnalysisBase.Stochastic.LinearFilteringGaussian`.) -/
private lemma ae_mem_Icc_timeVolume_cov (t : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Icc 0 t :=
  ae_restrict_mem measurableSet_Icc

/-- A measurable function bounded on `[0, t]` is in `L²[0, t]`. (The same as the private
`memLp_two_timeVolume_of_le` of `AnalysisBase.Stochastic.LinearFilteringGaussian`.) -/
private lemma memLp_two_timeVolume_of_le_cov {H : ℝ≥0 → ℝ} (hH : Measurable H) {t : ℝ≥0}
    {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) : MemLp H 2 (timeVolume 0 t) :=
  MemLp.of_bound hH.aestronglyMeasurable M (by
    filter_upwards [ae_mem_Icc_timeVolume_cov t] with s hs
    rw [Real.norm_eq_abs]
    exact hHM s hs.2)

/-- If `|H| ≤ M` and `|K| ≤ N` on `[0, t]`, then `|H K| ≤ |M| |N|` there. -/
private lemma abs_mul_le_cov {H K : ℝ≥0 → ℝ} {t : ℝ≥0} {M N : ℝ} (hH : ∀ s ≤ t, |H s| ≤ M)
    (hK : ∀ s ≤ t, |K s| ≤ N) : ∀ s ≤ t, |H s * K s| ≤ |M| * |N| := fun s hs ↦ by
  rw [abs_mul]
  exact mul_le_mul ((hH s hs).trans (le_abs_self M)) ((hK s hs).trans (le_abs_self N))
    (abs_nonneg _) (abs_nonneg _)

/-- A measurable deterministic function bounded on `[0, t]` is in `V(0, t)`. -/
private lemma memV_of_le_cov {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {H : ℝ≥0 → ℝ} (hH : Measurable H) {t : ℝ≥0}
    {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) :
    Measurable (Function.uncurry fun r (_ : Ω) ↦ H r) ∧ Adapted ℱ (fun r (_ : Ω) ↦ H r) ∧
      MemLp (Function.uncurry fun r (_ : Ω) ↦ H r) 2 ((timeVolume 0 t).prod P) :=
  ⟨hH.comp measurable_fst, fun _ ↦ measurable_const,
    (memLp_two_timeVolume_of_le_cov hH hHM).comp_measurePreserving measurePreserving_fst⟩

/-- For `Y` jointly measurable and square integrable on `[0, t] × Ω` and `H` measurable and bounded
on `[0, t]`, the process `H Y` is jointly measurable and square integrable on `[0, t] × Ω`. -/
private lemma memLp_uncurry_mul_cov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hYm : Measurable (Function.uncurry Y)) {t : ℝ≥0}
    (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 t).prod P)) {H : ℝ≥0 → ℝ}
    (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) :
    Measurable (Function.uncurry fun s ω ↦ H s * Y s ω) ∧
      MemLp (Function.uncurry fun s ω ↦ H s * Y s ω) 2 ((timeVolume 0 t).prod P) := by
  have hm : Measurable (Function.uncurry fun s ω ↦ H s * Y s ω) :=
    (hH.comp measurable_fst).mul hYm
  refine ⟨hm, hY.of_le_mul (c := M) hm.aestronglyMeasurable ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 t) (ν := P)).ae
    (ae_mem_Icc_timeVolume_cov t)] with z hz
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using hHM z.1 hz.2) (norm_nonneg _)

section Filtering

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {Xhat : ℝ≥0 → Ω → ℝ}

/-- **The system equation**: in the linear filtering problem,
`X_t = X_0 + ∫_0^t F X ds + ∫_0^t C dU` almost surely. -/
theorem IsLinearFilteringProblem.system_ae_eq (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (t : ℝ≥0) :
    X t =ᵐ[P] fun ω ↦ X 0 ω + ∫ r, F r * X r ω ∂(timeVolume 0 t) +
      itoIntegral U ℱ P 0 t (fun r _ ↦ C r) ω := by
  obtain ⟨M, hM⟩ := h.bounded t
  obtain ⟨hm, ha, hC⟩ := memV_of_le_cov ℱ P h.measurable_C fun s hs ↦ (hM s hs).2.1
  have hae := itoIntegralW_ae_eq_itoIntegral h.isFilteredPreBrownianReal_U (zero_le) hm ha hC
  filter_upwards [h.system.ae_eq t, hae] with ω hω h2
  rw [hω, h2]

/-- **The error of the estimate at almost every time**: in the linear filtering problem, for almost
every `s ≤ T`, `X_s - X̂_s` is square integrable, and `ℱ_s`-measurable up to a null set. -/
private lemma IsLinearFilteringProblem.ae_memLp_error_cov
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (T : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 T), MemLp (fun ω ↦ X s ω - Xhat s ω) 2 P ∧
      AEStronglyMeasurable[ℱ s] (fun ω ↦ X s ω - Xhat s ω) P := by
  filter_upwards [hXhat.ae_memLp_and_orthogonal T] with s hs
  obtain ⟨hs1, -, -, ⟨W, hW, hWX⟩, -⟩ := hs
  exact ⟨(h.memLp_state s).sub hs1,
    ((h.system.adapted s).stronglyMeasurable.aestronglyMeasurable).sub
      ((aestronglyMeasurable_of_mem_linearClosedSpan h.observation.adapted hW).congr hWX)⟩

/-- The process `H (X - X̂)` is jointly measurable and square integrable on `[0, T] × Ω` for a
deterministic `H`, measurable and bounded on `[0, T]`. -/
private lemma IsLinearFilteringProblem.memLp_uncurry_mul_error_cov
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {H : ℝ≥0 → ℝ} (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ T, |H s| ≤ M) :
    Measurable (Function.uncurry fun s ω ↦ H s * (X s ω - Xhat s ω)) ∧
      MemLp (Function.uncurry fun s ω ↦ H s * (X s ω - Xhat s ω)) 2 ((timeVolume 0 T).prod P) :=
  memLp_uncurry_mul_cov (Y := fun s ω ↦ X s ω - Xhat s ω)
    (h.system.measurable.sub hXhat.measurable)
    ((h.memLp_uncurry_state T).sub (h.memLp_uncurry_estimate hXhat T)) hH hHM

/-- **The error is orthogonal to the integrals against the innovation**: in the linear filtering
problem, for `g` measurable and bounded on `[0, T]`, `E[(X_s - X̂_s) ∫_0^s g dN] = 0` for almost
every `s ≤ T`. -/
theorem IsLinearFilteringProblem.ae_integral_error_mul_innovationIntegral_eq_zero
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hgm : Measurable g) {M : ℝ} (hgM : ∀ s ≤ T, |g s| ≤ M) :
    ∀ᵐ s ∂(timeVolume 0 T),
      ∫ ω, (X s ω - Xhat s ω) * innovationIntegral X Xhat V G D ℱ P s g ω ∂P = 0 := by
  filter_upwards [hXhat.ae_memLp_and_orthogonal T, ae_mem_Icc_timeVolume_cov T] with s hs hsT
  have hg : MemLp g 2 (timeVolume 0 s) :=
    memLp_two_timeVolume_of_le_cov hgm fun r hr ↦ hgM r (hr.trans hsT.2)
  rw [← hs.2.2.2.2 _ (h.innovationIntegral_mem_linearClosedSpan hXhat hgm hg)]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp_innovationIntegral hXhat hgm hg).coeFn_toLp] with ω hω
  rw [hω, mul_comm]

/-- **The integrals against `V` after `s` are orthogonal to the error at `s`**, and so are those
against `U`: for a deterministic `K`, measurable and bounded on `[0, T]`,
`E[H(s) (X_s - X̂_s) (∫_0^T K dB - ∫_0^s K dB)] = 0` for almost every `s ≤ T`, for a Brownian motion
`B` for `ℱ`. -/
private lemma IsLinearFilteringProblem.ae_integral_error_mul_noise_cov
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} (H : ℝ≥0 → ℝ)
    {K : ℝ≥0 → ℝ} (hK : Measurable K) {M : ℝ} (hKM : ∀ s ≤ T, |K s| ≤ M) :
    ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, H s * (X s ω - Xhat s ω) *
      (itoIntegral B ℱ P 0 T (fun r _ ↦ K r) ω - itoIntegral B ℱ P 0 s (fun r _ ↦ K r) ω) ∂P
        = 0 := by
  obtain ⟨hm, ha, hL⟩ := memV_of_le_cov ℱ P hK hKM
  filter_upwards [h.ae_memLp_error_cov hXhat T, ae_mem_Icc_timeVolume_cov T] with s hs hsT
  have h0 := integral_mul_itoIntegral_sub_eq_zero hB hm ha hsT.2 hL hs.2 hs.1
  simp_rw [mul_assoc]
  rw [integral_const_mul, h0, mul_zero]

/-- **The integrals against `U` and against `V` are orthogonal**: in the linear filtering problem,
for deterministic `H` and `K`, measurable and bounded on `[0, T]`,
`E[(∫_0^T H dU) (∫_0^T K dV)] = 0`. -/
theorem IsLinearFilteringProblem.integral_itoIntegral_mul_itoIntegral_eq_zero
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0} {H K : ℝ≥0 → ℝ}
    (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ T, |H s| ≤ M) (hK : Measurable K) {M' : ℝ}
    (hKM : ∀ s ≤ T, |K s| ≤ M') :
    ∫ ω, itoIntegral U ℱ P 0 T (fun r _ ↦ H r) ω * itoIntegral V ℱ P 0 T (fun r _ ↦ K r) ω ∂P
      = 0 := by
  obtain ⟨hm₁, ha₁, hL₁⟩ := memV_of_le_cov ℱ P hH hHM
  obtain ⟨hm₂, ha₂, hL₂⟩ := memV_of_le_cov ℱ P hK hKM
  have hne := integral_itoIntegral_mul_itoIntegral_of_ne h.brownian hm₁ ha₁ hL₁ hm₂ ha₂ hL₂
    (show (0 : Fin 2) ≠ 1 by decide)
  have e0 : (fun t ω ↦ (!₂[U t ω, V t ω] : EuclideanSpace ℝ (Fin 2)) 0) = U := rfl
  have e1 : (fun t ω ↦ (!₂[U t ω, V t ω] : EuclideanSpace ℝ (Fin 2)) 1) = V := rfl
  rw [e0, e1] at hne
  exact hne

/-- **The error against the state**: in the linear filtering problem,
`E[(X_s - X̂_s) X_s] = E[(X_s - X̂_s)²]` for almost every `s ≤ T`, as `X_s - X̂_s` is orthogonal to
`X̂_s`. -/
theorem IsLinearFilteringProblem.ae_integral_error_mul_state
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (T : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 T),
      ∫ ω, (X s ω - Xhat s ω) * X s ω ∂P = ∫ ω, (X s ω - Xhat s ω) ^ 2 ∂P := by
  filter_upwards [hXhat.ae_memLp_and_orthogonal T] with s hs
  obtain ⟨hs1, -, -, ⟨W, hW, hWX⟩, hs5⟩ := hs
  have he : MemLp (fun ω ↦ X s ω - Xhat s ω) 2 P := (h.memLp_state s).sub hs1
  have h0 : ∫ ω, (X s ω - Xhat s ω) * Xhat s ω ∂P = 0 := by
    rw [← hs5 W hW]
    refine integral_congr_ae ?_
    filter_upwards [hWX] with ω hω
    rw [hω, mul_comm]
  have hi : Integrable (fun ω ↦ (X s ω - Xhat s ω) * Xhat s ω) P := he.integrable_mul hs1
  have e : ∀ ω, (X s ω - Xhat s ω) * X s ω =
      (X s ω - Xhat s ω) ^ 2 + (X s ω - Xhat s ω) * Xhat s ω := fun ω ↦ by ring
  simp_rw [e]
  rw [integral_add he.integrable_sq hi, h0, add_zero]

/-! ### Integrals against the innovation process -/

/-- **The isometry for integrals against the innovation process**: in the linear filtering problem,
for `f, g` measurable and bounded on `[0, T]`,
`E[(∫_0^T f dN) (∫_0^T g dN)] = ∫_0^T f g D² ds`. The drift `G (X - X̂)` of `N` contributes nothing,
since `X_s - X̂_s` is orthogonal to `L(Z, s)`. With `f = 1_{[0, s)}` and `g = 1_{[0, t)}` this
is Lemma 6.2.5 (i), (ii). -/
theorem IsLinearFilteringProblem.integral_innovationIntegral_mul_innovationIntegral
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {f g : ℝ≥0 → ℝ} (hfm : Measurable f) (hgm : Measurable g) {M M' : ℝ}
    (hfM : ∀ s ≤ T, |f s| ≤ M) (hgM : ∀ s ≤ T, |g s| ≤ M') :
    ∫ ω, innovationIntegral X Xhat V G D ℱ P T f ω * innovationIntegral X Xhat V G D ℱ P T g ω ∂P =
      ∫ s, f s * g s * D s ^ 2 ∂(timeVolume 0 T) := by
  obtain ⟨K, hK⟩ := h.bounded T
  have hV := h.isFilteredPreBrownianReal_V
  have hGK : ∀ s ≤ T, |G s| ≤ K := fun s hs ↦ (hK s hs).2.2.1
  have hDK : ∀ s ≤ T, |D s| ≤ K := fun s hs ↦ (hK s hs).2.2.2
  have hfGm : Measurable fun s ↦ f s * G s := hfm.mul h.measurable_G
  have hgGm : Measurable fun s ↦ g s * G s := hgm.mul h.measurable_G
  have hfDm : Measurable fun s ↦ f s * D s := hfm.mul h.measurable_D
  have hgDm : Measurable fun s ↦ g s * D s := hgm.mul h.measurable_D
  have hfD := abs_mul_le_cov hfM hDK
  have hgD := abs_mul_le_cov hgM hDK
  obtain ⟨hu₁m, hu₁⟩ := h.memLp_uncurry_mul_error_cov hXhat hfGm (abs_mul_le_cov hfM hGK)
  obtain ⟨hu₂m, hu₂⟩ := h.memLp_uncurry_mul_error_cov hXhat hgGm (abs_mul_le_cov hgM hGK)
  have hprod := integral_mul_eq_of_ae_eq_add_integral_add (P := P) (T := T)
    (y₁ := fun _ ↦ 0) (y₂ := fun _ ↦ 0)
    (M₁ := fun s ω ↦ itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω)
    (M₂ := fun s ω ↦ itoIntegral V ℱ P 0 s (fun r _ ↦ g r * D r) ω)
    (Y₁ := fun s ↦ innovationIntegral X Xhat V G D ℱ P s f)
    (Y₂ := fun s ↦ innovationIntegral X Xhat V G D ℱ P s g)
    hu₁m hu₁ hu₂m hu₂ (memLp_const 0) (memLp_const 0) (fun _ _ ↦ Lp.memLp _) (fun _ _ ↦ Lp.memLp _)
    (fun s _ ↦ ae_of_all _ fun ω ↦ by simp [innovationIntegral])
    (fun s _ ↦ ae_of_all _ fun ω ↦ by simp [innovationIntegral])
    (h.ae_integral_error_mul_noise_cov hXhat hV (fun s ↦ f s * G s) hgDm hgD)
    (h.ae_integral_error_mul_noise_cov hXhat hV (fun s ↦ g s * G s) hfDm hfD)
    (by simp) (by simp)
  -- the two time integrals vanish
  have hz : ∀ (H : ℝ≥0 → ℝ) {k : ℝ≥0 → ℝ} (_ : Measurable k) {N : ℝ} (_ : ∀ s ≤ T, |k s| ≤ N),
      ∫ s, ∫ ω, H s * (X s ω - Xhat s ω) * innovationIntegral X Xhat V G D ℱ P s k ω ∂P
        ∂(timeVolume 0 T) = 0 := by
    intro H k hkm N hkN
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [h.ae_integral_error_mul_innovationIntegral_eq_zero hXhat hkm hkN] with s hs
    simp_rw [mul_assoc]
    rw [integral_const_mul, hs, mul_zero]
  -- the isometry for the noise
  obtain ⟨hm₁, ha₁, hL₁⟩ := memV_of_le_cov ℱ P hfDm hfD
  obtain ⟨hm₂, ha₂, hL₂⟩ := memV_of_le_cov ℱ P hgDm hgD
  have hiso := integral_itoIntegral_mul_itoIntegral hV hm₁ ha₁ hL₁ hm₂ ha₂ hL₂
  refine hprod.trans ?_
  rw [hz (fun s ↦ f s * G s) hgm hgM, hz (fun s ↦ g s * G s) hfm hfM]
  refine Eq.trans ?_ (hiso.trans ?_)
  · simp
  · simp only [integral_const, probReal_univ, one_smul]
    congr 1
    funext s
    ring

/-- **The state against an integral with respect to the innovation process**: in the linear
filtering problem, for `f` measurable and bounded on `[0, T]`,
`E[X_T ∫_0^T f dN] = ∫_0^T F(s) E[X_s ∫_0^s f dN] ds + ∫_0^T f(s) G(s) E[(X_s - X̂_s)²] ds`. -/
theorem IsLinearFilteringProblem.integral_state_mul_innovationIntegral
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hfm : Measurable f) {M : ℝ} (hfM : ∀ s ≤ T, |f s| ≤ M) :
    Integrable (fun s ↦ F s * ∫ ω, X s ω * innovationIntegral X Xhat V G D ℱ P s f ω ∂P)
        (timeVolume 0 T) ∧
      ∫ ω, X T ω * innovationIntegral X Xhat V G D ℱ P T f ω ∂P =
        ∫ s, F s * ∫ ω, X s ω * innovationIntegral X Xhat V G D ℱ P s f ω ∂P ∂(timeVolume 0 T) +
          ∫ s, f s * G s * ∫ ω, (X s ω - Xhat s ω) ^ 2 ∂P ∂(timeVolume 0 T) := by
  obtain ⟨K, hK⟩ := h.bounded T
  have hV := h.isFilteredPreBrownianReal_V
  have hU := h.isFilteredPreBrownianReal_U
  have hFK : ∀ s ≤ T, |F s| ≤ K := fun s hs ↦ (hK s hs).1
  have hCK : ∀ s ≤ T, |C s| ≤ K := fun s hs ↦ (hK s hs).2.1
  have hGK : ∀ s ≤ T, |G s| ≤ K := fun s hs ↦ (hK s hs).2.2.1
  have hDK : ∀ s ≤ T, |D s| ≤ K := fun s hs ↦ (hK s hs).2.2.2
  have hfGm : Measurable fun s ↦ f s * G s := hfm.mul h.measurable_G
  have hfDm : Measurable fun s ↦ f s * D s := hfm.mul h.measurable_D
  have hfD := abs_mul_le_cov hfM hDK
  have hfD2 : ∀ s ≤ T, MemLp (fun r ↦ f r * D r) 2 (timeVolume 0 s) := fun s hs ↦
    memLp_two_timeVolume_of_le_cov hfDm fun r hr ↦ hfD r (hr.trans hs)
  obtain ⟨hu₁m, hu₁⟩ := memLp_uncurry_mul_cov h.system.measurable (h.memLp_uncurry_state T)
    h.measurable_F hFK
  obtain ⟨hu₂m, hu₂⟩ := h.memLp_uncurry_mul_error_cov hXhat hfGm (abs_mul_le_cov hfM hGK)
  -- `E[X_s ∫_0^t f D dV] = 0` for all `s` and `t ≤ T`
  have hXV : ∀ s, ∀ t ≤ T,
      ∫ ω, X s ω * itoIntegral V ℱ P 0 t (fun r _ ↦ f r * D r) ω ∂P = 0 := by
    intro s t ht
    rw [← h.integral_itoIntegral_mul_state_eq_zero (hfD2 t ht) s]
    simp_rw [mul_comm]
  have h₁₂ : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, F s * X s ω *
      (itoIntegral V ℱ P 0 T (fun r _ ↦ f r * D r) ω -
        itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω) ∂P = 0 := by
    filter_upwards [ae_mem_Icc_timeVolume_cov T] with s hs
    have hi : ∀ t, Integrable
        (fun ω ↦ X s ω * itoIntegral V ℱ P 0 t (fun r _ ↦ f r * D r) ω) P := fun t ↦
      (h.memLp_state s).integrable_mul (Lp.memLp _)
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    simp_rw [mul_sub]
    rw [integral_sub (hi T) (hi s), hXV s T le_rfl, hXV s s hs.2, sub_zero, mul_zero]
  have hY₁ : ∀ s ≤ T, X s =ᵐ[P] fun ω ↦ X 0 ω + ∫ r, F r * X r ω ∂(timeVolume 0 s) +
      itoIntegral U ℱ P 0 s (fun r _ ↦ C r) ω := fun s _ ↦ h.system_ae_eq s
  have hY₂ : ∀ s ≤ T, innovationIntegral X Xhat V G D ℱ P s f =ᵐ[P] fun ω ↦
      (0 : ℝ) + ∫ r, f r * G r * (X r ω - Xhat r ω) ∂(timeVolume 0 s) +
        itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω :=
    fun s _ ↦ ae_of_all _ fun ω ↦ by simp [innovationIntegral]
  have hprod := integral_mul_eq_of_ae_eq_add_integral_add (P := P) (T := T)
    (y₁ := X 0) (y₂ := fun _ ↦ 0)
    (M₁ := fun s ω ↦ itoIntegral U ℱ P 0 s (fun r _ ↦ C r) ω)
    (M₂ := fun s ω ↦ itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω)
    (Y₁ := X) (Y₂ := fun s ↦ innovationIntegral X Xhat V G D ℱ P s f)
    hu₁m hu₁ hu₂m hu₂ (h.memLp_state 0) (memLp_const 0) (fun _ _ ↦ Lp.memLp _)
    (fun _ _ ↦ Lp.memLp _) hY₁ hY₂ h₁₂
    (h.ae_integral_error_mul_noise_cov hXhat hU (fun s ↦ f s * G s) h.measurable_C hCK)
    (hXV 0 T le_rfl) (by simp)
  have hint := integrable_integral_mul_of_ae_eq_add_integral_add (P := P) (T := T)
    (M := fun s ω ↦ itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω)
    hu₁m hu₁ hu₂ (memLp_const 0) (fun _ _ ↦ Lp.memLp _) hY₂ h₁₂
  have hUV := h.integral_itoIntegral_mul_itoIntegral_eq_zero h.measurable_C hCK hfDm hfD
  have herr : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, f s * G s * (X s ω - Xhat s ω) * X s ω ∂P =
      f s * G s * ∫ ω, (X s ω - Xhat s ω) ^ 2 ∂P := by
    filter_upwards [h.ae_integral_error_mul_state hXhat T] with s hs
    simp_rw [mul_assoc (f s * G s)]
    rw [integral_const_mul, hs]
  have e1 : ∀ s, ∫ ω, F s * X s ω * innovationIntegral X Xhat V G D ℱ P s f ω ∂P =
      F s * ∫ ω, X s ω * innovationIntegral X Xhat V G D ℱ P s f ω ∂P := fun s ↦ by
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  simp_rw [e1] at hprod hint
  refine ⟨hint, hprod.trans ?_⟩
  rw [hUV, integral_congr_ae herr]
  simp

/-! ### The moments of the state -/

/-- **The mean of the state** (Øksendal, (6.2.21)): in the linear filtering problem,
`E[X_T] = E[X_0] + ∫_0^T F(s) E[X_s] ds`. -/
theorem IsLinearFilteringProblem.integral_state_eq
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    ∫ ω, X T ω ∂P = ∫ ω, X 0 ω ∂P + ∫ s, F s * ∫ ω, X s ω ∂P ∂(timeVolume 0 T) := by
  obtain ⟨K, hK⟩ := h.bounded T
  obtain ⟨hm, ha, hL⟩ := memV_of_le_cov ℱ P h.measurable_C fun s hs ↦ (hK s hs).2.1
  have hFub := integral_mul_integral_timeVolume (ξ := fun _ : Ω ↦ (1 : ℝ)) (memLp_const 1)
    (h.memLp_uncurry_state T) h.measurable_F fun s hs ↦ (hK s hs).1
  simp only [one_mul] at hFub
  have h0 : ∫ ω, itoIntegral U ℱ P 0 T (fun r _ ↦ C r) ω ∂P = 0 :=
    integral_itoIntegral h.isFilteredPreBrownianReal_U hm ha hL
  have hIi := (Lp.memLp (itoIntegral U ℱ P 0 T (fun r _ ↦ C r))).integrable one_le_two
  have hXi := (h.memLp_state 0).integrable one_le_two
  have hi : Integrable (fun ω ↦ X 0 ω + ∫ s, F s * X s ω ∂(timeVolume 0 T)) P :=
    hXi.add hFub.1
  rw [integral_congr_ae (h.system_ae_eq T), integral_add hi hIi, integral_add hXi hFub.1, h0,
    add_zero, hFub.2]

/-- **The second moment of the state**: in the linear filtering problem,
`E[X_T²] = E[X_0²] + 2 ∫_0^T F(s) E[X_s²] ds + ∫_0^T C(s)² ds`. -/
theorem IsLinearFilteringProblem.integral_state_sq_eq
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    Integrable (fun s ↦ F s * ∫ ω, X s ω ^ 2 ∂P) (timeVolume 0 T) ∧
      ∫ ω, X T ω ^ 2 ∂P = ∫ ω, X 0 ω ^ 2 ∂P +
        2 * ∫ s, F s * ∫ ω, X s ω ^ 2 ∂P ∂(timeVolume 0 T) + ∫ s, C s ^ 2 ∂(timeVolume 0 T) := by
  obtain ⟨K, hK⟩ := h.bounded T
  have hU := h.isFilteredPreBrownianReal_U
  obtain ⟨hm, ha, hL⟩ := memV_of_le_cov ℱ P h.measurable_C fun s hs ↦ (hK s hs).2.1
  obtain ⟨hum, hu⟩ := memLp_uncurry_mul_cov h.system.measurable (h.memLp_uncurry_state T)
    h.measurable_F fun s hs ↦ (hK s hs).1
  have hXm : ∀ s, AEStronglyMeasurable[ℱ s] (X s) P := fun s ↦
    (h.system.adapted s).stronglyMeasurable.aestronglyMeasurable
  have hinc : ∀ᵐ s ∂(timeVolume 0 T), ∫ ω, F s * X s ω *
      (itoIntegral U ℱ P 0 T (fun r _ ↦ C r) ω - itoIntegral U ℱ P 0 s (fun r _ ↦ C r) ω) ∂P
        = 0 := by
    filter_upwards [ae_mem_Icc_timeVolume_cov T] with s hs
    simp_rw [mul_assoc]
    rw [integral_const_mul,
      integral_mul_itoIntegral_sub_eq_zero hU hm ha hs.2 hL (hXm s) (h.memLp_state s), mul_zero]
  -- `E[X_0 ∫_0^T C dU] = 0`, since `∫_0^0 C dU = 0`
  have h0 : ∫ ω, X 0 ω * itoIntegral U ℱ P 0 T (fun r _ ↦ C r) ω ∂P = 0 := by
    have hcond := condExp_itoIntegral_eq_zero (S := 0) (T := T) hU (fun r (_ : Ω) ↦ C r)
    exact integral_mul_eq_zero_of_condExp_eq_zero (ℱ.le 0) (hXm 0) (h.memLp_state 0)
      (Lp.memLp _) hcond
  have hY : ∀ s ≤ T, X s =ᵐ[P] fun ω ↦ X 0 ω + ∫ r, F r * X r ω ∂(timeVolume 0 s) +
      itoIntegral U ℱ P 0 s (fun r _ ↦ C r) ω := fun s _ ↦ h.system_ae_eq s
  have hprod := integral_mul_eq_of_ae_eq_add_integral_add (P := P) (T := T)
    (y₁ := X 0) (y₂ := X 0) (Y₁ := X) (Y₂ := X)
    (M₁ := fun s ω ↦ itoIntegral U ℱ P 0 s (fun r _ ↦ C r) ω)
    (M₂ := fun s ω ↦ itoIntegral U ℱ P 0 s (fun r _ ↦ C r) ω)
    hum hu hum hu (h.memLp_state 0) (h.memLp_state 0) (fun _ _ ↦ Lp.memLp _)
    (fun _ _ ↦ Lp.memLp _) hY hY hinc hinc h0 h0
  have hint := integrable_integral_mul_of_ae_eq_add_integral_add (P := P) (T := T)
    (M := fun s ω ↦ itoIntegral U ℱ P 0 s (fun r _ ↦ C r) ω)
    hum hu hu (h.memLp_state 0) (fun _ _ ↦ Lp.memLp _) hY hinc
  have hiso := integral_itoIntegral_mul_itoIntegral hU hm ha hL hm ha hL
  have e1 : ∀ s, ∫ ω, F s * X s ω * X s ω ∂P = F s * ∫ ω, X s ω ^ 2 ∂P := fun s ↦ by
    rw [← integral_const_mul]
    congr 1
    funext ω
    ring
  simp_rw [e1] at hprod hint
  refine ⟨hint, ?_⟩
  have e2 : ∀ t, ∫ ω, X t ω ^ 2 ∂P = ∫ ω, X t ω * X t ω ∂P := fun t ↦ by simp_rw [sq]
  rw [e2 T, hprod, hiso, e2 0]
  simp only [integral_const, probReal_univ, one_smul, ← sq]
  ring

end Filtering

end AnalysisBase.Stochastic
