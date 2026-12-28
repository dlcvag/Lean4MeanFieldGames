/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianClosedSpan
import AnalysisBase.Stochastic.FilteredBrownianMotion
import AnalysisBase.Stochastic.GaussianContinuousVersion
import AnalysisBase.Stochastic.LinearFilteringInnovationCovariance
import AnalysisBase.Stochastic.LinearFilteringInnovationSpace

/-! # The Brownian motion of the innovations (Øksendal, Lemma 6.2.6)

Øksendal, *Stochastic Differential Equations*, Section 6.2, Step 3. In the one-dimensional linear
filtering problem the innovation process is `dN = G (X - X̂) dt + D dV` (6.2.13), and the process
`R` with `dR = D⁻¹ dN`, `R_0 = 0` (6.2.14), is a Brownian motion that spans the same spaces as `N`,
`L(R, t) = L(N, t)`.

Write `∫ f dN` for `AnalysisBase.Stochastic.innovationIntegral`, so that `R_t = ∫_0^t D⁻¹ dN`. Every
`R_t` lies in `L(Z, t)`, which is contained in a Gaussian space, so `R` is a Gaussian process. It
has mean zero, and the isometry `E[(∫ f dN) (∫ g dN)] = ∫ f g D² ds` gives `E[R_s R_t] = min(s, t)`.
So `R` has the finite-dimensional laws of Brownian motion, and a version with continuous paths by
Kolmogorov's theorem. The book uses Itô's formula and the characterization of Brownian motion as a
Gaussian process with independent increments instead.

For `L(N, t) ⊆ L(R, t)`, the integral `∫ k dR` against the Brownian motion `R` is `∫ k D⁻¹ dN`: both
have the same inner products with every `R_s`, so their difference is orthogonal to `∫ k dR`, and
they have the same norm. With `k = D` this is `N_t = ∫_0^t D dR`, which lies in `L(R, t)`.

## Main results

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblem`:

* `innovation_ae_eq`: (6.2.13).
* `exists_continuous_normalizedInnovation`: `R` has a version with continuous paths.
* `isBrownianReal_normalizedInnovation`: Lemma 6.2.6.
* `linearClosedSpan_normalizedInnovation_eq`: `L(R, t) = L(N, t)`.
* `itoIntegral_ae_eq_innovationIntegral`: `∫ k dR = ∫ k D⁻¹ dN`. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### The integrand `D⁻¹` and Gaussian processes -/

section Normalized

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {Xhat : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- In the linear filtering problem, `D` has no zeros. -/
theorem IsLinearFilteringProblem.D_ne_zero (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (s : ℝ≥0) : D s ≠ 0 := by
  obtain ⟨δ, hδ, hD⟩ := h.bounded_away_D s
  exact abs_pos.1 (hδ.trans_le (hD s le_rfl))

omit [IsProbabilityMeasure P] in
/-- In the linear filtering problem, `D⁻¹` is bounded on bounded intervals. -/
theorem IsLinearFilteringProblem.exists_abs_inv_le
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ s ≤ T, |(D s)⁻¹| ≤ M := by
  obtain ⟨δ, hδ, hD⟩ := h.bounded_away_D T
  refine ⟨δ⁻¹, fun s hs ↦ ?_⟩
  rw [abs_inv]
  exact inv_anti₀ hδ (hD s hs)

/-- A measurable function bounded on `[0, t]` is in `L²[0, t]`. (The same as the private
`memLp_two_timeVolume_of_le` of `AnalysisBase.Stochastic.LinearFilteringGaussian`.) -/
private lemma memLp_two_timeVolume_of_le_br {H : ℝ≥0 → ℝ} (hH : Measurable H) {t : ℝ≥0}
    {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) : MemLp H 2 (timeVolume 0 t) :=
  MemLp.of_bound hH.aestronglyMeasurable M (by
    filter_upwards [(ae_restrict_mem measurableSet_Icc : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Icc 0 t)]
      with s hs
    rw [Real.norm_eq_abs]
    exact hHM s hs.2)

omit [IsProbabilityMeasure P] in
/-- In the linear filtering problem, `D⁻¹ ∈ L²[0, t]` for every `t`. -/
theorem IsLinearFilteringProblem.memLp_inv
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (t : ℝ≥0) :
    MemLp (fun s ↦ (D s)⁻¹) 2 (timeVolume 0 t) := by
  obtain ⟨M, hM⟩ := h.exists_abs_inv_le t
  exact memLp_two_timeVolume_of_le_br h.measurable_D.inv hM

/-- **A process in the spans of the observations is Gaussian**: in the linear filtering problem, if
`Y_t ∈ L²(P)` has its class in `L(Z, t)` for every `t`, then `Y` is a Gaussian process. The same
proof as for the innovation process (Øksendal, Lemma 6.2.5 (iv)): a linear functional of
`(Y_{t₁}, …, Y_{t_k})` is an element of the Gaussian space that contains every `L(Z, t)`, and the
Cramér–Wold device concludes. -/
theorem IsLinearFilteringProblem.isGaussianProcess_of_mem_linearClosedSpan
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ t, MemLp (Y t) 2 P) (hmem : ∀ t, (hY t).toLp (Y t) ∈ linearClosedSpan Z P t) :
    IsGaussianProcess Y P := by
  refine ⟨fun I ↦ ?_⟩
  have hm : AEMeasurable (fun ω ↦ I.restrict fun t ↦ Y t ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hY i).aestronglyMeasurable.aemeasurable
  refine hasGaussianLaw_of_forall_continuousLinearMap hm fun L ↦ ?_
  -- the coefficients of `L`
  set a : I → ℝ := fun i ↦ L (Pi.single i (1 : ℝ)) with ha
  have hL : ∀ v : I → ℝ, L v = ∑ i, a i * v i := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : (Pi.single i (v i) : I → ℝ) = v i • (Pi.single i (1 : ℝ) : I → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hv, map_smul, smul_eq_mul, ha, mul_comm]
  -- the corresponding element of the Gaussian space
  set W : Lp ℝ 2 P := ∑ i : I, a i • (hY i).toLp (Y i) with hWdef
  have hW : W ∈ (Submodule.span ℝ (linearFilteringGenerators (X 0) U V P)).topologicalClosure :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (h.linearClosedSpan_le_closure_span_generators i (hmem i))
  have hcoe : ∀ᵐ ω ∂P, ∀ i : I, ((a i • (hY i).toLp (Y i) : Lp ℝ 2 P) : Ω → ℝ) ω =
      a i * Y i ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (a i) ((hY i).toLp (Y i)), (hY i).coeFn_toLp] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  refine (h.hasGaussianLaw_of_mem_closure_span hW).congr ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : I ↦ a i • (hY i).toLp (Y i)), hcoe]
    with ω h1 h2
  rw [hWdef, h1, Finset.sum_apply, hL]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

/-! ### The process `∫ D⁻¹ dN` -/

/-- **An integral against the innovations, against `R_s`**: in the linear filtering problem, for
`k` measurable and bounded on `[0, T]` and `s ≤ T`,
`E[(∫_0^T k D⁻¹ dN) (∫_0^s D⁻¹ dN)] = ∫_0^T k 1_{[0, s)} dr`. -/
theorem IsLinearFilteringProblem.integral_innovationIntegral_mul_innovationIntegral_inv
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {s T : ℝ≥0} (hs : s ≤ T) {k : ℝ≥0 → ℝ} (hkm : Measurable k) {M : ℝ}
    (hkM : ∀ r ≤ T, |k r| ≤ M) :
    ∫ ω, innovationIntegral X Xhat V G D ℱ P T (fun r ↦ k r * (D r)⁻¹) ω *
        innovationIntegral X Xhat V G D ℱ P s (fun r ↦ (D r)⁻¹) ω ∂P =
      ∫ r, k r * (Iio s).indicator 1 r ∂(timeVolume 0 T) := by
  obtain ⟨K, hK⟩ := h.exists_abs_inv_le T
  have hφm : Measurable fun r ↦ (D r)⁻¹ := h.measurable_D.inv
  have hkφM : ∀ r ≤ T, |k r * (D r)⁻¹| ≤ |M| * |K| := fun r hr ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hkM r hr).trans (le_abs_self M)) ((hK r hr).trans (le_abs_self K))
      (abs_nonneg _) (abs_nonneg _)
  have hiM : ∀ r ≤ T, |(Iio s).indicator (fun r ↦ (D r)⁻¹) r| ≤ K := fun r hr ↦ by
    by_cases hrs : r ∈ Iio s
    · rw [indicator_of_mem hrs]
      exact hK r hr
    · rw [indicator_of_notMem hrs, abs_zero]
      exact (abs_nonneg _).trans (hK r hr)
  have hind := h.innovationIntegral_indicator_Iio_ae_eq (Xhat := Xhat) hs hφm (h.memLp_inv T)
  refine (integral_congr_ae ?_).trans ((h.integral_innovationIntegral_mul_innovationIntegral hXhat
    (hkm.mul hφm) (hφm.indicator measurableSet_Iio) hkφM hiM).trans ?_)
  · filter_upwards [hind] with ω hω
    rw [hω]
    rfl
  · congr 1
    funext r
    have hD := h.D_ne_zero r
    by_cases hrs : r ∈ Iio s
    · simp only [Pi.mul_apply, indicator_of_mem hrs, Pi.one_apply]
      field_simp
    · simp only [indicator_of_notMem hrs, mul_zero, zero_mul]

/-- **`∫ D⁻¹ dN` has the finite-dimensional laws of Brownian motion** (Øksendal, Lemma 6.2.6): in
the linear filtering problem, the process `t ↦ ∫_0^t D⁻¹ dN` is Gaussian, centred, with covariance
`min(s, t)`. -/
theorem IsLinearFilteringProblem.isPreBrownianReal_innovationIntegral_inv
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P) :
    IsPreBrownianReal (fun t ↦ innovationIntegral X Xhat V G D ℱ P t fun s ↦ (D s)⁻¹) P := by
  have hφm : Measurable fun r ↦ (D r)⁻¹ := h.measurable_D.inv
  have hL := fun t ↦ h.memLp_innovationIntegral hXhat hφm (h.memLp_inv t)
  have hmean := fun t ↦ h.integral_innovationIntegral_eq_zero hXhat hφm (h.memLp_inv t)
  refine IsGaussianProcess.isPreBrownianReal_of_covariance
    (h.isGaussianProcess_of_mem_linearClosedSpan hL fun t ↦
      h.innovationIntegral_mem_linearClosedSpan hXhat hφm (h.memLp_inv t)) hmean fun s t hst ↦ ?_
  have hcov := h.integral_innovationIntegral_mul_innovationIntegral_inv hXhat hst
    (k := fun _ ↦ 1) measurable_const (M := 1) (fun _ _ ↦ by simp)
  simp only [one_mul] at hcov
  rw [covariance_eq_sub (hL s) (hL t), hmean s, hmean t, mul_zero, sub_zero, mul_comm]
  refine hcov.trans ?_
  rw [integral_indicator_one measurableSet_Iio, ← Ico_bot, bot_eq_zero, Measure.real,
    timeVolume_Ico le_rfl hst]
  simp

/-- **The integrals against `R` are integrals against the innovations** (Øksendal (6.2.14)): in the
linear filtering problem, let `R` be a Brownian motion for a filtration `ℋ` with
`R_t = ∫_0^t D⁻¹ dN` almost surely for each `t`. Then, for `k` measurable and bounded on `[0, T]`,
`∫_0^T k dR = ∫_0^T k D⁻¹ dN` almost surely. The two sides have the same inner products with the
`R_s`, so their difference is orthogonal to `∫_0^T k dR`, and they have the same norm. -/
theorem IsLinearFilteringProblem.itoIntegral_ae_eq_innovationIntegral
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {R : ℝ≥0 → Ω → ℝ} {ℋ : Filtration ℝ≥0 mΩ} (hRB : IsFilteredPreBrownianReal R ℋ P)
    (hR : ∀ t, R t =ᵐ[P] innovationIntegral X Xhat V G D ℱ P t fun s ↦ (D s)⁻¹) {T : ℝ≥0}
    {k : ℝ≥0 → ℝ} (hkm : Measurable k) {M : ℝ} (hkM : ∀ s ≤ T, |k s| ≤ M) :
    itoIntegral R ℋ P 0 T (fun s _ ↦ k s) =ᵐ[P]
      innovationIntegral X Xhat V G D ℱ P T fun s ↦ k s * (D s)⁻¹ := by
  obtain ⟨K, hK⟩ := h.exists_abs_inv_le T
  have hφm : Measurable fun r ↦ (D r)⁻¹ := h.measurable_D.inv
  have hkφM : ∀ r ≤ T, |k r * (D r)⁻¹| ≤ |M| * |K| := fun r hr ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hkM r hr).trans (le_abs_self M)) ((hK r hr).trans (le_abs_self K))
      (abs_nonneg _) (abs_nonneg _)
  have hkφm : Measurable fun s ↦ k s * (D s)⁻¹ := hkm.mul hφm
  have hkL := memLp_two_timeVolume_of_le_br hkm hkM
  set ζ : Ω → ℝ := innovationIntegral X Xhat V G D ℱ P T fun s ↦ k s * (D s)⁻¹ with hζdef
  set I : Lp ℝ 2 P := itoIntegral R ℋ P 0 T (fun s _ ↦ k s) with hIdef
  have hζ : MemLp ζ 2 P :=
    h.memLp_innovationIntegral hXhat hkφm (memLp_two_timeVolume_of_le_br hkφm hkφM)
  have hI : MemLp I 2 P := Lp.memLp I
  have hRL : ∀ s, MemLp (R s) 2 P := fun s ↦
    (hRB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  -- `ζ - I` is orthogonal to every `R_s`, `s ≤ T`
  have h0 : ∀ s ≤ T, ∫ ω, (ζ ω - I ω) * R s ω ∂P = 0 := by
    intro s hs
    have h1 : ∫ ω, ζ ω * R s ω ∂P = ∫ r, k r * (Iio s).indicator 1 r ∂(timeVolume 0 T) := by
      rw [← h.integral_innovationIntegral_mul_innovationIntegral_inv hXhat hs hkm hkM]
      refine integral_congr_ae ?_
      filter_upwards [hR s] with ω hω
      rw [hω]
    have h2 : ∫ ω, I ω * R s ω ∂P = ∫ r, k r * (Iio s).indicator 1 r ∂(timeVolume 0 T) := by
      rw [← integral_itoIntegral_mul_itoIntegral_deterministic hRB hkm hkL
        (measurable_one.indicator measurableSet_Iio)
        ((memLp_const (1 : ℝ)).indicator measurableSet_Iio.nullMeasurableSet)]
      refine integral_congr_ae ?_
      filter_upwards [itoIntegral_indicator_Iio_one_ae_eq hRB hs] with ω hω
      rw [← hω]
    have hi1 : Integrable (fun ω ↦ ζ ω * R s ω) P := hζ.integrable_mul (hRL s)
    have hi2 : Integrable (fun ω ↦ I ω * R s ω) P := hI.integrable_mul (hRL s)
    simp_rw [sub_mul]
    rw [integral_sub hi1 hi2, h1, h2, sub_self]
  -- so it is orthogonal to `I`
  have h1 : ∫ ω, (ζ ω - I ω) * I ω ∂P = 0 :=
    integral_mul_itoIntegral_eq_zero_of_forall hRB hkL (hζ.sub hI) h0
  -- and the norms are equal
  have hζ2 : ∫ ω, ζ ω * ζ ω ∂P = ∫ r, k r * k r ∂(timeVolume 0 T) := by
    refine (h.integral_innovationIntegral_mul_innovationIntegral hXhat hkφm hkφm hkφM hkφM).trans ?_
    congr 1
    funext r
    have hD := h.D_ne_zero r
    field_simp
  have hI2 : ∫ ω, I ω * I ω ∂P = ∫ r, k r * k r ∂(timeVolume 0 T) :=
    integral_itoIntegral_mul_itoIntegral_deterministic hRB hkm hkL hkm hkL
  have hsq : ∫ ω, (ζ ω - I ω) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (ζ ω - I ω) ^ 2 = ζ ω * ζ ω - I ω * I ω - 2 * ((ζ ω - I ω) * I ω) :=
      fun ω ↦ by ring
    have hi1 : Integrable (fun ω ↦ ζ ω * ζ ω) P := hζ.integrable_mul hζ
    have hi2 : Integrable (fun ω ↦ I ω * I ω) P := hI.integrable_mul hI
    have hi3 : Integrable (fun ω ↦ (ζ ω - I ω) * I ω) P := (hζ.sub hI).integrable_mul hI
    have hi4 : Integrable (fun ω ↦ ζ ω * ζ ω - I ω * I ω) P := hi1.sub hi2
    simp_rw [e]
    rw [integral_sub hi4 (hi3.const_mul 2), integral_sub hi1 hi2, integral_const_mul, h1, hζ2, hI2]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (ζ ω - I ω))
    (hζ.sub hI).integrable_sq).1 hsq
  filter_upwards [hae] with ω hω
  exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)).symm

end Normalized

/-! ### Lemma 6.2.6 -/

/-- **The innovation process as an Itô process** (Øksendal (6.2.13)): in the one-dimensional
linear filtering problem, `dN_t = G(t) (X_t - X̂_t) dt + D(t) dV_t`, that is,
`N_t = ∫_0^t G(s) (X_s - X̂_s) ds + ∫_0^t D(s) dV_s` almost surely, for each `t`. -/
theorem IsLinearFilteringProblem.innovation_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    innovation Z Xhat G t =ᵐ[P] fun ω ↦
      ∫ s, G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
        itoIntegral V ℱ P 0 t (fun s _ ↦ D s) ω :=
  (h.innovation_ae_eq_innovationIntegral hXhat t).trans
    (ae_of_all _ fun ω ↦ by simp only [innovationIntegral, one_mul])

/-- **The process `R` of Step 3 exists** (Øksendal (6.2.14)): in the one-dimensional linear
filtering problem there is a jointly measurable process `R` with every path continuous and, for
each `t`, `R_t = ∫_0^t D⁻¹ dN = ∫_0^t D⁻¹ G (X - X̂) ds + ∫_0^t D⁻¹ D dV` almost surely. -/
theorem IsLinearFilteringProblem.exists_continuous_normalizedInnovation {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) :
    ∃ R : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry R) ∧ (∀ ω, Continuous fun t ↦ R t ω) ∧
      ∀ t, R t =ᵐ[P] fun ω ↦
        ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
          itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω := by
  have hpre := h.isPreBrownianReal_innovationIntegral_inv hXhat
  refine exists_continuous_version_of_hasGaussianLaw_sub (fun t ↦ hpre.aemeasurable t)
    (fun s t _ ↦ (hpre.hasLaw_sub t s).hasGaussianLaw) fun T ↦ ⟨1, fun s t hst _ ↦ ?_⟩
  -- the increment `R_t - R_s` has the law `N(0, t - s)`
  have hlaw := hpre.hasLaw_sub t s
  have hvar := hlaw.variance_eq
  rw [variance_id_gaussianReal, variance_of_integral_eq_zero hlaw.aemeasurable
    (by rw [hlaw.integral_eq, integral_id_gaussianReal])] at hvar
  refine (le_of_eq hvar).trans ?_
  rw [one_mul, coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
  exact le_rfl

/-- **`R` is a 1-dimensional Brownian motion** (Øksendal, Lemma 6.2.6): in the one-dimensional
linear filtering problem, let `R` be a process with almost every path continuous and, for each
`t`, `R_t = ∫_0^t D⁻¹ dN = ∫_0^t D⁻¹ G (X - X̂) ds + ∫_0^t D⁻¹ D dV` almost surely (6.2.14). Then
`R` is a Brownian motion. -/
theorem IsLinearFilteringProblem.isBrownianReal_normalizedInnovation {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hRc : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω)
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω) :
    IsBrownianReal R P :=
  ⟨(h.isPreBrownianReal_innovationIntegral_inv hXhat).congr fun t ↦ (hR t).symm, hRc⟩

/-- **`R` and the innovation process span the same space** (Øksendal, p. 97): in the
one-dimensional linear filtering problem, for the process `R` of (6.2.14), `L(R, t) = L(N, t)`
for all `t ≥ 0`. -/
theorem IsLinearFilteringProblem.linearClosedSpan_normalizedInnovation_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω) (t : ℝ≥0) :
    linearClosedSpan R P t = linearClosedSpan (innovation Z Xhat G) P t := by
  have hφm : Measurable fun r ↦ (D r)⁻¹ := h.measurable_D.inv
  refine le_antisymm ?_ ?_
  · -- `R_s ∈ L(Z, s) = L(N, s)`
    rw [h.linearClosedSpan_innovation_eq hXhat]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro W (hW | ⟨s, hs, hW⟩)
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hW))
    · have hL := h.memLp_innovationIntegral hXhat hφm (h.memLp_inv s)
      have hWeq : W = hL.toLp _ := Lp.ext ((hW.trans (hR s)).trans hL.coeFn_toLp.symm)
      rw [hWeq]
      exact linearClosedSpan_mono Z hs
        (h.innovationIntegral_mem_linearClosedSpan hXhat hφm (h.memLp_inv s))
  · -- `N_s = ∫_0^s D dR` for a measurable version of `R`, with its natural filtration
    obtain ⟨R', hR'm, hR'c, hR'⟩ := h.exists_continuous_normalizedInnovation hXhat
    have hR'sm : ∀ t, StronglyMeasurable (R' t) := fun t ↦
      (hR'm.comp measurable_prodMk_left).stronglyMeasurable
    have hB := isFilteredPreBrownianReal_natural
      (h.isBrownianReal_normalizedInnovation hXhat (ae_of_all _ hR'c) hR').toIsPreBrownianReal hR'sm
    rw [linearClosedSpan_congr fun s _ ↦ (hR s).trans (hR' s).symm]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro W (hW | ⟨s, hs, hW⟩)
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hW))
    · obtain ⟨K, hK⟩ := h.bounded s
      have hDK : ∀ r ≤ s, |D r| ≤ K := fun r hr ↦ (hK r hr).2.2.2
      have hN : innovation Z Xhat G s =ᵐ[P]
          itoIntegral R' (Filtration.natural R' hR'sm) P 0 s (fun r _ ↦ D r) := by
        have e : (fun r ↦ D r * (D r)⁻¹) = fun _ ↦ (1 : ℝ) :=
          funext fun r ↦ mul_inv_cancel₀ (h.D_ne_zero r)
        have hc := h.itoIntegral_ae_eq_innovationIntegral hXhat hB hR' h.measurable_D hDK
        rw [e] at hc
        exact (h.innovation_ae_eq_innovationIntegral hXhat s).trans hc.symm
      rw [Lp.ext (hW.trans hN)]
      exact linearClosedSpan_mono R' hs
        (itoIntegral_mem_linearClosedSpan hB (memLp_two_timeVolume_of_le_br h.measurable_D hDK))

end AnalysisBase.Stochastic
