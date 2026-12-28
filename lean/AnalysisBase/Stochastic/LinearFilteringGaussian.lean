/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFiltering
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIntegralDeterministicSpan
import AnalysisBase.Stochastic.LinearFilteringGaussianSpace
import AnalysisBase.Stochastic.LinearSDEMoment
import AnalysisBase.Stochastic.SDEUniqueness

/-! # The state and the observations form a Gaussian process (Øksendal, Lemma 6.2.3)

Solution module of the challenge `Challenges.AnalysisBase.Stochastic.LinearFilteringGaussian`: in
the one-dimensional linear filtering problem (6.2.3), (6.2.4) (`IsLinearFilteringProblem`), the
process `M_t = (X_t, Z_t) ∈ ℝ²` is a Gaussian process.

The book solves the 2-dimensional linear equation of `M` by Picard iteration and passes to the
limit with Theorem A.7. The proof here avoids the iterates. Let `𝓗` be the closure in `L²(P)` of
the span of `1`, `X_0` and the noises `U_s`, `V_s`; its elements are Gaussian
(`IsLinearFilteringProblem.hasGaussianLaw_of_mem_closure_span`). Each `X_t` and `Z_t` is square
integrable (`IsContinuousItoProcess.memLp_two_of_linear`) and lies in `𝓗`, by the orthogonality
criterion `mem_topologicalClosure_span_iff`: let `ξ ∈ L²(P)` be orthogonal to `X_0` and to all
`U_s`, `V_s`, and put `m(t) = E[ξ X_t]`. Integrating (6.2.3) against `ξ`, the Itô integral
`∫_0^t C dU` of the deterministic `C` contributes nothing
(`integral_mul_itoIntegral_eq_zero_of_forall`), and Fubini's theorem turns the drift into
`∫_0^t F(s) m(s) ds`. So `m(t) = ∫_0^t F m`, and Grönwall's inequality gives `m = 0`. Then
`E[ξ Z_t] = ∫_0^t G m + 0 = 0` by (6.2.4). Finally, a linear functional of
`(M_{t₁}, …, M_{t_k})` is `∑ᵢ (aᵢ X_{tᵢ} + bᵢ Z_{tᵢ})`, an element of `𝓗`, so it is Gaussian, and
the vector is Gaussian by the Cramér–Wold device (`hasGaussianLaw_of_forall_continuousLinearMap`).

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.isFilteredPreBrownianReal_U`,
  `AnalysisBase.Stochastic.IsLinearFilteringProblem.isFilteredPreBrownianReal_V`: `U` and `V` are
  real Brownian motions for `ℱ`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess`: Øksendal's Lemma 6.2.3.
-/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### The two Brownian motions -/

/-- In the linear filtering problem, `U` is a real Brownian motion for `ℱ`. -/
theorem IsLinearFilteringProblem.isFilteredPreBrownianReal_U {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) : IsFilteredPreBrownianReal U ℱ P := by
  simpa using h.brownian.isFilteredPreBrownianReal_coord 0

/-- In the linear filtering problem, `V` is a real Brownian motion for `ℱ`. -/
theorem IsLinearFilteringProblem.isFilteredPreBrownianReal_V {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) : IsFilteredPreBrownianReal V ℱ P := by
  simpa using h.brownian.isFilteredPreBrownianReal_coord 1

/-! ### Integrals against `timeVolume` -/

/-- Almost every time of `timeVolume 0 t` lies in `[0, t]`. -/
private lemma ae_mem_Icc_timeVolume (t : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Icc 0 t :=
  ae_restrict_mem measurableSet_Icc

/-- A measurable function bounded on `[0, t]` is in `L²[0, t]`. -/
private lemma memLp_two_timeVolume_of_le {H : ℝ≥0 → ℝ} (hH : Measurable H) {t : ℝ≥0} {M : ℝ}
    (hHM : ∀ s ≤ t, |H s| ≤ M) : MemLp H 2 (timeVolume 0 t) :=
  MemLp.of_bound hH.aestronglyMeasurable M (by
    filter_upwards [ae_mem_Icc_timeVolume t] with s hs
    rw [Real.norm_eq_abs]
    exact hHM s hs.2)

/-- **The Cauchy–Schwarz inequality for a finite measure, with lower integrals**:
`(∫ f)² ≤ μ(univ) ∫ f²`, with no integrability hypothesis. The same as the private lemma of
`AnalysisBase.Stochastic.SDEEstimate`. -/
private lemma ofReal_sq_integral_le_mul {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2) ≤ μ Set.univ * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ∞
  · rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · rw [h, ENNReal.mul_top (Measure.measure_univ_ne_zero.2 hμ)]
      exact le_top
  · have hint : Integrable (fun x ↦ f x ^ 2) μ :=
      ⟨hf.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).2
        (lt_top_iff_ne_top.2 h)⟩
    calc ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2)
        ≤ ENNReal.ofReal (μ.real Set.univ * ∫ x, f x ^ 2 ∂μ) :=
          ENNReal.ofReal_le_ofReal (AnalysisBase.Lp.sq_integral_le_measureReal_univ_mul hf hint)
      _ = μ Set.univ * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
            ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ sq_nonneg _)]

/-- **Time integrals of a square integrable process are square integrable**: if `Y` is jointly
measurable and square integrable on `[0, t] × Ω`, and `H` is measurable and bounded on `[0, t]`,
then `ω ↦ ∫_0^t H(s) Y_s(ω) ds` is in `L²(P)`. -/
theorem memLp_integral_mul_timeVolume {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hYm : Measurable (Function.uncurry Y))
    {t : ℝ≥0} (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 t).prod P)) {H : ℝ≥0 → ℝ}
    (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) :
    MemLp (fun ω ↦ ∫ s, H s * Y s ω ∂(timeVolume 0 t)) 2 P := by
  have hfm : Measurable fun z : ℝ≥0 × Ω ↦ H z.1 * Y z.1 z.2 := (hH.comp measurable_fst).mul hYm
  have hJm : Measurable fun ω ↦ ∫ s, H s * Y s ω ∂(timeVolume 0 t) :=
    (StronglyMeasurable.integral_prod_left (μ := timeVolume 0 t)
      (f := fun s ω ↦ H s * Y s ω) hfm.stronglyMeasurable).measurable
  refine (memLp_two_iff_integrable_sq hJm.aestronglyMeasurable).2
    ⟨(hJm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg _)]
  have hY2 : ∫⁻ z, ENNReal.ofReal (Function.uncurry Y z ^ 2) ∂((timeVolume 0 t).prod P) < ∞ := by
    have hi := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).1 hY
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hM : 0 ≤ M := (abs_nonneg _).trans (hHM 0 (zero_le))
  calc ∫⁻ ω, ENNReal.ofReal ((∫ s, H s * Y s ω ∂(timeVolume 0 t)) ^ 2) ∂P
      ≤ ∫⁻ ω, timeVolume 0 t Set.univ *
          ∫⁻ s, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Y s ω ^ 2) ∂(timeVolume 0 t) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have hfω : AEStronglyMeasurable (fun s ↦ H s * Y s ω) (timeVolume 0 t) :=
          (hfm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        refine (ofReal_sq_integral_le_mul hfω).trans (mul_le_mul_right (lintegral_mono_ae ?_) _)
        filter_upwards [ae_mem_Icc_timeVolume t] with s hs
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        have h1 : H s ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hHM s hs.2) 2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = timeVolume 0 t Set.univ * ENNReal.ofReal (M ^ 2) *
          ∫⁻ z, ENNReal.ofReal (Function.uncurry Y z ^ 2) ∂((timeVolume 0 t).prod P) := by
        rw [lintegral_prod_symm _ ((hYm.pow_const 2).ennreal_ofReal.aemeasurable)]
        have hin : ∀ ω, ∫⁻ s, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Y s ω ^ 2) ∂(timeVolume 0 t)
            = ENNReal.ofReal (M ^ 2) * ∫⁻ s, ENNReal.ofReal (Y s ω ^ 2) ∂(timeVolume 0 t) :=
          fun ω ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp_rw [hin, ← mul_assoc]
        rw [lintegral_const_mul' _ _
          (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)]
        rfl
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top) hY2

/-- **Fubini's theorem against a square integrable random variable**: for `ξ ∈ L²(P)`, `Y` jointly
measurable and square integrable on `[0, t] × Ω`, and `H` measurable and bounded on `[0, t]`,
`ξ ∫_0^t H Y ds` is integrable and `E[ξ ∫_0^t H(s) Y_s ds] = ∫_0^t H(s) E[ξ Y_s] ds`. -/
theorem integral_mul_integral_timeVolume {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P)
    {Y : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 t).prod P))
    {H : ℝ≥0 → ℝ} (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) :
    Integrable (fun ω ↦ ξ ω * ∫ s, H s * Y s ω ∂(timeVolume 0 t)) P ∧
      ∫ ω, ξ ω * ∫ s, H s * Y s ω ∂(timeVolume 0 t) ∂P =
        ∫ s, H s * ∫ ω, ξ ω * Y s ω ∂P ∂(timeVolume 0 t) := by
  -- `ξ ∘ snd` is square integrable on `[0, t] × Ω`
  have hξ2 : MemLp (fun z : ℝ≥0 × Ω ↦ ξ z.2) 2 ((timeVolume 0 t).prod P) := by
    rw [memLp_two_iff_integrable_sq (hξ.aestronglyMeasurable.comp_snd)]
    simpa using (integrable_const (1 : ℝ) (μ := timeVolume 0 t)).mul_prod hξ.integrable_sq
  -- the integrand on the product is integrable
  have hprod : Integrable (fun z : ℝ≥0 × Ω ↦ H z.1 * (ξ z.2 * Y z.1 z.2))
      ((timeVolume 0 t).prod P) := by
    refine (hξ2.integrable_mul hY).bdd_mul (c := M) (hH.comp measurable_fst).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_Icc_timeVolume t)] with z hz
    rw [Real.norm_eq_abs]
    exact hHM z.1 hz.2
  have hswap := hprod.swap
  have heq : ∀ ω, ξ ω * ∫ s, H s * Y s ω ∂(timeVolume 0 t) =
      ∫ s, H s * (ξ ω * Y s ω) ∂(timeVolume 0 t) := by
    intro ω
    rw [← integral_const_mul]
    congr 1
    funext s
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    exact hswap.integral_prod_left
  · simp_rw [heq]
    rw [integral_integral_swap (f := fun ω s ↦ H s * (ξ ω * Y s ω)) hswap]
    congr 1
    funext s
    exact integral_const_mul _ _

/-- **Grönwall's inequality with no forcing term**: if `m` is bounded on `[0, T]` and
`m(t) = ∫_0^t H(s) m(s) ds` for `t ≤ T`, with `H` bounded on `[0, T]`, then `m = 0` on `[0, T]`. -/
private lemma eq_zero_of_eq_integral_mul {m H : ℝ≥0 → ℝ} {T : ℝ≥0} {M K : ℝ}
    (hHM : ∀ s ≤ T, |H s| ≤ M) (hmK : ∀ s ≤ T, |m s| ≤ K)
    (heq : ∀ t ≤ T, m t = ∫ s, H s * m s ∂(timeVolume 0 t)) : ∀ t ≤ T, m t = 0 := by
  have hv := eq_zero_of_le_mul_lintegral_timeVolume (v := fun s ↦ ‖m s‖ₑ) (T := T)
    (c := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_ ?_
  · intro t ht
    simpa using hv t ht
  · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal K) ?_) ?_)
    · filter_upwards [ae_mem_Icc_timeVolume T] with s hs
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hmK s hs.2)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · intro t ht
    calc ‖m t‖ₑ = ‖∫ s, H s * m s ∂(timeVolume 0 t)‖ₑ := by rw [← heq t ht]
      _ ≤ ∫⁻ s, ‖H s * m s‖ₑ ∂(timeVolume 0 t) := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s, ENNReal.ofReal M * ‖m s‖ₑ ∂(timeVolume 0 t) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_Icc_timeVolume t] with s hs
          rw [enorm_mul, Real.enorm_eq_ofReal_abs (H s)]
          gcongr
          exact hHM s (hs.2.trans ht)
      _ = ENNReal.ofReal M * ∫⁻ s, ‖m s‖ₑ ∂(timeVolume 0 t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### Itô integrals of deterministic integrands -/

/-- The Itô integral `∫_0^t K dB` of a deterministic `K`, measurable and bounded on `[0, t]`, is in
`L²(P)`, and orthogonal to every square integrable `ξ` that is orthogonal to the `B_s`, `s ≤ t`. -/
private lemma itoIntegralW_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianReal B ℱ P) {K : ℝ≥0 → ℝ} (hK : Measurable K) {t : ℝ≥0} {M : ℝ}
    (hKM : ∀ s ≤ t, |K s| ≤ M) :
    MemLp (itoIntegralW B ℱ P 0 t (fun s _ ↦ K s)) 2 P ∧
      ∀ ξ : Ω → ℝ, MemLp ξ 2 P → (∀ s ≤ t, ∫ ω, ξ ω * B s ω ∂P = 0) →
        ∫ ω, ξ ω * itoIntegralW B ℱ P 0 t (fun s _ ↦ K s) ω ∂P = 0 := by
  have hKt := memLp_two_timeVolume_of_le hK hKM
  have hae := itoIntegralW_ae_eq_itoIntegral hB (zero_le) (f := fun s (_ : Ω) ↦ K s)
    (hK.comp measurable_fst) (fun _ ↦ measurable_const)
    (hKt.comp_measurePreserving measurePreserving_fst)
  refine ⟨(Lp.memLp _).ae_eq hae.symm, fun ξ hξ hξB ↦ ?_⟩
  have hcongr : (fun ω ↦ ξ ω * itoIntegralW B ℱ P 0 t (fun s _ ↦ K s) ω) =ᵐ[P]
      fun ω ↦ ξ ω * itoIntegral B ℱ P 0 t (fun s _ ↦ K s) ω :=
    hae.mono fun ω hω ↦ by simp only [hω]
  rw [integral_congr_ae hcongr]
  exact integral_mul_itoIntegral_eq_zero_of_forall hB hKt hξ hξB

/-! ### Orthogonality -/

/-- **Orthogonality passes from the generators to the state and the observations**: in the linear
filtering problem, `X_t` and `Z_t` are in `L²(P)`, and if `ξ ∈ L²(P)` is orthogonal to `X_0` and to
every `U_s`, then `E[ξ X_t] = 0`, and if moreover `ξ` is orthogonal to every `V_s`, then
`E[ξ Z_t] = 0`. -/
private lemma IsLinearFilteringProblem.integral_mul_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (t : ℝ≥0) :
    MemLp (X t) 2 P ∧ MemLp (Z t) 2 P ∧
      ∀ ξ : Ω → ℝ, MemLp ξ 2 P → ∫ ω, ξ ω * X 0 ω ∂P = 0 → (∀ s, ∫ ω, ξ ω * U s ω ∂P = 0) →
        ∫ ω, ξ ω * X t ω ∂P = 0 ∧
          ((∀ s, ∫ ω, ξ ω * V s ω ∂P = 0) → ∫ ω, ξ ω * Z t ω ∂P = 0) := by
  have hU := h.isFilteredPreBrownianReal_U
  have hV := h.isFilteredPreBrownianReal_V
  obtain ⟨M, hM⟩ := h.bounded t
  have hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, |F s| ≤ M ∧ |C s| ≤ M := fun T ↦
    (h.bounded T).imp fun _ hM s hs ↦ ⟨(hM s hs).1, (hM s hs).2.1⟩
  have hX0 : MemLp (X 0) 2 P := h.hasGaussianLaw_initial.memLp_two
  have hXL : ∀ s, MemLp (Function.uncurry X) 2 ((timeVolume 0 s).prod P) := fun s ↦
    h.system.memLp_uncurry_of_linear hU h.measurable_F h.measurable_C hbdd hX0 s
  obtain ⟨R, hR⟩ := h.system.memLp_two_of_linear hU h.measurable_F h.measurable_C hbdd hX0 t
  have hXt : ∀ s ≤ t, MemLp (X s) 2 P := fun s hs ↦ (hR s hs).1
  -- the noise terms
  have hNU : ∀ s ≤ t, MemLp (itoIntegralW U ℱ P 0 s (fun r _ ↦ C r)) 2 P ∧
      ∀ ξ : Ω → ℝ, MemLp ξ 2 P → (∀ r ≤ s, ∫ ω, ξ ω * U r ω ∂P = 0) →
        ∫ ω, ξ ω * itoIntegralW U ℱ P 0 s (fun r _ ↦ C r) ω ∂P = 0 := fun s hs ↦
    itoIntegralW_deterministic hU h.measurable_C fun r hr ↦ (hM r (hr.trans hs)).2.1
  have hNV : MemLp (itoIntegralW V ℱ P 0 t (fun r _ ↦ D r)) 2 P ∧
      ∀ ξ : Ω → ℝ, MemLp ξ 2 P → (∀ r ≤ t, ∫ ω, ξ ω * V r ω ∂P = 0) →
        ∫ ω, ξ ω * itoIntegralW V ℱ P 0 t (fun r _ ↦ D r) ω ∂P = 0 :=
    itoIntegralW_deterministic hV h.measurable_D fun r hr ↦ (hM r hr).2.2.2
  -- `Z_t` is square integrable
  have hZae : Z t =ᵐ[P] fun ω ↦ ∫ r, G r * X r ω ∂(timeVolume 0 t) +
      itoIntegralW V ℱ P 0 t (fun r _ ↦ D r) ω := by
    filter_upwards [h.observation.ae_eq t] with ω hω
    rw [hω, h.observation_zero, zero_add]
  have hJZ : MemLp (fun ω ↦ ∫ r, G r * X r ω ∂(timeVolume 0 t)) 2 P :=
    memLp_integral_mul_timeVolume h.system.measurable (hXL t) h.measurable_G
      fun r hr ↦ (hM r hr).2.2.1
  have hZt : MemLp (Z t) 2 P := (hJZ.add hNV.1).ae_eq hZae.symm
  refine ⟨hXt t le_rfl, hZt, fun ξ hξ hξX hξU ↦ ?_⟩
  -- `m(s) = E[ξ X_s]` solves `m(s) = ∫_0^s F m` on `[0, t]`
  have hmeq : ∀ s ≤ t, ∫ ω, ξ ω * X s ω ∂P =
      ∫ r, F r * ∫ ω, ξ ω * X r ω ∂P ∂(timeVolume 0 s) := by
    intro s hs
    obtain ⟨hJi, hJ⟩ := integral_mul_integral_timeVolume hξ (hXL s) h.measurable_F
      fun r hr ↦ (hM r (hr.trans hs)).1
    have hN := hNU s hs
    have hi0 : Integrable (fun ω ↦ ξ ω * X 0 ω) P := hξ.integrable_mul hX0
    have hiN : Integrable (fun ω ↦ ξ ω * itoIntegralW U ℱ P 0 s (fun r _ ↦ C r) ω) P :=
      hξ.integrable_mul hN.1
    calc ∫ ω, ξ ω * X s ω ∂P
        = ∫ ω, (ξ ω * X 0 ω + ξ ω * ∫ r, F r * X r ω ∂(timeVolume 0 s) +
            ξ ω * itoIntegralW U ℱ P 0 s (fun r _ ↦ C r) ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [h.system.ae_eq s] with ω hω
          rw [hω]
          ring
      _ = ∫ ω, ξ ω * X 0 ω ∂P + ∫ ω, ξ ω * ∫ r, F r * X r ω ∂(timeVolume 0 s) ∂P +
            ∫ ω, ξ ω * itoIntegralW U ℱ P 0 s (fun r _ ↦ C r) ω ∂P := by
          have hi01 : Integrable (fun ω ↦ ξ ω * X 0 ω +
              ξ ω * ∫ r, F r * X r ω ∂(timeVolume 0 s)) P := hi0.add hJi
          rw [integral_add hi01 hiN, integral_add hi0 hJi]
      _ = ∫ r, F r * ∫ ω, ξ ω * X r ω ∂P ∂(timeVolume 0 s) := by
          rw [hξX, hJ, hN.2 ξ hξ fun r _ ↦ hξU r, zero_add, add_zero]
  -- `m` is bounded on `[0, t]`
  have hmK : ∀ s ≤ t, |∫ ω, ξ ω * X s ω ∂P| ≤ (∫ ω, ξ ω ^ 2 ∂P + R) / 2 := by
    intro s hs
    have hi : Integrable (fun ω ↦ ξ ω * X s ω) P := hξ.integrable_mul (hXt s hs)
    calc |∫ ω, ξ ω * X s ω ∂P| ≤ ∫ ω, |ξ ω * X s ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (ξ ω ^ 2 + X s ω ^ 2) / 2 ∂P := by
          refine integral_mono hi.abs ((hξ.integrable_sq.add (hXt s hs).integrable_sq).div_const 2)
            fun ω ↦ ?_
          rw [abs_mul]
          nlinarith [sq_nonneg (|ξ ω| - |X s ω|), sq_abs (ξ ω), sq_abs (X s ω)]
      _ = (∫ ω, ξ ω ^ 2 ∂P + ∫ ω, X s ω ^ 2 ∂P) / 2 := by
          rw [integral_div, integral_add hξ.integrable_sq (hXt s hs).integrable_sq]
      _ ≤ (∫ ω, ξ ω ^ 2 ∂P + R) / 2 := by
          have := (hR s hs).2
          linarith
  -- Grönwall
  have hm0 : ∀ s ≤ t, ∫ ω, ξ ω * X s ω ∂P = 0 :=
    eq_zero_of_eq_integral_mul (fun r hr ↦ (hM r hr).1) hmK hmeq
  refine ⟨hm0 t le_rfl, fun hξV ↦ ?_⟩
  -- the observations
  obtain ⟨hJi, hJ⟩ := integral_mul_integral_timeVolume hξ (hXL t) h.measurable_G
    fun r hr ↦ (hM r hr).2.2.1
  have hiN : Integrable (fun ω ↦ ξ ω * itoIntegralW V ℱ P 0 t (fun r _ ↦ D r) ω) P :=
    hξ.integrable_mul hNV.1
  calc ∫ ω, ξ ω * Z t ω ∂P
      = ∫ ω, (ξ ω * ∫ r, G r * X r ω ∂(timeVolume 0 t) +
          ξ ω * itoIntegralW V ℱ P 0 t (fun r _ ↦ D r) ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hZae] with ω hω
        rw [hω]
        ring
    _ = ∫ r, G r * ∫ ω, ξ ω * X r ω ∂P ∂(timeVolume 0 t) +
          ∫ ω, ξ ω * itoIntegralW V ℱ P 0 t (fun r _ ↦ D r) ω ∂P := by
        rw [integral_add hJi hiN, hJ]
    _ = 0 := by
        rw [hNV.2 ξ hξ fun r _ ↦ hξV r, add_zero]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_mem_Icc_timeVolume t] with r hr
        rw [hm0 r hr.2, mul_zero]
        rfl

/-- In the linear filtering problem, the state `X_t` is square integrable. -/
theorem IsLinearFilteringProblem.memLp_state {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (t : ℝ≥0) :
    MemLp (X t) 2 P :=
  (h.integral_mul_eq_zero t).1

/-- In the linear filtering problem, the observation `Z_t` is square integrable. -/
theorem IsLinearFilteringProblem.memLp_observation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (t : ℝ≥0) :
    MemLp (Z t) 2 P :=
  (h.integral_mul_eq_zero t).2.1

/-- In the linear filtering problem, the state `(t, ω) ↦ X_t(ω)` is square integrable on
`[0, T] × Ω`. -/
theorem IsLinearFilteringProblem.memLp_uncurry_state {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeVolume 0 T).prod P) :=
  h.system.memLp_uncurry_of_linear h.isFilteredPreBrownianReal_U h.measurable_F h.measurable_C
    (fun T ↦ (h.bounded T).imp fun _ hM s hs ↦ ⟨(hM s hs).1, (hM s hs).2.1⟩)
    h.hasGaussianLaw_initial.memLp_two T

/-- **The state is orthogonal to what is orthogonal to `X_0` and `U`**: in the linear filtering
problem, if `ξ ∈ L²(P)` is orthogonal to `X_0` and to every `U_s`, then `E[ξ X_t] = 0`: `X_t` lies
in the closed span in `L²(P)` of `1`, `X_0` and the `U_s`. -/
theorem IsLinearFilteringProblem.integral_mul_state_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) (hξX : ∫ ω, ξ ω * X 0 ω ∂P = 0) (hξU : ∀ s, ∫ ω, ξ ω * U s ω ∂P = 0)
    (t : ℝ≥0) : ∫ ω, ξ ω * X t ω ∂P = 0 :=
  ((h.integral_mul_eq_zero t).2.2 ξ hξ hξX hξU).1

/-- **The observations are orthogonal to what is orthogonal to `X_0`, `U` and `V`**: in the linear
filtering problem, if `ξ ∈ L²(P)` is orthogonal to `X_0` and to every `U_s` and `V_s`, then
`E[ξ Z_t] = 0`. -/
theorem IsLinearFilteringProblem.integral_mul_observation_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) (hξX : ∫ ω, ξ ω * X 0 ω ∂P = 0)
    (hξU : ∀ s, ∫ ω, ξ ω * U s ω ∂P = 0) (hξV : ∀ s, ∫ ω, ξ ω * V s ω ∂P = 0) (t : ℝ≥0) :
    ∫ ω, ξ ω * Z t ω ∂P = 0 :=
  ((h.integral_mul_eq_zero t).2.2 ξ hξ hξX hξU).2 hξV

/-! ### The Gaussian process -/

/-- A square integrable `Y` whose class is a generator is orthogonal to every `ξ` orthogonal to
the generators. -/
private lemma integral_mul_eq_zero_of_mem_generators {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X₀ : Ω → ℝ} {U V : ℝ≥0 → Ω → ℝ} {ξ : Lp ℝ 2 P}
    (hξ : ∀ W ∈ linearFilteringGenerators X₀ U V P, ∫ ω, ξ ω * W ω ∂P = 0) {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) (hmem : hY.toLp Y ∈ linearFilteringGenerators X₀ U V P) :
    ∫ ω, ξ ω * Y ω ∂P = 0 := by
  rw [← hξ _ hmem]
  exact integral_congr_ae (hY.coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

/-- **Cramér–Wold for the filtering problem**: if every `X_t` and `Z_t` is square integrable, with
its class in the closed span `𝓗` of `1`, `X_0`, `U_s` and `V_s`, then `(X_t, Z_t)` is a Gaussian
process. -/
private lemma IsLinearFilteringProblem.isGaussianProcess_of_forall_mem {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (hXL : ∀ t, MemLp (X t) 2 P) (hZL : ∀ t, MemLp (Z t) 2 P)
    (hX : ∀ t, (hXL t).toLp (X t) ∈
      (Submodule.span ℝ (linearFilteringGenerators (X 0) U V P)).topologicalClosure)
    (hZ : ∀ t, (hZL t).toLp (Z t) ∈
      (Submodule.span ℝ (linearFilteringGenerators (X 0) U V P)).topologicalClosure) :
    IsGaussianProcess (fun t ω ↦ (X t ω, Z t ω)) P := by
  refine ⟨fun I ↦ ?_⟩
  have hXm : ∀ t, Measurable (X t) := fun t ↦ h.system.measurable.comp measurable_prodMk_left
  have hZm : ∀ t, Measurable (Z t) := fun t ↦
    h.observation.measurable.comp measurable_prodMk_left
  have hm : Measurable fun ω ↦ I.restrict fun t ↦ (X t ω, Z t ω) :=
    measurable_pi_iff.mpr fun i ↦ (hXm i).prodMk (hZm i)
  refine hasGaussianLaw_of_forall_continuousLinearMap hm.aemeasurable fun L ↦ ?_
  -- the coefficients of `L`
  set a : I → ℝ := fun i ↦ L (Pi.single i ((1 : ℝ), (0 : ℝ))) with ha
  set b : I → ℝ := fun i ↦ L (Pi.single i ((0 : ℝ), (1 : ℝ))) with hb
  have hL : ∀ v : I → ℝ × ℝ, L v = ∑ i, (a i * (v i).1 + b i * (v i).2) := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : Pi.single i (v i) = (v i).1 • (Pi.single i ((1 : ℝ), (0 : ℝ)) : I → ℝ × ℝ) +
        (v i).2 • (Pi.single i ((0 : ℝ), (1 : ℝ)) : I → ℝ × ℝ) := by
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
      congr 1
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, hb]
    ring
  -- the corresponding element of `𝓗`
  set Y : Lp ℝ 2 P := ∑ i : I, (a i • (hXL i).toLp (X i) + b i • (hZL i).toLp (Z i)) with hYdef
  have hY : Y ∈ (Submodule.span ℝ (linearFilteringGenerators (X 0) U V P)).topologicalClosure :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _ (Submodule.smul_mem _ _ (hX i))
      (Submodule.smul_mem _ _ (hZ i))
  have hcoe : ∀ᵐ ω ∂P, ∀ i : I, ((a i • (hXL i).toLp (X i) + b i • (hZL i).toLp (Z i) :
      Lp ℝ 2 P) : Ω → ℝ) ω = a i * X i ω + b i * Z i ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_add (a i • (hXL i).toLp (X i)) (b i • (hZL i).toLp (Z i)),
      Lp.coeFn_smul (a i) ((hXL i).toLp (X i)), Lp.coeFn_smul (b i) ((hZL i).toLp (Z i)),
      (hXL i).coeFn_toLp, (hZL i).coeFn_toLp] with ω h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, smul_eq_mul, smul_eq_mul]
  refine (h.hasGaussianLaw_of_mem_closure_span hY).congr ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : I ↦ a i • (hXL i).toLp (X i) + b i • (hZL i).toLp (Z i)), hcoe] with ω h1 h2
  rw [hYdef, h1, Finset.sum_apply, hL]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

/-- **The state and the observations form a Gaussian process** (Øksendal, Lemma 6.2.3): in the
one-dimensional linear filtering problem (6.2.3), (6.2.4), the process
`M_t = (X_t, Z_t) ∈ ℝ²` is a Gaussian process. -/
theorem IsLinearFilteringProblem.isGaussianProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) :
    IsGaussianProcess (fun t ω ↦ (X t ω, Z t ω)) P := by
  have hU := h.isFilteredPreBrownianReal_U
  have hV := h.isFilteredPreBrownianReal_V
  have hX0 : MemLp (X 0) 2 P := h.hasGaussianLaw_initial.memLp_two
  have hUs : ∀ s, MemLp (U s) 2 P := fun s ↦ (hU.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hVs : ∀ s, MemLp (V s) 2 P := fun s ↦ (hV.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  -- `ξ` orthogonal to the generators is orthogonal to `X_0`, `U_s` and `V_s`
  have horth : ∀ ξ : Lp ℝ 2 P,
      (∀ W ∈ linearFilteringGenerators (X 0) U V P, ∫ ω, ξ ω * W ω ∂P = 0) →
        ∫ ω, ξ ω * X 0 ω ∂P = 0 ∧ (∀ s, ∫ ω, ξ ω * U s ω ∂P = 0) ∧
          ∀ s, ∫ ω, ξ ω * V s ω ∂P = 0 := fun ξ hξ ↦
    ⟨integral_mul_eq_zero_of_mem_generators hξ hX0 (Or.inr (Or.inl hX0.coeFn_toLp)),
      fun s ↦ integral_mul_eq_zero_of_mem_generators hξ (hUs s)
        (Or.inr (Or.inr (Or.inl ⟨s, (hUs s).coeFn_toLp⟩))),
      fun s ↦ integral_mul_eq_zero_of_mem_generators hξ (hVs s)
        (Or.inr (Or.inr (Or.inr ⟨s, (hVs s).coeFn_toLp⟩)))⟩
  refine h.isGaussianProcess_of_forall_mem h.memLp_state h.memLp_observation
    (fun t ↦ ?_) (fun t ↦ ?_)
  · refine mem_topologicalClosure_span_iff.2 fun ξ hξ ↦ ?_
    obtain ⟨h0, hu, -⟩ := horth ξ hξ
    have hcongr : (fun ω ↦ ξ ω * ((h.memLp_state t).toLp (X t) : Ω → ℝ) ω) =ᵐ[P]
        fun ω ↦ ξ ω * X t ω := (h.memLp_state t).coeFn_toLp.mono fun ω hω ↦ by simp only [hω]
    rw [integral_congr_ae hcongr]
    exact h.integral_mul_state_eq_zero (Lp.memLp ξ) h0 hu t
  · refine mem_topologicalClosure_span_iff.2 fun ξ hξ ↦ ?_
    obtain ⟨h0, hu, hv⟩ := horth ξ hξ
    have hcongr : (fun ω ↦ ξ ω * ((h.memLp_observation t).toLp (Z t) : Ω → ℝ) ω) =ᵐ[P]
        fun ω ↦ ξ ω * Z t ω := (h.memLp_observation t).coeFn_toLp.mono fun ω hω ↦ by simp only [hω]
    rw [integral_congr_ae hcongr]
    exact h.integral_mul_observation_eq_zero (Lp.memLp ξ) h0 hu hv t

end AnalysisBase.Stochastic
