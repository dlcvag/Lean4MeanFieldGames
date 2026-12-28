/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.LinearFilteringGaussian
import AnalysisBase.Stochastic.LinearFilteringObservationIntegral

/-! # Bounds for the integral against the observations

Øksendal, *Stochastic Differential Equations*, the estimate (6.2.11) in the proof of Lemma 6.2.4.
In the linear filtering problem, the integral `∫_0^T f dZ = ∫_0^T f G X dt + ∫_0^T f D dV`
(`AnalysisBase.Stochastic.observationIntegral`) of a deterministic `f ∈ L²[0, T]` is in `L²(P)`,
with norm at most a constant times `‖f‖_{L²[0, T]}`, and the norm of `c + ∫_0^T f dZ` controls both
`|c|` and `‖f‖_{L²[0, T]}`: the drift part `∫_0^T f G X dt` is orthogonal to the noise part
`∫_0^T f D dV`, which has mean zero and norm at least `δ ‖f‖_{L²[0, T]}` when `|D| ≥ δ`.

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.memLp_observationIntegral`: `∫_0^T f dZ` is
  square integrable.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_eLpNorm_observationIntegral_le`:
  `‖∫_0^T f dZ‖_{L²(P)} ≤ K ‖f‖_{L²[0, T]}`.
* `IsLinearFilteringProblem.exists_le_eLpNorm_const_add_observationIntegral` (in the namespace
  `AnalysisBase.Stochastic`): `|c| ≤ K ‖c + ∫_0^T f dZ‖_{L²(P)}` and
  `‖f‖_{L²[0, T]} ≤ K ‖c + ∫_0^T f dZ‖_{L²(P)}`. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- Almost every time of `timeVolume 0 T` lies in `[0, T]`. -/
private lemma ae_mem_Icc_timeVolume_bounds (T : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 T), s ∈ Set.Icc 0 T :=
  ae_restrict_mem measurableSet_Icc

/-- The square of the extended norm of a real number. -/
private lemma enorm_sq_eq_ofReal_sq_bounds (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- **The Cauchy–Schwarz inequality for a time integral against an `L²` weight**: for a measurable
`H` and a jointly measurable `Y`, `‖∫ H(s) Y_s ds‖_{L²(P)} ≤ ‖H‖_{L²(μ)} ‖Y‖_{L²(μ ⊗ P)}`. -/
theorem eLpNorm_integral_mul_le {α Ω : Type*} {mα : MeasurableSpace α}
    {mΩ : MeasurableSpace Ω} {μ : Measure α} [SFinite μ] {P : Measure Ω} [SFinite P]
    {H : α → ℝ} (hH : Measurable H) {Y : α → Ω → ℝ} (hY : Measurable (Function.uncurry Y)) :
    eLpNorm (fun ω ↦ ∫ s, H s * Y s ω ∂μ) 2 P ≤
      eLpNorm H 2 μ * eLpNorm (Function.uncurry Y) 2 (μ.prod P) := by
  have hfm : Measurable fun z : α × Ω ↦ H z.1 * Y z.1 z.2 := (hH.comp measurable_fst).mul hY
  have hAm : Measurable fun ω ↦ ∫ s, H s * Y s ω ∂μ :=
    (StronglyMeasurable.integral_prod_left (μ := μ)
      (f := fun s ω ↦ H s * Y s ω) hfm.stronglyMeasurable).measurable
  have hYω : ∀ ω, Measurable fun s ↦ Y s ω := fun ω ↦
    hY.comp (measurable_id.prodMk measurable_const)
  have hY2 : Measurable (Function.uncurry fun s ω ↦ ENNReal.ofReal (Y s ω ^ 2)) :=
    (hY.pow_const 2).ennreal_ofReal
  -- the Cauchy–Schwarz inequality for each `ω`
  have hpt : ∀ ω, ENNReal.ofReal ((∫ s, H s * Y s ω ∂μ) ^ 2) ≤
      eLpNorm H 2 μ ^ 2 * ∫⁻ s, ENNReal.ofReal (Y s ω ^ 2) ∂μ := by
    intro ω
    have h1 : ‖∫ s, H s * Y s ω ∂μ‖ₑ ≤ eLpNorm H 2 μ * eLpNorm (fun s ↦ Y s ω) 2 μ :=
      calc ‖∫ s, H s * Y s ω ∂μ‖ₑ ≤ ∫⁻ s, ‖H s * Y s ω‖ₑ ∂μ :=
            enorm_integral_le_lintegral_enorm _
        _ = eLpNorm (H • fun s ↦ Y s ω) 1 μ :=
            (eLpNorm_one_eq_lintegral_enorm (hH.mul (hYω ω)).aestronglyMeasurable).symm
        _ ≤ eLpNorm H 2 μ * eLpNorm (fun s ↦ Y s ω) 2 μ :=
            eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) hH.aestronglyMeasurable
              (hYω ω).aestronglyMeasurable
    calc ENNReal.ofReal ((∫ s, H s * Y s ω ∂μ) ^ 2) = ‖∫ s, H s * Y s ω ∂μ‖ₑ ^ 2 :=
          (enorm_sq_eq_ofReal_sq_bounds _).symm
      _ ≤ (eLpNorm H 2 μ * eLpNorm (fun s ↦ Y s ω) 2 μ) ^ 2 := pow_le_pow_left' h1 2
      _ = eLpNorm H 2 μ ^ 2 * ∫⁻ s, ENNReal.ofReal (Y s ω ^ 2) ∂μ := by
          rw [mul_pow, eLpNorm_two_sq_eq_lintegral (hYω ω).aestronglyMeasurable]
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_sq_eq_lintegral hAm.aestronglyMeasurable,
    eLpNorm_two_sq_eq_lintegral hY.aestronglyMeasurable]
  calc ∫⁻ ω, ENNReal.ofReal ((∫ s, H s * Y s ω ∂μ) ^ 2) ∂P
      ≤ ∫⁻ ω, eLpNorm H 2 μ ^ 2 * ∫⁻ s, ENNReal.ofReal (Y s ω ^ 2) ∂μ ∂P := lintegral_mono hpt
    _ = eLpNorm H 2 μ ^ 2 * ∫⁻ z, ENNReal.ofReal (Function.uncurry Y z ^ 2) ∂(μ.prod P) := by
        rw [lintegral_const_mul _ hY2.lintegral_prod_left,
          lintegral_prod_symm _ ((hY.pow_const 2).ennreal_ofReal.aemeasurable)]
        rfl

/-- A deterministic square integrable integrand `(t, ω) ↦ g t` is in `V(0, T)`: it is jointly
measurable, adapted, and square integrable on `[0, T] × Ω` for a probability measure `P`.
(Copied from `memV_of_deterministic_span` in
`AnalysisBase.Stochastic.ItoIntegralDeterministicSpan`.) -/
private lemma memV_of_deterministic_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    Measurable (Function.uncurry fun t (_ : Ω) ↦ g t) ∧ Adapted ℱ (fun t (_ : Ω) ↦ g t) ∧
      MemLp (Function.uncurry fun t (_ : Ω) ↦ g t) 2 ((timeVolume 0 T).prod P) :=
  ⟨hgm.comp measurable_fst, fun _ ↦ measurable_const,
    hg.comp_measurePreserving measurePreserving_fst⟩

/-- **The Itô isometry for a deterministic integrand, in `eLpNorm` form**: for a real Brownian
motion `B` for `ℱ` and a measurable `g ∈ L²[0, T]`, `‖∫_0^T g dB‖_{L²(P)} = ‖g‖_{L²[0, T]}`. -/
private lemma eLpNorm_itoIntegral_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    (hg : MemLp g 2 (timeVolume 0 T)) :
    eLpNorm (itoIntegral B ℱ P 0 T (fun t _ ↦ g t)) 2 P = eLpNorm g 2 (timeVolume 0 T) := by
  obtain ⟨hm, ha, hL⟩ := memV_of_deterministic_bounds (ℱ := ℱ) (P := P) hgm hg
  have hI := Lp.memLp (itoIntegral B ℱ P 0 T (fun t _ ↦ g t))
  have hsq : eLpNorm (itoIntegral B ℱ P 0 T (fun t _ ↦ g t)) 2 P ^ 2 =
      eLpNorm g 2 (timeVolume 0 T) ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral hI.aestronglyMeasurable,
      eLpNorm_two_sq_eq_lintegral hgm.aestronglyMeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hI.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      integral_sq_itoIntegral hB hm ha hL]
    simp
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq.le)
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq.ge)

/-- **Pythagoras in `L²(P)`**: if `Y, Z ∈ L²(P)` are orthogonal, `E[Y Z] = 0`, then the `L²(P)`
norms of `Y` and of `Z` are at most that of `Y + Z`. -/
private lemma eLpNorm_le_eLpNorm_add_of_integral_mul_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y Z : Ω → ℝ} (hY : MemLp Y 2 P)
    (hZ : MemLp Z 2 P) (hYZ : ∫ ω, Y ω * Z ω ∂P = 0) :
    eLpNorm Y 2 P ≤ eLpNorm (fun ω ↦ Y ω + Z ω) 2 P ∧
      eLpNorm Z 2 P ≤ eLpNorm (fun ω ↦ Y ω + Z ω) 2 P := by
  have hYZm : MemLp (fun ω ↦ Y ω + Z ω) 2 P := hY.add hZ
  have hsq : ∀ W : Ω → ℝ, MemLp W 2 P →
      eLpNorm W 2 P ^ 2 = ENNReal.ofReal (∫ ω, W ω ^ 2 ∂P) := fun W hW ↦ by
    rw [eLpNorm_two_sq_eq_lintegral hW.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hW.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have h1 : Integrable (fun ω ↦ Y ω ^ 2 + Z ω ^ 2) P := hY.integrable_sq.add hZ.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (Y ω * Z ω)) P := (hY.integrable_mul hZ).const_mul 2
  have hexp : ∫ ω, (Y ω + Z ω) ^ 2 ∂P = ∫ ω, Y ω ^ 2 ∂P + ∫ ω, Z ω ^ 2 ∂P := by
    have h3 : (fun ω ↦ (Y ω + Z ω) ^ 2) = fun ω ↦ (Y ω ^ 2 + Z ω ^ 2) + 2 * (Y ω * Z ω) := by
      funext ω
      ring
    rw [h3, integral_add h1 h2, integral_add hY.integrable_sq hZ.integrable_sq,
      integral_const_mul, hYZ, mul_zero, add_zero]
  have hY0 : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (Y ω)
  have hZ0 : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (Z ω)
  constructor
  · rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, hsq Y hY, hsq _ hYZm, hexp]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hZ0)
  · rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, hsq Z hZ, hsq _ hYZm, hexp]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hY0)

/-- **Fubini's theorem against a square integrable random variable, with an `L²` weight**: for
`ξ ∈ L²(P)`, `Y` square integrable on `[0, t] × Ω` and `H ∈ L²[0, t]`,
`E[ξ ∫_0^t H Y ds] = ∫_0^t H(s) E[ξ Y_s] ds`. -/
theorem integral_mul_integral_timeVolume_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P)
    {Y : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 t).prod P))
    {H : ℝ≥0 → ℝ} (hH : MemLp H 2 (timeVolume 0 t)) :
    ∫ ω, ξ ω * ∫ s, H s * Y s ω ∂(timeVolume 0 t) ∂P =
      ∫ s, H s * ∫ ω, ξ ω * Y s ω ∂P ∂(timeVolume 0 t) := by
  have hHξ : MemLp (fun z : ℝ≥0 × Ω ↦ H z.1 * ξ z.2) 2 ((timeVolume 0 t).prod P) := by
    have hm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ H z.1 * ξ z.2) ((timeVolume 0 t).prod P) :=
      hH.aestronglyMeasurable.comp_fst.mul hξ.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq hm]
    simpa [mul_pow] using hH.integrable_sq.mul_prod hξ.integrable_sq
  have hprod : Integrable (fun z : ℝ≥0 × Ω ↦ H z.1 * (ξ z.2 * Y z.1 z.2))
      ((timeVolume 0 t).prod P) := by
    refine (hHξ.integrable_mul hY).congr (ae_of_all _ fun z ↦ ?_)
    change H z.1 * ξ z.2 * Y z.1 z.2 = _
    ring
  have hswap := hprod.swap
  have heq : ∀ ω, ξ ω * ∫ s, H s * Y s ω ∂(timeVolume 0 t) =
      ∫ s, H s * (ξ ω * Y s ω) ∂(timeVolume 0 t) := by
    intro ω
    rw [← integral_const_mul]
    congr 1
    funext s
    ring
  simp_rw [heq]
  rw [integral_integral_swap (f := fun ω s ↦ H s * (ξ ω * Y s ω)) hswap]
  congr 1
  funext s
  exact integral_const_mul _ _

/-- **The integral of a deterministic integrand against `V` is orthogonal to the state**: in the
linear filtering problem, for `g ∈ L²[0, T]`, `E[(∫_0^T g dV) X_t] = 0` for every `t`. -/
theorem IsLinearFilteringProblem.integral_itoIntegral_mul_state_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (timeVolume 0 T)) (t : ℝ≥0) :
    ∫ ω, itoIntegral V ℱ P 0 T (fun s _ ↦ g s) ω * X t ω ∂P = 0 := by
  have hV := h.isFilteredPreBrownianReal_V
  have hU := h.isFilteredPreBrownianReal_U
  -- `X_0` and every `U_s` are orthogonal to every `V_r`, by independence, as `E[V_r] = 0`
  have hX0V : ∀ r ≤ T, ∫ ω, X 0 ω * V r ω ∂P = 0 := by
    intro r _
    have hφ : Measurable fun w : Fin 1 → EuclideanSpace ℝ (Fin 2) ↦ w 0 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.comp
        (measurable_pi_apply 0)
    have hind : X 0 ⟂ᵢ[P] V r :=
      (h.brownian.indepFun_initial (h.system.adapted 0) ![r]).comp measurable_id hφ
    rw [hind.integral_fun_mul_eq_mul_integral (h.memLp_state 0).aestronglyMeasurable
      (hV.aemeasurable r).aestronglyMeasurable, hV.integral_eval r, mul_zero]
  have hUV : ∀ s, ∀ r ≤ T, ∫ ω, U s ω * V r ω ∂P = 0 := by
    intro s r _
    have hind : U s ⟂ᵢ[P] V r :=
      (h.brownian.iIndepFun_coord.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp
        (measurable_pi_apply s) (measurable_pi_apply r)
    rw [hind.integral_fun_mul_eq_mul_integral (hU.aemeasurable s).aestronglyMeasurable
      (hV.aemeasurable r).aestronglyMeasurable, hV.integral_eval r, mul_zero]
  refine h.integral_mul_state_eq_zero (Lp.memLp _) ?_ (fun s ↦ ?_) t
  · refine Eq.trans ?_ (integral_mul_itoIntegral_eq_zero_of_forall hV hg (h.memLp_state 0) hX0V)
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
  · refine Eq.trans ?_ (integral_mul_itoIntegral_eq_zero_of_forall hV hg
      (hU.isGaussianProcess.hasGaussianLaw_eval s).memLp_two (hUV s))
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)

/-- **The drift part of `∫_0^T f dZ`**: in the linear filtering problem there is a constant `K`
such that, for every measurable `f`, the time integral `ω ↦ ∫_0^T f G X(ω) dt` is measurable, with
`‖∫_0^T f G X dt‖_{L²(P)} ≤ K ‖f‖_{L²[0, T]}`. -/
private lemma IsLinearFilteringProblem.exists_eLpNorm_integral_mul_state_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ f : ℝ≥0 → ℝ, Measurable f →
      Measurable (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) ∧
        eLpNorm (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P ≤
          K * eLpNorm f 2 (timeVolume 0 T) := by
  obtain ⟨M, hM⟩ := h.bounded T
  have hX := h.memLp_uncurry_state T
  refine ⟨(ENNReal.ofReal M * eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P)).toNNReal,
    fun f hfm ↦ ?_⟩
  have hH : Measurable fun t ↦ f t * G t := hfm.mul h.measurable_G
  have hfm' : Measurable fun z : ℝ≥0 × Ω ↦ f z.1 * G z.1 * X z.1 z.2 :=
    (hH.comp measurable_fst).mul h.system.measurable
  refine ⟨(StronglyMeasurable.integral_prod_left (μ := timeVolume 0 T)
    (f := fun t ω ↦ f t * G t * X t ω) hfm'.stronglyMeasurable).measurable, ?_⟩
  have hfG : eLpNorm (fun t ↦ f t * G t) 2 (timeVolume 0 T) ≤
      ENNReal.ofReal M * eLpNorm f 2 (timeVolume 0 T) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hH.aestronglyMeasurable ?_ 2
    filter_upwards [ae_mem_Icc_timeVolume_bounds T] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM t ht.2).2.2.1 (abs_nonneg _)
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX.eLpNorm_ne_top)]
  calc eLpNorm (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P
      ≤ eLpNorm (fun t ↦ f t * G t) 2 (timeVolume 0 T) *
          eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P) :=
        eLpNorm_integral_mul_le hH h.system.measurable
    _ ≤ ENNReal.ofReal M * eLpNorm f 2 (timeVolume 0 T) *
          eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P) := by gcongr
    _ = ENNReal.ofReal M * eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P) *
          eLpNorm f 2 (timeVolume 0 T) := by ring

/-- In the linear filtering problem, for a measurable `f ∈ L²[0, T]`, the integrand `f D` of the
noise part of `∫_0^T f dZ` is in `L²[0, T]`. -/
private lemma IsLinearFilteringProblem.memLp_mul_D {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    MemLp (fun t ↦ f t * D t) 2 (timeVolume 0 T) := by
  obtain ⟨M, hM⟩ := h.bounded T
  refine hf.of_le_mul (c := M) (hfm.mul h.measurable_D).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_timeVolume_bounds T] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM t ht.2).2.2.2 (abs_nonneg _)

/-- In the linear filtering problem, the integral `∫_0^T f dZ` of a measurable deterministic
`f ∈ L²[0, T]` against the observations is square integrable. -/
theorem IsLinearFilteringProblem.memLp_observationIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    MemLp (observationIntegral X V G D ℱ P T f) 2 P := by
  obtain ⟨K, hK⟩ := h.exists_eLpNorm_integral_mul_state_le T
  have hA : MemLp (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P :=
    memLp_iff.2 ((hK f hfm).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top))
  exact hA.add (Lp.memLp _)

/-- **The upper half of (6.2.11)**: in the linear filtering problem there is a constant `K` with
`‖∫_0^T f dZ‖_{L²(P)} ≤ K ‖f‖_{L²[0, T]}` for every measurable deterministic `f ∈ L²[0, T]`. -/
theorem IsLinearFilteringProblem.exists_eLpNorm_observationIntegral_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ f : ℝ≥0 → ℝ, Measurable f → MemLp f 2 (timeVolume 0 T) →
      eLpNorm (observationIntegral X V G D ℱ P T f) 2 P ≤ K * eLpNorm f 2 (timeVolume 0 T) := by
  obtain ⟨K₁, hK₁⟩ := h.exists_eLpNorm_integral_mul_state_le T
  obtain ⟨M, hM⟩ := h.bounded T
  refine ⟨K₁ + M.toNNReal, fun f hfm hf ↦ ?_⟩
  have hgm : Measurable fun t ↦ f t * D t := hfm.mul h.measurable_D
  have hgle : eLpNorm (fun t ↦ f t * D t) 2 (timeVolume 0 T) ≤
      ENNReal.ofReal M * eLpNorm f 2 (timeVolume 0 T) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hgm.aestronglyMeasurable ?_ 2
    filter_upwards [ae_mem_Icc_timeVolume_bounds T] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM t ht.2).2.2.2 (abs_nonneg _)
  have hI := eLpNorm_itoIntegral_deterministic h.isFilteredPreBrownianReal_V hgm
    (h.memLp_mul_D hfm hf)
  have hJ : observationIntegral X V G D ℱ P T f =
      (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) +
        ⇑(itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t)) := rfl
  rw [hJ]
  calc eLpNorm ((fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) +
        ⇑(itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t))) 2 P
      ≤ eLpNorm (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P +
          eLpNorm (itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t)) 2 P := eLpNorm_add_le one_le_two
    _ ≤ K₁ * eLpNorm f 2 (timeVolume 0 T) + ENNReal.ofReal M * eLpNorm f 2 (timeVolume 0 T) := by
        rw [hI]
        exact add_le_add (hK₁ f hfm).2 hgle
    _ = ↑(K₁ + M.toNNReal) * eLpNorm f 2 (timeVolume 0 T) := by
        rw [ENNReal.coe_add, add_mul]
        rfl

/-- **The lower half of (6.2.11)**: in the linear filtering problem there is a constant `K` such
that `|c| ≤ K ‖c + ∫_0^T f dZ‖_{L²(P)}` and `‖f‖_{L²[0, T]} ≤ K ‖c + ∫_0^T f dZ‖_{L²(P)}` for every
constant `c` and every measurable deterministic `f ∈ L²[0, T]`. -/
theorem IsLinearFilteringProblem.exists_le_eLpNorm_const_add_observationIntegral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ (c : ℝ) (f : ℝ≥0 → ℝ), Measurable f → MemLp f 2 (timeVolume 0 T) →
      ‖c‖ₑ ≤ K * eLpNorm (fun ω ↦ c + observationIntegral X V G D ℱ P T f ω) 2 P ∧
        eLpNorm f 2 (timeVolume 0 T) ≤
          K * eLpNorm (fun ω ↦ c + observationIntegral X V G D ℱ P T f ω) 2 P := by
  obtain ⟨K₁, hK₁⟩ := h.exists_eLpNorm_integral_mul_state_le T
  obtain ⟨δ, hδ, hδD⟩ := h.bounded_away_D T
  have hV := h.isFilteredPreBrownianReal_V
  refine ⟨1 + δ⁻¹.toNNReal + K₁ * δ⁻¹.toNNReal, fun c f hfm hf ↦ ?_⟩
  obtain ⟨hAm, hA⟩ := hK₁ f hfm
  have hgm : Measurable fun t ↦ f t * D t := hfm.mul h.measurable_D
  have hg := h.memLp_mul_D hfm hf
  have hI := eLpNorm_itoIntegral_deterministic hV hgm hg
  have hIL := Lp.memLp (itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t))
  have hAL : MemLp (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P :=
    memLp_iff.2 (hA.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top))
  have hW : MemLp (fun ω ↦ c + ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P :=
    (memLp_const c).add hAL
  -- the noise part has mean zero
  have hEI : ∫ ω, itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω ∂P = 0 := by
    obtain ⟨hm, ha, hL⟩ := memV_of_deterministic_bounds (ℱ := ℱ) (P := P) hgm hg
    exact integral_itoIntegral hV hm ha hL
  -- the drift part is orthogonal to the noise part
  have hEAI : ∫ ω, (∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) *
      itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω ∂P = 0 := by
    obtain ⟨M, hM⟩ := h.bounded T
    have hfG : MemLp (fun t ↦ f t * G t) 2 (timeVolume 0 T) := by
      refine hf.of_le_mul (c := M) (hfm.mul h.measurable_G).aestronglyMeasurable ?_
      filter_upwards [ae_mem_Icc_timeVolume_bounds T] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM t ht.2).2.2.1 (abs_nonneg _)
    calc ∫ ω, (∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) *
          itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω ∂P
        = ∫ ω, itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω *
            ∫ t, f t * G t * X t ω ∂(timeVolume 0 T) ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
      _ = ∫ s, f s * G s * ∫ ω, itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω * X s ω ∂P
            ∂(timeVolume 0 T) :=
          integral_mul_integral_timeVolume_of_memLp hIL (h.memLp_uncurry_state T) hfG
      _ = 0 := by simp [h.integral_itoIntegral_mul_state_eq_zero hg]
  have hWI : ∫ ω, (c + ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) *
      itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω ∂P = 0 := by
    have h1 : Integrable (fun ω ↦ c * itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω) P :=
      (hIL.integrable one_le_two).const_mul c
    have h2 : Integrable (fun ω ↦ (∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) *
        itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω) P := hAL.integrable_mul hIL
    calc ∫ ω, (c + ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) *
          itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω ∂P
        = ∫ ω, (c * itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω +
            (∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) *
              itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω) ∂P := by
          congr 1
          funext ω
          ring
      _ = 0 := by rw [integral_add h1 h2, integral_const_mul, hEI, hEAI, mul_zero, add_zero]
  obtain ⟨hWle, hIle⟩ := eLpNorm_le_eLpNorm_add_of_integral_mul_eq_zero hW hIL hWI
  have hYeq : (fun ω ↦ c + observationIntegral X V G D ℱ P T f ω) =
      fun ω ↦ c + (∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) +
        itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω := by
    funext ω
    simp only [observationIntegral]
    ring
  rw [hYeq]
  -- `‖f‖ ≤ δ⁻¹ ‖f D‖ = δ⁻¹ ‖∫_0^T f D dV‖ ≤ δ⁻¹ ‖c + ∫_0^T f dZ‖`
  have hf_le : eLpNorm f 2 (timeVolume 0 T) ≤
      ENNReal.ofReal δ⁻¹ * eLpNorm (fun t ↦ f t * D t) 2 (timeVolume 0 T) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm.aestronglyMeasurable ?_ 2
    filter_upwards [ae_mem_Icc_timeVolume_bounds T] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ← div_eq_inv_mul, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left (hδD t ht.2) (abs_nonneg _)
  rw [hI] at hIle
  have hfY := hf_le.trans (mul_le_mul_right hIle _)
  -- `|c| ≤ ‖c + ∫_0^T f G X dt‖ + ‖∫_0^T f G X dt‖`
  have hc : ‖c‖ₑ ≤ eLpNorm (fun ω ↦ c + ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P +
      eLpNorm (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P := by
    have h1 : eLpNorm (fun _ : Ω ↦ c) 2 P = ‖c‖ₑ := by
      rw [eLpNorm_const c two_ne_zero (IsProbabilityMeasure.ne_zero P)]
      simp
    rw [← h1]
    calc eLpNorm (fun _ : Ω ↦ c) 2 P =
          eLpNorm ((fun ω ↦ c + ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) -
            fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P := by
          congr 1
          funext ω
          simp
      _ ≤ _ := eLpNorm_sub_le one_le_two
  have hK : ((1 + δ⁻¹.toNNReal + K₁ * δ⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) =
      1 + ENNReal.ofReal δ⁻¹ + K₁ * ENNReal.ofReal δ⁻¹ := by
    rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one]
    rfl
  rw [hK]
  constructor
  · calc ‖c‖ₑ ≤ eLpNorm (fun ω ↦ c + ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P +
          eLpNorm (fun ω ↦ ∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) 2 P := hc
      _ ≤ eLpNorm (fun ω ↦ c + (∫ t, f t * G t * X t ω ∂(timeVolume 0 T)) +
            itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω) 2 P +
          K₁ * (ENNReal.ofReal δ⁻¹ * eLpNorm (fun ω ↦ c + (∫ t, f t * G t * X t ω
            ∂(timeVolume 0 T)) + itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω) 2 P) :=
          add_le_add hWle (hA.trans (mul_le_mul_right hfY _))
      _ = (1 + K₁ * ENNReal.ofReal δ⁻¹) * eLpNorm (fun ω ↦ c + (∫ t, f t * G t * X t ω
            ∂(timeVolume 0 T)) + itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω) 2 P := by ring
      _ ≤ _ := by gcongr; exact le_self_add
  · refine hfY.trans ?_
    gcongr
    exact le_add_right le_add_self

end AnalysisBase.Stochastic
