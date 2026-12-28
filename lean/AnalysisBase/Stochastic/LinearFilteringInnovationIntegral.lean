/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegralInner
import AnalysisBase.Stochastic.LinearFilteringInnovationBasic

/-! # The integral of a deterministic function against the innovation process

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 6.2, Steps 3 to 5. In the
one-dimensional linear filtering problem the innovation process `N_t = Z_t - ∫_0^t G X̂ ds` is
`dN = G (X - X̂) dt + D dV` (6.2.13), where `X̂` is a version of the estimate
`X̂_s = P_{L(Z, s)}(X_s)`. So the integral `∫_0^T f dN` of a deterministic `f ∈ L²[0, T]` is
`∫_0^T f G (X - X̂) ds + ∫_0^T f D dV`, written out here as
`AnalysisBase.Stochastic.innovationIntegral`. With `f = 1` it is `N_T`, with `f = D⁻¹` the Brownian
motion `R_T` of Lemma 6.2.6, and with `f = G S / D²` the martingale part of the Kalman–Bucy filter.

It is `∫_0^T f dZ - ∫_0^T f G X̂ ds`, so it is a continuous linear function of `f` with values in
`L(Z, T)`, and its increments after `s` are orthogonal to `L(Z, s)`, as those of `N` are
(Lemma 6.2.5 (i)).

## Main definitions

* `AnalysisBase.Stochastic.innovationIntegral`: `∫_0^T f dN`.

## Main results

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblem`:

* `innovation_ae_eq_innovationIntegral`: `N_t = ∫_0^t 1 dN` almost surely (6.2.13).
* `memLp_innovationIntegral`, `exists_eLpNorm_innovationIntegral_le`,
  `innovationIntegral_const_mul_add_ae_eq`: `f ↦ ∫_0^T f dN` is linear and continuous from
  `L²[0, T]` to `L²(P)`.
* `innovationIntegral_indicator_Iio_ae_eq`: `∫_0^T 1_{[0, b)} f dN = ∫_0^b f dN` for `b ≤ T`.
* `innovationIntegral_mem_linearClosedSpan`: `∫_0^T f dN ∈ L(Z, T)`.
* `integral_mul_innovationIntegral_sub_eq_zero`: `∫_0^t f dN - ∫_0^s f dN ⊥ L(Z, s)` for `s ≤ t`.
* `integral_innovationIntegral_eq_zero`: `E[∫_0^T f dN] = 0`. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The integral `∫_0^T f dN` against the innovation process** `dN = G (X - X̂) dt + D dV`
(6.2.13) of the linear filtering problem, for a deterministic integrand `f`:
`ω ↦ ∫_0^T f G (X(ω) - X̂(ω)) ds + (∫_0^T f D dV)(ω)`, with the Itô integral taken as an element of
`L²(P)`. It is `observationIntegral` with `X - X̂` in place of `X`. -/
noncomputable def innovationIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X Xhat V : ℝ≥0 → Ω → ℝ) (G D : ℝ≥0 → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (f : ℝ≥0 → ℝ) (ω : Ω) : ℝ :=
  ∫ s, f s * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 T) +
    itoIntegral V ℱ P 0 T (fun s _ ↦ f s * D s) ω

/-- **`∫_0^T f dN` depends only on the class of `f`**: if `f = g` almost everywhere on `[0, T]`,
then `∫_0^T f dN = ∫_0^T g dN`. -/
theorem innovationIntegral_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Xhat V : ℝ≥0 → Ω → ℝ} {G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {f g : ℝ≥0 → ℝ} (hfg : f =ᵐ[timeVolume 0 T] g) :
    innovationIntegral X Xhat V G D ℱ P T f = innovationIntegral X Xhat V G D ℱ P T g :=
  observationIntegral_congr_ae (X := fun s ω ↦ X s ω - Xhat s ω) hfg

/-! ### Time integrals and Itô integrals of deterministic integrands in `L²[0, T]` -/

section Helpers

/-- Almost every time of `timeVolume S T` lies in `[S, T]`. -/
private lemma ae_mem_Icc_timeVolume_innoInt (S T : ℝ≥0) : ∀ᵐ s ∂(timeVolume S T), s ∈ Icc S T :=
  ae_restrict_mem measurableSet_Icc

/-- Restricting `timeVolume 0 T` to `[0, b)`, for `b ≤ T`, gives `timeVolume 0 b`. (The same as the
private `timeVolume_restrict_Iio_obs` of
`AnalysisBase.Stochastic.LinearFilteringObservationSteps`.) -/
private lemma timeVolume_restrict_Iio_innoInt {b T : ℝ≥0} (hb : b ≤ T) :
    (timeVolume 0 T).restrict (Iio b) = timeVolume 0 b := by
  have h0 : Iio b = Ico 0 b := by
    ext t
    simp
  rw [timeVolume_eq_restrict le_rfl hb, h0]
  exact Measure.restrict_congr_set (Ico_ae_eq_Icc' (timeVolume_singleton 0 T b))

/-- If `|H| ≤ M` on `[0, T]`, then `‖f H‖_{L²[0, T]} ≤ M ‖f‖_{L²[0, T]}`. -/
private lemma eLpNorm_mul_le_innoInt {f H : ℝ≥0 → ℝ} {T : ℝ≥0} (hfm : Measurable f)
    (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ T, |H s| ≤ M) :
    eLpNorm (fun s ↦ f s * H s) 2 (timeVolume 0 T) ≤
      ENNReal.ofReal M * eLpNorm f 2 (timeVolume 0 T) := by
  have hm : Measurable fun s ↦ f s * H s := hfm.mul hH
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable ?_ 2
  filter_upwards [ae_mem_Icc_timeVolume_innoInt 0 T] with s hs
  rw [norm_mul, mul_comm M, Real.norm_eq_abs (H s)]
  exact mul_le_mul_of_nonneg_left (hHM s hs.2) (norm_nonneg _)

/-- A measurable `f ∈ L²[0, T]` times a measurable function bounded on `[0, T]` is in
`L²[0, T]`. -/
private lemma memLp_mul_innoInt {f H : ℝ≥0 → ℝ} {T : ℝ≥0} (hfm : Measurable f)
    (hf : MemLp f 2 (timeVolume 0 T)) (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ T, |H s| ≤ M) :
    MemLp (fun s ↦ f s * H s) 2 (timeVolume 0 T) :=
  memLp_iff.2 ((eLpNorm_mul_le_innoInt hfm hH hHM).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- `L(Y, s) ⊆ L(Y, t)` for `s ≤ t`. -/
private lemma linearClosedSpan_mono_innoInt (Y : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    linearClosedSpan Y P s ≤ linearClosedSpan Y P t :=
  Submodule.topologicalClosure_mono (Submodule.span_mono fun _ hW ↦
    hW.imp_right fun ⟨r, hr, hW⟩ ↦ ⟨r, hr.trans hst, hW⟩)

/-- The Itô integral of the zero process is `0`. (The same as the private `itoIntegral_zero_fun_obs`
of `AnalysisBase.Stochastic.LinearFilteringObservationSteps`.) -/
private lemma itoIntegral_zero_fun_innoInt {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} :
    itoIntegral B ℱ P S T (fun _ _ ↦ 0) = 0 := by
  have h := itoIntegral_const_mul_add hB (S := S) (T := T) (f := fun _ _ ↦ (0 : ℝ))
    (g := fun _ _ ↦ (0 : ℝ)) measurable_const (fun _ ↦ measurable_const) MemLp.zero'
    measurable_const (fun _ ↦ measurable_const) MemLp.zero' 1
  simp only [mul_zero, add_zero, one_smul] at h
  simpa using h

variable [IsProbabilityMeasure P]

/-- For `H ∈ L²[0, T]` and `Y` square integrable on `[0, T] × Ω`, almost every path
`s ↦ H(s) Y_s(ω)` is integrable on `[0, T]`. -/
private lemma ae_integrable_mul_innoInt {Y : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hH : MemLp H 2 (timeVolume 0 T))
    (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 T).prod P)) :
    ∀ᵐ ω ∂P, Integrable (fun s ↦ H s * Y s ω) (timeVolume 0 T) := by
  have hprod : Integrable ((fun p : ℝ≥0 × Ω ↦ H p.1) * Function.uncurry Y)
      ((timeVolume 0 T).prod P) :=
    (hH.comp_measurePreserving measurePreserving_fst).integrable_mul hY
  filter_upwards [hprod.prod_left_ae] with ω hω
  exact hω

/-- For a measurable `H ∈ L²[0, T]` and `Y` jointly measurable and square integrable on
`[0, T] × Ω`, the time integral `ω ↦ ∫_0^T H(s) Y_s(ω) ds` is in `L²(P)`. -/
private lemma memLp_integral_mul_innoInt {Y : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hHm : Measurable H) (hH : MemLp H 2 (timeVolume 0 T))
    (hYm : Measurable (Function.uncurry Y))
    (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 T).prod P)) :
    MemLp (fun ω ↦ ∫ s, H s * Y s ω ∂(timeVolume 0 T)) 2 P :=
  memLp_iff.2 ((eLpNorm_integral_mul_le hHm hYm).trans_lt
    (ENNReal.mul_lt_top hH.eLpNorm_lt_top hY.eLpNorm_lt_top))

/-- A deterministic integrand `(t, ω) ↦ g t` with `g ∈ L²[0, T]` measurable is in `V(0, T)`: it is
jointly measurable, adapted, and square integrable on `[0, T] × Ω`. (The same as the private
`memV_of_deterministic_obs` of `AnalysisBase.Stochastic.LinearFilteringObservationSteps`.) -/
private lemma memV_of_deterministic_innoInt {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    Measurable (Function.uncurry fun t (_ : Ω) ↦ g t) ∧ Adapted ℱ (fun t (_ : Ω) ↦ g t) ∧
      MemLp (Function.uncurry fun t (_ : Ω) ↦ g t) 2 ((timeVolume 0 T).prod P) :=
  ⟨hgm.comp measurable_fst, fun _ ↦ measurable_const,
    hg.comp_measurePreserving measurePreserving_fst⟩

/-- **The Itô integral of a deterministic integrand stopped at `b`**: for a real Brownian motion `B`
for `ℱ`, `b ≤ T` and a measurable `g ∈ L²[0, T]`, `∫_0^T 1_{[0, b)} g dB = ∫_0^b g dB` in
`L²(P)`. -/
private lemma itoIntegral_indicator_Iio_innoInt {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianReal B ℱ P) {b T : ℝ≥0} (hb : b ≤ T) {g : ℝ≥0 → ℝ}
    (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    itoIntegral B ℱ P 0 T (fun s _ ↦ (Iio b).indicator g s) =
      itoIntegral B ℱ P 0 b (fun s _ ↦ g s) := by
  -- on `[0, b]` the integrand is `g` up to a null set
  have h0b : itoIntegral B ℱ P 0 b (fun s _ ↦ (Iio b).indicator g s) =
      itoIntegral B ℱ P 0 b (fun s _ ↦ g s) := by
    have hae : (Iio b).indicator g =ᵐ[timeVolume 0 b] g := by
      rw [← timeVolume_restrict_Iio_innoInt hb]
      exact indicator_ae_eq_restrict measurableSet_Iio.nullMeasurableSet
    exact itoIntegral_congr_ae ((Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 b)
      (ν := P)).ae_eq_comp hae)
  -- on `[b, T]` it is `0`
  have hbT : itoIntegral B ℱ P b T (fun s _ ↦ (Iio b).indicator g s) = 0 := by
    have hae : (Iio b).indicator g =ᵐ[timeVolume b T] fun _ ↦ 0 := by
      filter_upwards [ae_mem_Icc_timeVolume_innoInt b T] with s hs
      exact indicator_of_notMem (not_lt.2 hs.1) _
    rw [itoIntegral_congr_ae (f := fun s _ ↦ (Iio b).indicator g s) (g := fun _ _ ↦ 0)
      ((Measure.quasiMeasurePreserving_fst (μ := timeVolume b T) (ν := P)).ae_eq_comp hae),
      itoIntegral_zero_fun_innoInt hB]
  rcases (zero_le : (0 : ℝ≥0) ≤ b).lt_or_eq with h0 | rfl
  · rcases hb.lt_or_eq with hlt | rfl
    · obtain ⟨hm, ha, hL⟩ := memV_of_deterministic_innoInt (ℱ := ℱ) (P := P)
        (hgm.indicator (measurableSet_Iio (a := b)))
        (hg.indicator (measurableSet_Iio (a := b)).nullMeasurableSet)
      rw [itoIntegral_add_itoIntegral hB h0 hlt hm ha hL, h0b, hbT, add_zero]
    · exact h0b
  · rw [hbT, itoIntegral_self]

end Helpers

/-! ### The integral `∫ f dN` in the linear filtering problem -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {Xhat : ℝ≥0 → Ω → ℝ}

/-- The error `X - X̂` of the estimate is square integrable on `[0, T] × Ω`. -/
private lemma IsLinearFilteringProblem.memLp_uncurry_error_innoInt
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (T : ℝ≥0) :
    MemLp (Function.uncurry fun s ω ↦ X s ω - Xhat s ω) 2 ((timeVolume 0 T).prod P) :=
  (h.memLp_uncurry_state T).sub (h.memLp_uncurry_estimate hXhat T)

omit [IsProbabilityMeasure P] in
/-- In the linear filtering problem, `f G ∈ L²[0, T]` for a measurable `f ∈ L²[0, T]`. -/
private lemma IsLinearFilteringProblem.memLp_mul_G_innoInt
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    MemLp (fun s ↦ f s * G s) 2 (timeVolume 0 T) := by
  obtain ⟨M, hM⟩ := h.bounded T
  exact memLp_mul_innoInt hfm hf h.measurable_G fun s hs ↦ (hM s hs).2.2.1

omit [IsProbabilityMeasure P] in
/-- In the linear filtering problem, `f D ∈ L²[0, T]` for a measurable `f ∈ L²[0, T]`. -/
private lemma IsLinearFilteringProblem.memLp_mul_D_innoInt
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    MemLp (fun s ↦ f s * D s) 2 (timeVolume 0 T) := by
  obtain ⟨M, hM⟩ := h.bounded T
  exact memLp_mul_innoInt hfm hf h.measurable_D fun s hs ↦ (hM s hs).2.2.2

/-- **`∫ f dN = ∫ f dZ - ∫ f G X̂ ds`**: in the linear filtering problem, for a measurable
deterministic `f ∈ L²[0, T]`, almost surely. -/
theorem IsLinearFilteringProblem.innovationIntegral_ae_eq_sub
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    innovationIntegral X Xhat V G D ℱ P T f =ᵐ[P] fun ω ↦
      observationIntegral X V G D ℱ P T f ω - ∫ s, f s * G s * Xhat s ω ∂(timeVolume 0 T) := by
  have hfG := h.memLp_mul_G_innoInt hfm hf
  filter_upwards [ae_integrable_mul_innoInt hfG (h.memLp_uncurry_state T),
    ae_integrable_mul_innoInt hfG (h.memLp_uncurry_estimate hXhat T)] with ω h1 h2
  simp only [innovationIntegral, observationIntegral, mul_sub]
  rw [integral_sub h1 h2]
  ring

/-- **The innovation process as an Itô process** (Øksendal (6.2.13)): in the linear filtering
problem, `N_t = ∫_0^t 1 dN`, that is `∫_0^t G (X - X̂) ds + ∫_0^t D dV`, almost surely. -/
theorem IsLinearFilteringProblem.innovation_ae_eq_innovationIntegral
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (t : ℝ≥0) :
    innovation Z Xhat G t =ᵐ[P] innovationIntegral X Xhat V G D ℱ P t (fun _ ↦ 1) := by
  filter_upwards [h.observation_ae_eq t, h.innovationIntegral_ae_eq_sub hXhat (T := t)
    (f := fun _ ↦ 1) measurable_const (memLp_const 1)] with ω hZ hJ
  rw [hJ]
  simp only [innovation, observationIntegral, one_mul, hZ]

/-- In the linear filtering problem, the integral `∫_0^T f dN` of a measurable deterministic
`f ∈ L²[0, T]` against the innovation process is square integrable. -/
theorem IsLinearFilteringProblem.memLp_innovationIntegral
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    MemLp (innovationIntegral X Xhat V G D ℱ P T f) 2 P := by
  have hA : MemLp (fun ω ↦ ∫ s, f s * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 T)) 2 P :=
    memLp_integral_mul_innoInt (hfm.mul h.measurable_G) (h.memLp_mul_G_innoInt hfm hf)
      (h.system.measurable.sub hXhat.measurable) (h.memLp_uncurry_error_innoInt hXhat T)
  exact hA.add (Lp.memLp (itoIntegral V ℱ P 0 T fun s _ ↦ f s * D s))

/-- **Continuity of `f ↦ ∫_0^T f dN`**: in the linear filtering problem there is a constant `K` with
`‖∫_0^T f dN‖_{L²(P)} ≤ K ‖f‖_{L²[0, T]}` for every measurable deterministic `f ∈ L²[0, T]`. -/
theorem IsLinearFilteringProblem.exists_eLpNorm_innovationIntegral_le
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (T : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ f : ℝ≥0 → ℝ, Measurable f → MemLp f 2 (timeVolume 0 T) →
      eLpNorm (innovationIntegral X Xhat V G D ℱ P T f) 2 P ≤ K * eLpNorm f 2 (timeVolume 0 T) := by
  obtain ⟨K₁, hK₁⟩ := h.exists_eLpNorm_observationIntegral_le T
  obtain ⟨M, hM⟩ := h.bounded T
  have hfin : ENNReal.ofReal M * eLpNorm (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.memLp_uncurry_estimate hXhat T).eLpNorm_ne_top
  refine ⟨K₁ + (ENNReal.ofReal M *
    eLpNorm (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P)).toNNReal, fun f hfm hf ↦ ?_⟩
  rw [eLpNorm_congr_ae (h.innovationIntegral_ae_eq_sub hXhat hfm hf), ENNReal.coe_add,
    ENNReal.coe_toNNReal hfin, add_mul]
  refine (eLpNorm_sub_le (f := observationIntegral X V G D ℱ P T f) one_le_two).trans
    (add_le_add (hK₁ f hfm hf) ?_)
  calc eLpNorm (fun ω ↦ ∫ s, f s * G s * Xhat s ω ∂(timeVolume 0 T)) 2 P
      ≤ eLpNorm (fun s ↦ f s * G s) 2 (timeVolume 0 T) *
          eLpNorm (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P) :=
        eLpNorm_integral_mul_le (hfm.mul h.measurable_G) hXhat.measurable
    _ ≤ ENNReal.ofReal M * eLpNorm f 2 (timeVolume 0 T) *
          eLpNorm (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P) := by
        gcongr
        exact eLpNorm_mul_le_innoInt hfm h.measurable_G fun s hs ↦ (hM s hs).2.2.1
    _ = ENNReal.ofReal M * eLpNorm (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P) *
          eLpNorm f 2 (timeVolume 0 T) := by ring

/-- **Linearity of `f ↦ ∫_0^T f dN`**: in the linear filtering problem, for measurable deterministic
`f, g ∈ L²[0, T]` and a constant `c`, `∫_0^T (c f + g) dN = c ∫_0^T f dN + ∫_0^T g dN` almost
surely. -/
theorem IsLinearFilteringProblem.innovationIntegral_const_mul_add_ae_eq
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {f g : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T))
    (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) (c : ℝ) :
    innovationIntegral X Xhat V G D ℱ P T (fun s ↦ c * f s + g s) =ᵐ[P] fun ω ↦
      c * innovationIntegral X Xhat V G D ℱ P T f ω +
        innovationIntegral X Xhat V G D ℱ P T g ω := by
  have hcfm : Measurable fun s ↦ c * f s := hfm.const_mul c
  have hcf : MemLp (fun s ↦ c * f s) 2 (timeVolume 0 T) := hf.const_mul c
  have hXh := h.memLp_uncurry_estimate hXhat T
  filter_upwards [h.innovationIntegral_ae_eq_sub hXhat (f := fun s ↦ c * f s + g s)
      (hcfm.add hgm) (hcf.add hg),
    h.innovationIntegral_ae_eq_sub hXhat hfm hf, h.innovationIntegral_ae_eq_sub hXhat hgm hg,
    h.observationIntegral_add hcfm hcf hgm hg, h.observationIntegral_const_mul hfm hf c,
    ae_integrable_mul_innoInt (h.memLp_mul_G_innoInt hfm hf) hXh,
    ae_integrable_mul_innoInt (h.memLp_mul_G_innoInt hgm hg) hXh] with ω h1 h2 h3 h4 h5 h6 h7
  have e : ∫ s, (c * f s + g s) * G s * Xhat s ω ∂(timeVolume 0 T) =
      c * ∫ s, f s * G s * Xhat s ω ∂(timeVolume 0 T) +
        ∫ s, g s * G s * Xhat s ω ∂(timeVolume 0 T) := by
    rw [← integral_const_mul, ← integral_add (h6.const_mul c) h7]
    congr 1
    funext s
    ring
  rw [h1, h2, h3, h4, h5, e]
  ring

/-- **Restriction to `[0, b)`**: in the linear filtering problem, for `b ≤ T` and a measurable
deterministic `f ∈ L²[0, T]`, `∫_0^T 1_{[0, b)} f dN = ∫_0^b f dN` almost surely. -/
theorem IsLinearFilteringProblem.innovationIntegral_indicator_Iio_ae_eq
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T b : ℝ≥0}
    (hb : b ≤ T) {f : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    innovationIntegral X Xhat V G D ℱ P T ((Iio b).indicator f) =ᵐ[P]
      innovationIntegral X Xhat V G D ℱ P b f := by
  have hI : itoIntegral V ℱ P 0 T (fun s _ ↦ (Iio b).indicator f s * D s) =
      itoIntegral V ℱ P 0 b (fun s _ ↦ f s * D s) := by
    rw [← itoIntegral_indicator_Iio_innoInt (g := fun s ↦ f s * D s)
      h.isFilteredPreBrownianReal_V hb (hfm.mul h.measurable_D) (h.memLp_mul_D_innoInt hfm hf)]
    simp only [Set.indicator_mul_left]
  refine ae_of_all _ fun ω ↦ ?_
  have hdrift : ∫ s, (Iio b).indicator f s * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 T) =
      ∫ s, f s * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 b) := by
    rw [← timeVolume_restrict_Iio_innoInt hb, ← integral_indicator measurableSet_Iio]
    simp only [Set.indicator_mul_left]
  simp only [innovationIntegral]
  rw [hI, hdrift]

/-- **`∫_0^T f dN` lies in the closed span of the observations**: in the linear filtering problem,
for a measurable deterministic `f ∈ L²[0, T]`, the class of `∫_0^T f dN` in `L²(P)` lies in
`L(Z, T)`. -/
theorem IsLinearFilteringProblem.innovationIntegral_mem_linearClosedSpan
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    (h.memLp_innovationIntegral hXhat hfm hf).toLp (innovationIntegral X Xhat V G D ℱ P T f) ∈
      linearClosedSpan Z P T := by
  have hfG := h.memLp_mul_G_innoInt hfm hf
  have hXh := h.memLp_uncurry_estimate hXhat T
  have hobs := h.memLp_observationIntegral hfm hf
  -- `∫_0^T f dZ ∈ L(Z, T)`, by Lemma 6.2.4
  have hmem : hobs.toLp (observationIntegral X V G D ℱ P T f) ∈ linearClosedSpan Z P T :=
    (h.mem_closure_span_observations_iff T _).2 ⟨0, f, hf,
      hobs.coeFn_toLp.trans (ae_of_all _ fun ω ↦ (zero_add _).symm)⟩
  refine mem_topologicalClosure_span_iff.2 fun ξ hξ ↦ ?_
  have h1 : ∫ ω, ξ ω * observationIntegral X V G D ℱ P T f ω ∂P = 0 := by
    rw [← mem_topologicalClosure_span_iff.1 hmem ξ hξ]
    exact integral_congr_ae (hobs.coeFn_toLp.mono fun ω hω ↦ by simp only [hω])
  -- `E[ξ ∫_0^T f G X̂ ds] = ∫_0^T f G E[ξ X̂_s] ds = 0`, as `X̂_s ∈ L(Z, s) ⊆ L(Z, T)`
  have h2 : ∫ ω, ξ ω * ∫ s, f s * G s * Xhat s ω ∂(timeVolume 0 T) ∂P = 0 := by
    rw [integral_mul_integral_timeVolume_of_memLp (Lp.memLp ξ) hXh hfG]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hXhat.ae_memLp_and_orthogonal T, ae_mem_Icc_timeVolume_innoInt 0 T]
      with r hr hrT
    obtain ⟨-, -, -, ⟨W, hW, hWX⟩, -⟩ := hr
    have h0 := mem_topologicalClosure_span_iff.1 (linearClosedSpan_mono_innoInt Z hrT.2 hW) ξ hξ
    have hcongr : (fun ω ↦ ξ ω * W ω) =ᵐ[P] fun ω ↦ ξ ω * Xhat r ω :=
      hWX.mono fun ω hω ↦ by simp only [hω]
    rw [← integral_congr_ae hcongr, h0, mul_zero, Pi.zero_apply]
  have hi₁ : Integrable (fun ω ↦ ξ ω * observationIntegral X V G D ℱ P T f ω) P :=
    (Lp.memLp ξ).integrable_mul hobs
  have hi₂ : Integrable (fun ω ↦ ξ ω * ∫ s, f s * G s * Xhat s ω ∂(timeVolume 0 T)) P :=
    (Lp.memLp ξ).integrable_mul
      (memLp_integral_mul_innoInt (hfm.mul h.measurable_G) hfG hXhat.measurable hXh)
  calc ∫ ω, ξ ω * ((h.memLp_innovationIntegral hXhat hfm hf).toLp
        (innovationIntegral X Xhat V G D ℱ P T f) : Ω → ℝ) ω ∂P
      = ∫ ω, (ξ ω * observationIntegral X V G D ℱ P T f ω -
          ξ ω * ∫ s, f s * G s * Xhat s ω ∂(timeVolume 0 T)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [(h.memLp_innovationIntegral hXhat hfm hf).coeFn_toLp,
          h.innovationIntegral_ae_eq_sub hXhat hfm hf] with ω h3 h4
        rw [h3, h4, mul_sub]
    _ = 0 := by rw [integral_sub hi₁ hi₂, h1, h2, sub_zero]

/-- **The increments of `∫ f dN` are orthogonal to the past observations**: in the linear filtering
problem, for `s ≤ t`, a measurable deterministic `f ∈ L²[0, t]` and `Y ∈ L(Z, s)`,
`E[Y (∫_0^t f dN - ∫_0^s f dN)] = 0`. -/
theorem IsLinearFilteringProblem.integral_mul_innovationIntegral_sub_eq_zero
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {s t : ℝ≥0} (hst : s ≤ t) {f : ℝ≥0 → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 (timeVolume 0 t)) {Y : Lp ℝ 2 P} (hY : Y ∈ linearClosedSpan Z P s) :
    ∫ ω, Y ω * (innovationIntegral X Xhat V G D ℱ P t f ω -
      innovationIntegral X Xhat V G D ℱ P s f ω) ∂P = 0 := by
  -- the drift of the increment has the weight `1_{(s, ∞)} f G`
  have hφm : Measurable ((Ioi s).indicator f) := hfm.indicator measurableSet_Ioi
  have hφG := h.memLp_mul_G_innoInt hφm (hf.indicator measurableSet_Ioi.nullMeasurableSet)
  have he := h.memLp_uncurry_error_innoInt hXhat t
  have hinc : ∀ᵐ ω ∂P, innovationIntegral X Xhat V G D ℱ P t f ω -
      innovationIntegral X Xhat V G D ℱ P s f ω =
        ∫ r, (Ioi s).indicator f r * G r * (X r ω - Xhat r ω) ∂(timeVolume 0 t) +
          (itoIntegral V ℱ P 0 t (fun r _ ↦ f r * D r) ω -
            itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω) := by
    filter_upwards [ae_integrable_mul_innoInt (h.memLp_mul_G_innoInt hfm hf) he] with ω hω
    have e := integral_timeVolume_sub_integral_timeVolume hst hω
    simp only [Set.indicator_mul_left] at e
    simp only [innovationIntegral]
    linarith
  -- `E[Y (X_r - X̂_r)] = 0` for almost every `r > s`, as `Y ∈ L(Z, s) ⊆ L(Z, r)`
  have hdrift : ∫ ω, Y ω * ∫ r, (Ioi s).indicator f r * G r * (X r ω - Xhat r ω)
      ∂(timeVolume 0 t) ∂P = 0 := by
    rw [integral_mul_integral_timeVolume_of_memLp (Lp.memLp Y) he hφG]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hXhat.ae_memLp_and_orthogonal t] with r hr
    obtain ⟨-, -, -, -, horth⟩ := hr
    by_cases hsr : r ∈ Ioi s
    · rw [horth Y (linearClosedSpan_mono_innoInt Z (le_of_lt hsr) hY), mul_zero, Pi.zero_apply]
    · rw [Set.indicator_of_notMem hsr, zero_mul, zero_mul, Pi.zero_apply]
  -- `Y` is `ℱ_s`-measurable up to a null set
  have hnoise : ∫ ω, Y ω * (itoIntegral V ℱ P 0 t (fun r _ ↦ f r * D r) ω -
      itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω) ∂P = 0 := by
    obtain ⟨hm, ha, hL⟩ := memV_of_deterministic_innoInt (ℱ := ℱ) (P := P)
      (g := fun r ↦ f r * D r) (hfm.mul h.measurable_D) (h.memLp_mul_D_innoInt hfm hf)
    exact integral_mul_itoIntegral_sub_eq_zero h.isFilteredPreBrownianReal_V hm ha hst hL
      (aestronglyMeasurable_of_mem_linearClosedSpan h.observation.adapted hY) (Lp.memLp Y)
  have hi₁ : Integrable (fun ω ↦ Y ω * ∫ r, (Ioi s).indicator f r * G r * (X r ω - Xhat r ω)
      ∂(timeVolume 0 t)) P :=
    (Lp.memLp Y).integrable_mul (memLp_integral_mul_innoInt (hφm.mul h.measurable_G) hφG
      (h.system.measurable.sub hXhat.measurable) he)
  have hi₂ : Integrable (fun ω ↦ Y ω * (itoIntegral V ℱ P 0 t (fun r _ ↦ f r * D r) ω -
      itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω)) P :=
    (Lp.memLp Y).integrable_mul ((Lp.memLp _).sub (Lp.memLp _))
  calc ∫ ω, Y ω * (innovationIntegral X Xhat V G D ℱ P t f ω -
        innovationIntegral X Xhat V G D ℱ P s f ω) ∂P
      = ∫ ω, (Y ω * ∫ r, (Ioi s).indicator f r * G r * (X r ω - Xhat r ω) ∂(timeVolume 0 t) +
          Y ω * (itoIntegral V ℱ P 0 t (fun r _ ↦ f r * D r) ω -
            itoIntegral V ℱ P 0 s (fun r _ ↦ f r * D r) ω)) ∂P :=
        integral_congr_ae (hinc.mono fun ω hω ↦ by simp only [hω, mul_add])
    _ = 0 := by rw [integral_add hi₁ hi₂, hdrift, hnoise, add_zero]

/-- **`∫ f dN` has mean zero**: in the linear filtering problem, for a measurable deterministic
`f ∈ L²[0, T]`, `E[∫_0^T f dN] = 0`. -/
theorem IsLinearFilteringProblem.integral_innovationIntegral_eq_zero
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) :
    ∫ ω, innovationIntegral X Xhat V G D ℱ P T f ω ∂P = 0 := by
  -- the constant `1` is in `L(Z, 0)`, and `∫_0^0 f dN = 0`
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have hmem : h1.toLp _ ∈ linearClosedSpan Z P 0 :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl h1.coeFn_toLp))
  have h0 : timeVolume 0 0 = 0 :=
    Measure.measure_univ_eq_zero.1 (by rw [timeVolume_univ]; simp)
  rw [← h.integral_mul_innovationIntegral_sub_eq_zero hXhat zero_le hfm hf hmem]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with ω h2 h3
  rw [h2, one_mul]
  simp only [innovationIntegral, h0, integral_zero_measure, itoIntegral_self]
  rw [h3, Pi.zero_apply, add_zero, sub_zero]

end AnalysisBase.Stochastic
