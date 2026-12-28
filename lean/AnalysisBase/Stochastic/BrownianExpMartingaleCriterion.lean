/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion

/-!
# A martingale criterion for real Brownian motion

Groundwork for Øksendal, *Stochastic Differential Equations*, Example 5.3.2 and Theorem 8.4.2: an
Itô process `dY = v dB` with `v² = 1` is a Brownian motion. Itô's formula shows that for such a `Y`
started at `0` the processes `exp(u² t / 2) cos(u Y_t)` and `exp(u² t / 2) sin(u Y_t)` are
martingales for every real `u`. This file is the probabilistic half, with no Itô integral, a
criterion in the spirit of Lévy's characterization: an adapted process `Y` started at `0` for which
these processes are martingales is a real pre-Brownian motion for the filtration
(`IsFilteredPreBrownianReal`): it has the finite-dimensional laws of a Brownian motion started
at `0`, and each increment `Y_t - Y_s` is independent of `ℱ_s`. Continuity of the paths is not
part of the conclusion.

The proof has three steps. Fix `s ≤ t` and write `c(u) = exp(-u² (t - s) / 2)`.

* **The conditional characteristic function.** The martingale property gives
  `E[cos(u Y_t) | ℱ_s] = c(u) cos(u Y_s)` and `E[sin(u Y_t) | ℱ_s] = c(u) sin(u Y_s)`. Pulling
  out the bounded `ℱ_s`-measurable factors `cos(u Y_s)` and `sin(u Y_s)`, the subtraction
  formulas for `cos` and `sin` give `E[cos(u (Y_t - Y_s)) | ℱ_s] = c(u)` and
  `E[sin(u (Y_t - Y_s)) | ℱ_s] = 0`.
* **The law of the increment on each event of the past.** For `A ∈ ℱ_s`, the finite measure
  `P(A ∩ {Y_t - Y_s ∈ ·})` has the characteristic function `u ↦ c(u) P(A)`, that of
  `P(A) N(0, t - s)`, so `P(A ∩ {Y_t - Y_s ∈ E}) = P(A) N(0, t - s)(E)`
  (`MeasureTheory.Measure.ext_of_charFun`). With `A = Ω` this is the law `N(0, t - s)` of the
  increment, and then the identity says that the increment is independent of `ℱ_s`.
* **Brownian motion.** Increments independent of the past are independent: for
  `t₀ ≤ t₁ ≤ ⋯ ≤ tₙ`, each increment is independent of `ℱ_{t_k}`, which contains the earlier
  ones, and the product formula follows by adding a largest index at a time. A process with
  independent increments whose values have the laws `N(0, t)` is a pre-Brownian motion
  (`ProbabilityTheory.HasIndepIncrements.isPreBrownianReal_of_hasLaw`).

## Main results

* `AnalysisBase.Stochastic.hasIndepIncrements_of_indep_sub`: an adapted process whose increments
  `X_t - X_s` are independent of `ℱ_s` has independent increments.
* `AnalysisBase.Stochastic.isFilteredPreBrownianReal_of_indep_hasLaw`: an adapted real process
  started at `0` whose increments `Y_t - Y_s` have law `N(0, t - s)` and are independent of `ℱ_s`
  is a real pre-Brownian motion for `ℱ`.
* `AnalysisBase.Stochastic.condExp_cos_mul_sub_of_martingale`,
  `AnalysisBase.Stochastic.condExp_sin_mul_sub_of_martingale`: the conditional characteristic
  function of the increments, `E[cos(u (Y_t - Y_s)) | ℱ_s] = exp(-u² (t - s) / 2)` and
  `E[sin(u (Y_t - Y_s)) | ℱ_s] = 0`, when the processes above are martingales.
* `AnalysisBase.Stochastic.isFilteredPreBrownianReal_of_martingale_cos_sin`: the criterion, an
  adapted process `Y` started at `0` for which `exp(u² t / 2) cos(u Y_t)` and
  `exp(u² t / 2) sin(u Y_t)` are martingales for every `u` is a real pre-Brownian motion for `ℱ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Independent increments from independence of the past -/

/-- **Increments independent of the past are independent**: if `X` is adapted to `ℱ` and each
increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, then `X` has independent increments: for
`t₀ ≤ t₁ ≤ ⋯ ≤ tₙ` the increments `X_{t₁} - X_{t₀}, …, X_{tₙ} - X_{tₙ₋₁}` are independent. -/
theorem hasIndepIncrements_of_indep_sub {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι]
    [MeasurableSpace E] [Sub E] [MeasurableSub₂ E] {ℱ : Filtration ι mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → E} (hXa : Adapted ℱ X)
    (hX : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (ℱ s) P) :
    HasIndepIncrements X P := by
  intro n t ht
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  -- the `i`-th increment is measurable for `ℱ r` as soon as `t (i + 1) ≤ r`
  have hDm : ∀ (i : Fin n) (r : ι), t i.succ ≤ r →
      Measurable[ℱ r] (fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω) := fun i r hr ↦
    ((hXa _).mono (ℱ.mono hr) le_rfl).sub
      ((hXa _).mono (ℱ.mono ((ht (Fin.castSucc_le_succ i)).trans hr)) le_rfl)
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (hlt a h)
    have hsetsS : ∀ i ∈ S, MeasurableSet (sets i) := fun i hi ↦
      hsets i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert haS, ← ih hsetsS]
    -- the earlier increments are measurable for `ℱ (t a)`
    have hB : MeasurableSet[ℱ (t a.castSucc)]
        (⋂ i ∈ S, (fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦
        hDm i _ (ht (Fin.succ_le_castSucc_iff.2 (hlt i hi))) (hsetsS i hi)
    -- and the `a`-th increment is independent of `ℱ (t a)`
    exact (Indep_iff _ _ _).1 (hX (t a.castSucc) (t a.succ) (ht (Fin.castSucc_le_succ a))) _ _
      ⟨sets a, hsets a (Finset.mem_insert_self a S), rfl⟩ hB

/-- **Brownian motion from independent Gaussian increments**: if `Y` is adapted to `ℱ`, starts at
`0` almost surely, and each increment `Y t - Y s`, `s ≤ t`, has law `N(0, t - s)` and is
independent of `ℱ s`, then `Y` is a real pre-Brownian motion for `ℱ`. -/
theorem isFilteredPreBrownianReal_of_indep_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hYa : Adapted ℱ Y) (hY0 : Y 0 =ᵐ[P] 0)
    (hlaw : ∀ s t, s ≤ t → HasLaw (fun ω ↦ Y t ω - Y s ω) (gaussianReal 0 (t - s)) P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ Y t ω - Y s ω) inferInstance) (ℱ s) P) :
    IsFilteredPreBrownianReal Y ℱ P := by
  have hlaw0 : ∀ t, HasLaw (Y t) (gaussianReal 0 t) P := by
    intro t
    have h := hlaw 0 t zero_le
    rw [tsub_zero] at h
    refine h.congr ?_
    filter_upwards [hY0] with ω hω
    simp [hω]
  exact ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw hlaw0
    (hasIndepIncrements_of_indep_sub hYa hind), hYa, hind⟩

/-! ### The conditional characteristic function of the increments -/

/-- A measurable real function bounded by `1` is integrable for a finite measure. -/
private lemma integrable_of_abs_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) (h : ∀ ω, |f ω| ≤ 1) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by simpa using h ω)

/-- A product of two measurable real functions bounded by `1` is integrable for a finite
measure. -/
private lemma integrable_mul_of_abs_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ ω, |f ω| ≤ 1) (hg1 : ∀ ω, |g ω| ≤ 1) :
    Integrable (f * g) P :=
  integrable_of_abs_le_one (hf.mul hg) fun ω ↦ by
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul (hf1 ω) (hg1 ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- If `exp(u² t / 2) g(u Y_t)` is a martingale, then for `s ≤ t`,
`E[g(u Y_t) | ℱ_s] = exp(-u² (t - s) / 2) g(u Y_s)`. -/
private lemma condExp_comp_mul_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} {u : ℝ} {g : ℝ → ℝ}
    (h : Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * g (u * Y t ω)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ g (u * Y t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ Real.exp (-(u ^ 2 * ((t : ℝ) - s) / 2)) * g (u * Y s ω) := by
  set a := Real.exp (u ^ 2 * (t : ℝ) / 2) with ha
  have h1 : P[a • fun ω ↦ g (u * Y t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ Real.exp (u ^ 2 * (s : ℝ) / 2) * g (u * Y s ω) := h.condExp_ae_eq hst
  have hc : Real.exp (-(u ^ 2 * ((t : ℝ) - s) / 2)) * a = Real.exp (u ^ 2 * (s : ℝ) / 2) := by
    rw [ha, ← Real.exp_add]
    congr 1
    ring
  filter_upwards [h1, condExp_smul (μ := P) a (fun ω ↦ g (u * Y t ω)) (ℱ s)] with ω h1 h2
  rw [h2, Pi.smul_apply, smul_eq_mul, ← hc] at h1
  exact mul_left_cancel₀ (Real.exp_pos _).ne' (by rw [h1]; ring)

/-- **The conditional characteristic function, cosine part**: if `Y` is adapted to `ℱ` and the
processes `exp(u² t / 2) cos(u Y_t)` and `exp(u² t / 2) sin(u Y_t)` are martingales, then for
`s ≤ t`, `E[cos(u (Y_t - Y_s)) | ℱ_s] = exp(-u² (t - s) / 2)`. -/
theorem condExp_cos_mul_sub_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hYa : Adapted ℱ Y) {u : ℝ}
    (hcos : Martingale
      (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.cos (u * Y t ω)) ℱ P)
    (hsin : Martingale
      (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.sin (u * Y t ω)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ Real.cos (u * (Y t ω - Y s ω)) | ℱ s] =ᵐ[P]
      fun _ ↦ Real.exp (-(u ^ 2 * ((t : ℝ) - s) / 2)) := by
  set c := Real.exp (-(u ^ 2 * ((t : ℝ) - s) / 2))
  have hYm : ∀ r, Measurable (Y r) := fun r ↦ (hYa r).mono (ℱ.le r) le_rfl
  have hcm : ∀ r, Measurable fun ω ↦ Real.cos (u * Y r ω) := fun r ↦ ((hYm r).const_mul u).cos
  have hsm : ∀ r, Measurable fun ω ↦ Real.sin (u * Y r ω) := fun r ↦ ((hYm r).const_mul u).sin
  have hc1 : ∀ r (ω : Ω), |Real.cos (u * Y r ω)| ≤ 1 := fun _ _ ↦ Real.abs_cos_le_one _
  have hs1 : ∀ r (ω : Ω), |Real.sin (u * Y r ω)| ≤ 1 := fun _ _ ↦ Real.abs_sin_le_one _
  have hcc := integrable_mul_of_abs_le_one (P := P) (hcm s) (hcm t) (hc1 s) (hc1 t)
  have hss := integrable_mul_of_abs_le_one (P := P) (hsm s) (hsm t) (hs1 s) (hs1 t)
  have hsplit : (fun ω ↦ Real.cos (u * (Y t ω - Y s ω))) =
      ((fun ω ↦ Real.cos (u * Y s ω)) * fun ω ↦ Real.cos (u * Y t ω)) +
        ((fun ω ↦ Real.sin (u * Y s ω)) * fun ω ↦ Real.sin (u * Y t ω)) := by
    funext ω
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [mul_sub, Real.cos_sub]
    ring
  rw [hsplit]
  filter_upwards [condExp_add hcc hss (ℱ s),
    condExp_mul_of_stronglyMeasurable_left ((hYa s).const_mul u).cos.stronglyMeasurable hcc
      (integrable_of_abs_le_one (hcm t) (hc1 t)),
    condExp_mul_of_stronglyMeasurable_left ((hYa s).const_mul u).sin.stronglyMeasurable hss
      (integrable_of_abs_le_one (hsm t) (hs1 t)),
    condExp_comp_mul_of_martingale (g := Real.cos) hcos hst,
    condExp_comp_mul_of_martingale (g := Real.sin) hsin hst] with ω h h1 h2 h3 h4
  rw [h, Pi.add_apply, h1, h2, Pi.mul_apply, Pi.mul_apply, h3, h4]
  linear_combination c * Real.sin_sq_add_cos_sq (u * Y s ω)

/-- **The conditional characteristic function, sine part**: if `Y` is adapted to `ℱ` and the
processes `exp(u² t / 2) cos(u Y_t)` and `exp(u² t / 2) sin(u Y_t)` are martingales, then for
`s ≤ t`, `E[sin(u (Y_t - Y_s)) | ℱ_s] = 0`. -/
theorem condExp_sin_mul_sub_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hYa : Adapted ℱ Y) {u : ℝ}
    (hcos : Martingale
      (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.cos (u * Y t ω)) ℱ P)
    (hsin : Martingale
      (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.sin (u * Y t ω)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ Real.sin (u * (Y t ω - Y s ω)) | ℱ s] =ᵐ[P] 0 := by
  have hYm : ∀ r, Measurable (Y r) := fun r ↦ (hYa r).mono (ℱ.le r) le_rfl
  have hcm : ∀ r, Measurable fun ω ↦ Real.cos (u * Y r ω) := fun r ↦ ((hYm r).const_mul u).cos
  have hsm : ∀ r, Measurable fun ω ↦ Real.sin (u * Y r ω) := fun r ↦ ((hYm r).const_mul u).sin
  have hc1 : ∀ r (ω : Ω), |Real.cos (u * Y r ω)| ≤ 1 := fun _ _ ↦ Real.abs_cos_le_one _
  have hs1 : ∀ r (ω : Ω), |Real.sin (u * Y r ω)| ≤ 1 := fun _ _ ↦ Real.abs_sin_le_one _
  have hcs := integrable_mul_of_abs_le_one (P := P) (hcm s) (hsm t) (hc1 s) (hs1 t)
  have hsc := integrable_mul_of_abs_le_one (P := P) (hsm s) (hcm t) (hs1 s) (hc1 t)
  have hsplit : (fun ω ↦ Real.sin (u * (Y t ω - Y s ω))) =
      ((fun ω ↦ Real.cos (u * Y s ω)) * fun ω ↦ Real.sin (u * Y t ω)) -
        ((fun ω ↦ Real.sin (u * Y s ω)) * fun ω ↦ Real.cos (u * Y t ω)) := by
    funext ω
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [mul_sub, Real.sin_sub]
    ring
  rw [hsplit]
  filter_upwards [condExp_sub hcs hsc (ℱ s),
    condExp_mul_of_stronglyMeasurable_left ((hYa s).const_mul u).cos.stronglyMeasurable hcs
      (integrable_of_abs_le_one (hsm t) (hs1 t)),
    condExp_mul_of_stronglyMeasurable_left ((hYa s).const_mul u).sin.stronglyMeasurable hsc
      (integrable_of_abs_le_one (hcm t) (hc1 t)),
    condExp_comp_mul_of_martingale (g := Real.cos) hcos hst,
    condExp_comp_mul_of_martingale (g := Real.sin) hsin hst] with ω h h1 h2 h3 h4
  rw [h, Pi.sub_apply, h1, h2, Pi.mul_apply, Pi.mul_apply, h3, h4, Pi.zero_apply]
  ring

/-! ### The law of the increments on the events of the past -/

/-- A finite measure `μ` and a measurable `D : Ω → ℝ` such that `∫ cos(u D) dμ` is
`exp(-u² v / 2) μ(Ω)` and `∫ sin(u D) dμ = 0` for every real `u`: the image of `μ` by `D` is
`μ(Ω) N(0, v)`, since both have the characteristic function `u ↦ exp(-u² v / 2) μ(Ω)`. -/
private lemma map_eq_smul_gaussianReal_of_integral_cos_sin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {D : Ω → ℝ} (hD : Measurable D) {v : ℝ≥0}
    (hcos : ∀ u : ℝ,
      ∫ ω, Real.cos (u * D ω) ∂μ = Real.exp (-(u ^ 2 * (v : ℝ) / 2)) * μ.real Set.univ)
    (hsin : ∀ u : ℝ, ∫ ω, Real.sin (u * D ω) ∂μ = 0) :
    μ.map D = μ Set.univ • gaussianReal 0 v := by
  have : IsFiniteMeasure (μ Set.univ • gaussianReal 0 v) :=
    ⟨by simp⟩
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hexp : ∀ ω, Complex.exp (u * D ω * Complex.I) =
      (Real.cos (u * D ω) : ℂ) + (Real.sin (u * D ω) : ℂ) * Complex.I := by
    intro ω
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hci : Integrable (fun ω ↦ (Real.cos (u * D ω) : ℂ)) μ :=
    (integrable_of_abs_le_one (hD.const_mul u).cos fun _ ↦ Real.abs_cos_le_one _).ofReal
  have hsi : Integrable (fun ω ↦ (Real.sin (u * D ω) : ℂ) * Complex.I) μ :=
    (integrable_of_abs_le_one (hD.const_mul u).sin fun _ ↦
      Real.abs_sin_le_one _).ofReal.mul_const _
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hD.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal]
  simp_rw [hexp]
  rw [integral_add hci hsi, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, hcos, hsin, Complex.real_smul, measureReal_def]
  push_cast
  ring_nf

/-- **The law of an increment on an event of the past**: under the hypotheses of
`isFilteredPreBrownianReal_of_martingale_cos_sin`, for `s ≤ t`, `A ∈ ℱ s` and a Borel set `E`,
`P({Y_t - Y_s ∈ E} ∩ A) = N(0, t - s)(E) P(A)`. -/
private lemma measure_preimage_sub_inter_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hYa : Adapted ℱ Y)
    (hcos : ∀ u : ℝ, Martingale
      (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.cos (u * Y t ω)) ℱ P)
    (hsin : ∀ u : ℝ, Martingale
      (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.sin (u * Y t ω)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {E : Set ℝ}
    (hE : MeasurableSet E) :
    P ((fun ω ↦ Y t ω - Y s ω) ⁻¹' E ∩ A) = gaussianReal 0 (t - s) E * P A := by
  have hYm : ∀ r, Measurable (Y r) := fun r ↦ (hYa r).mono (ℱ.le r) le_rfl
  have hDm : Measurable fun ω ↦ Y t ω - Y s ω := (hYm t).sub (hYm s)
  have hA' : MeasurableSet A := ℱ.le s A hA
  have hcosA : ∀ u : ℝ, ∫ ω, Real.cos (u * (Y t ω - Y s ω)) ∂(P.restrict A) =
      Real.exp (-(u ^ 2 * ((t - s : ℝ≥0) : ℝ) / 2)) * (P.restrict A).real Set.univ := by
    intro u
    have hint : Integrable (fun ω ↦ Real.cos (u * (Y t ω - Y s ω))) P :=
      integrable_of_abs_le_one (hDm.const_mul u).cos fun _ ↦ Real.abs_cos_le_one _
    rw [← setIntegral_condExp (ℱ.le s) hint hA,
      setIntegral_congr_ae hA' ((condExp_cos_mul_sub_of_martingale hYa (hcos u) (hsin u)
        hst).mono fun ω hω _ ↦ hω), setIntegral_const, smul_eq_mul, mul_comm,
      measureReal_restrict_apply_univ, NNReal.coe_sub hst]
  have hsinA : ∀ u : ℝ, ∫ ω, Real.sin (u * (Y t ω - Y s ω)) ∂(P.restrict A) = 0 := by
    intro u
    have hint : Integrable (fun ω ↦ Real.sin (u * (Y t ω - Y s ω))) P :=
      integrable_of_abs_le_one (hDm.const_mul u).sin fun _ ↦ Real.abs_sin_le_one _
    rw [← setIntegral_condExp (ℱ.le s) hint hA,
      setIntegral_congr_ae hA' ((condExp_sin_mul_sub_of_martingale hYa (hcos u) (hsin u)
        hst).mono fun ω hω _ ↦ hω)]
    simp
  have h := congrArg (fun μ : Measure ℝ ↦ μ E)
    (map_eq_smul_gaussianReal_of_integral_cos_sin hDm hcosA hsinA)
  rw [Measure.map_apply hDm hE, Measure.restrict_apply (hDm hE), Measure.smul_apply,
    Measure.restrict_apply_univ, smul_eq_mul, mul_comm] at h
  exact h

/-! ### The criterion -/

/-- **A martingale criterion for Brownian motion** (Øksendal, the probabilistic half of
Example 5.3.2 and Theorem 8.4.2). If `Y` is adapted to `ℱ`, starts at `0` almost surely, and for
every real `u` the processes `exp(u² t / 2) cos(u Y_t)` and `exp(u² t / 2) sin(u Y_t)` are
martingales for `ℱ`, then `Y` is a real pre-Brownian motion for `ℱ`: it has the
finite-dimensional laws of a Brownian motion started at `0`, and its increments `Y_t - Y_s` are
independent of `ℱ_s` with law `N(0, t - s)`. -/
theorem isFilteredPreBrownianReal_of_martingale_cos_sin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hYa : Adapted ℱ Y) (hY0 : Y 0 =ᵐ[P] 0)
    (hcos : ∀ u : ℝ,
      Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.cos (u * Y t ω)) ℱ P)
    (hsin : ∀ u : ℝ,
      Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.sin (u * Y t ω)) ℱ P) :
    IsFilteredPreBrownianReal Y ℱ P := by
  have hYm : ∀ r, Measurable (Y r) := fun r ↦ (hYa r).mono (ℱ.le r) le_rfl
  have hDm : ∀ s t, Measurable fun ω ↦ Y t ω - Y s ω := fun s t ↦ (hYm t).sub (hYm s)
  -- the law of the increments, from the event `A = Ω`
  have hlaw : ∀ s t, s ≤ t → HasLaw (fun ω ↦ Y t ω - Y s ω) (gaussianReal 0 (t - s)) P := by
    intro s t hst
    refine ⟨(hDm s t).aemeasurable, ?_⟩
    ext E hE
    rw [Measure.map_apply (hDm s t) hE]
    simpa using measure_preimage_sub_inter_of_martingale hYa hcos hsin hst MeasurableSet.univ hE
  -- the independence of the increments from the past
  have hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ Y t ω - Y s ω) inferInstance) (ℱ s) P := by
    intro s t hst
    refine (Indep_iff _ _ _).2 fun S A hS hA ↦ ?_
    obtain ⟨E, hE, rfl⟩ := hS
    rw [measure_preimage_sub_inter_of_martingale hYa hcos hsin hst hA hE,
      ← (hlaw s t hst).map_eq, Measure.map_apply (hDm s t) hE]
  exact isFilteredPreBrownianReal_of_indep_hasLaw hYa hY0 hlaw hind

end AnalysisBase.Stochastic
