/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoFormulaMultidim
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoProcess
import AnalysisBase.Stochastic.StoppedIntegral
import AnalysisBase.Stochastic.TimeIntegralPrimitive

/-! # The expectation of a function of a stopped Itô process

Øksendal, *Stochastic Differential Equations*, Lemma 7.3.2: for an `n`-dimensional Itô process
`Y_t = x + ∫_0^t u ds + ∫_0^t v dB`, a `C²` function `f` with compact support, and a stopping time
`τ` with `E[τ] < ∞`,
`E[f(Y_τ)] = f(x) + E[∫_0^τ (∑_i u_i ∂_i f(Y_s) + ½ ∑_{i,j} (v vᵀ)_{ij} ∂_ij f(Y_s)) ds]`,
if `u` and `v` are bounded while `Y` is in the support of `f`. The proof needs of `τ` only that
`E[τ] < ∞` and that it is a stopping time up to null sets: for every `t`, the event `{τ < t}` agrees
with an event of `ℱ_t` up to a null set. The first exit time of a diffusion from a Borel set
satisfies the second condition, with no assumption on the filtration. So the formula is proved for
such random times, and Lemma 7.3.2 is the case of a stopping time.

**Proof.** The derivatives of `f` vanish off the support of `f`, and `u` and `v` are bounded while
`Y` is in it. So the integrand `K` of the time integral and the integrands `∑_i ∂_i f(Y) v_il` of
the noise are bounded everywhere. By the general Itô formula, `f(Y_t) - ∫_0^t K ds` is `f(Y_0)` plus
stochastic integrals of bounded integrands. These are martingales, which gives the first theorem.
For the formula at `τ`, which is measurable up to a null set, fix a time `T` and write
`M_t = f(Y_t) - ∫_0^t K ds`. The process `D_t = M_T - M_{min(t, T)}` is bounded, almost every path
of it is continuous, and its integral over every event of `ℱ_t` is zero: for `t ≤ T` by the first
theorem, and for `t > T` because `D_t = 0`. So `E[D_τ] = 0`
(`setIntegral_stoppedValue_eq_zero_of_forall_ae_eq`), that is, `E[M_{min(τ, T)}] = E[M_T]`, and
`E[M_T] = E[M_0] = f(x)` by the first theorem. No stochastic integral up to a random time is needed.
Finally let `T → ∞`. The values `M_{min(τ, T)}` equal `M_τ` once `T ≥ τ`, and they are at most
`sup |f| + τ sup |K|` in absolute value, which is integrable. So `E[M_τ] = f(x)` by dominated
convergence.

## Main results

* `AnalysisBase.Stochastic.setIntegral_comp_sub_integral_eq_of_isItoProcessMultidim`: the process
  `f(Y_t) - ∫_0^t K_s ds`, with `K` the integrand above, is a martingale, in integrated form.
* `AnalysisBase.Stochastic.aemeasurable_of_forall_ae_eq`: a stopping time up to null sets is
  measurable up to a null set.
* `AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_forall_ae_eq`: the formula of Lemma
  7.3.2 at a stopping time up to null sets.
* `AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_isItoProcessMultidim`: Lemma 7.3.2. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

section Helpers

/-- The product of `a` and of a continuous function `g` with compact support taken at `y` is
bounded, if `a` is bounded where `y` is in a set `S` and `g` vanishes off `S`. -/
private lemma exists_abs_mul_comp_le {α E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) {S : Set E} (hgS : ∀ z ∉ S, g z = 0)
    {y : α → E} {a : α → ℝ} {M : ℝ} (ha : ∀ p, y p ∈ S → |a p| ≤ M) :
    ∃ D, ∀ p, |a p * g (y p)| ≤ D := by
  obtain ⟨D, hD⟩ := hgc.exists_bound_of_continuous hg
  refine ⟨|M| * |D|, fun p ↦ ?_⟩
  by_cases h : y p ∈ S
  · rw [abs_mul]
    exact mul_le_mul ((ha p h).trans (le_abs_self M)) ((hD (y p)).trans (le_abs_self D))
      (abs_nonneg _) (abs_nonneg _)
  · rw [hgS _ h, mul_zero, abs_zero]
    positivity

/-- A finite sum of bounded functions is bounded. -/
private lemma exists_abs_sum_le {α ι : Type*} [Fintype ι] {F : ι → α → ℝ}
    (h : ∀ i, ∃ D, ∀ p, |F i p| ≤ D) : ∃ D, ∀ p, |∑ i, F i p| ≤ D := by
  choose D hD using h
  exact ⟨∑ i, D i, fun p ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hD i p)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0 → Ω → ℝ}

/-- The partial derivatives `∂_i f` of a `C²` function are continuous. -/
private lemma continuous_fderiv_single (hf : ContDiff ℝ 2 f) (i : Fin n) :
    Continuous fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
  (hf.continuous_fderiv two_ne_zero).clm_apply continuous_const

/-- The second partial derivatives `∂_ij f` of a `C²` function are continuous. -/
private lemma continuous_fderiv_fderiv_single (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    Continuous fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) y
      (EuclideanSpace.single j 1) :=
  (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
    one_ne_zero).clm_apply continuous_const

/-- The integrand `∑_i ∂_i f(Y) v_il` of the noise is bounded, if `v` is bounded while `Y` is in the
support of `f`. -/
private lemma exists_abs_noise_le (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hb : ∃ C, ∀ t ω, Y t ω ∈ tsupport f → (∀ i, |u i t ω| ≤ C) ∧ ∀ i l, |v i l t ω| ≤ C)
    (l : Fin m) :
    ∃ D, ∀ p : ℝ≥0 × Ω,
      |∑ i, fderiv ℝ f (Y p.1 p.2) (EuclideanSpace.single i 1) * v i l p.1 p.2| ≤ D := by
  obtain ⟨M, hM⟩ := hb
  refine exists_abs_sum_le fun i ↦ ?_
  obtain ⟨D, hD⟩ := exists_abs_mul_comp_le (continuous_fderiv_single hf i)
    (hfc.fderiv_apply ℝ _) (S := tsupport f)
    (fun z hz ↦ by rw [fderiv_of_notMem_tsupport ℝ hz]; rfl)
    (y := fun p : ℝ≥0 × Ω ↦ Y p.1 p.2) (a := fun p ↦ v i l p.1 p.2)
    (fun p hp ↦ (hM p.1 p.2 hp).2 i l)
  exact ⟨D, fun p ↦ by rw [mul_comm]; exact hD p⟩

/-- The integrand `∑_i ∂_i f(Y) v_il` of the noise is jointly measurable, adapted, and square
integrable on `[0, t] × Ω`. -/
private lemma noise_regularity [IsFiniteMeasure P] (hY : IsItoProcessMultidim Y u v B ℱ P)
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hb : ∃ C, ∀ t ω, Y t ω ∈ tsupport f → (∀ i, |u i t ω| ≤ C) ∧ ∀ i l, |v i l t ω| ≤ C)
    (l : Fin m) :
    Measurable (Function.uncurry fun s ω ↦
      ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) ∧
    Adapted ℱ (fun s ω ↦ ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) ∧
    ∀ t : ℝ≥0, MemLp (Function.uncurry fun s ω ↦
      ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) 2
      ((timeVolume 0 t).prod P) := by
  have hm : Measurable (Function.uncurry fun s ω ↦
      ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) :=
    Finset.measurable_sum _ fun i _ ↦
      ((continuous_fderiv_single hf i).measurable.comp hYm).mul (hY.mem_itoClassW i l 0).1
  refine ⟨hm, fun s ↦ ?_, fun t ↦ ?_⟩
  · exact Finset.measurable_sum _ fun i _ ↦
      ((continuous_fderiv_single hf i).measurable.comp (hYa s)).mul
        ((hY.mem_itoClassW i l 0).2.1 s)
  · obtain ⟨D, hD⟩ := exists_abs_noise_le hf hfc hb l
    exact MemLp.of_bound hm.aestronglyMeasurable D (ae_of_all _ hD)

/-- **The Itô formula for `f(Y_t)`**: almost surely,
`f(Y_t) - ∫_0^t K dr = f(Y_0) + ∑_l ∫_0^t ∑_i ∂_i f(Y) v_il dB_l`, with the stochastic integrals of
Definition 3.1.6. -/
private lemma comp_sub_integral_ae_eq (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hY : IsItoProcessMultidim Y u v B ℱ P) (hYm : Measurable (Function.uncurry Y))
    (hYa : Adapted ℱ Y) (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f)
    (hb : ∃ C, ∀ t ω, Y t ω ∈ tsupport f → (∀ i, |u i t ω| ≤ C) ∧ ∀ i l, |v i l t ω| ≤ C)
    (hK : ∀ r ω, K r ω = ∑ i, u i r ω * fderiv ℝ f (Y r ω) (EuclideanSpace.single i 1) +
      (∑ i, ∑ j, (∑ l, v i l r ω * v j l r ω) *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) (Y r ω)
          (EuclideanSpace.single j 1)) / 2) (t : ℝ≥0) :
    (fun ω ↦ f (Y t ω) - ∫ r, K r ω ∂(timeVolume 0 t)) =ᵐ[P] fun ω ↦ f (Y 0 ω) +
      ∑ l, itoIntegral (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) ω := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have h := ae_eq_ito_formula_multidim hB hBm hBc hY hYm hYa hYc (g := fun _ ↦ f)
    (hf.comp contDiff_snd).contDiffOn t
  have hI : ∀ᵐ ω ∂P, ∀ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
      (fun s ω ↦ ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) ω =
      itoIntegral (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) ω :=
    ae_all_iff.2 fun l ↦
      have hw := noise_regularity hY hYm hYa hf hfc hb l
      itoIntegralW_ae_eq_itoIntegral (hB.isFilteredPreBrownianReal_coord l) zero_le hw.1 hw.2.1
        (hw.2.2 t)
  filter_upwards [h, hI] with ω hω hIω
  have hKω : ∫ r, K r ω ∂(timeVolume 0 t) =
      ∫ s, (derivWithin (fun _ : ℝ ↦ f (Y s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) (Y s ω)
          (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) := by
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    simp only [hK, derivWithin_fun_const, Pi.zero_apply, zero_add, mul_comm]
  rw [hKω, hω, Finset.sum_congr rfl fun l _ ↦ hIω l]
  ring

end Helpers

/-- **`f(Y_t) - ∫_0^t K_s ds` is a martingale** (from Øksendal, (7.3.1)): let `Y` be the
`n`-dimensional Itô process `dY = u dt + v dB`, let `f` be a `C²` function with compact support, and
let `u(t, ω)` and `v(t, ω)` be bounded on the set of `(t, ω)` with `Y_t(ω)` in the support of `f`.
Let `K = ∑_i u_i ∂_i f(Y) + ½ ∑_{i,j} (v vᵀ)_{ij} ∂_ij f(Y)`. Then `f(Y_t) - ∫_0^t K dr` and
`f(Y_s) - ∫_0^s K dr` have the same integral over every event of `ℱ_s`, for `s ≤ t`. -/
theorem setIntegral_comp_sub_integral_eq_of_isItoProcessMultidim {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : Fin n → ℝ≥0 → Ω → ℝ}
    {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (hY : IsItoProcessMultidim Y u v B ℱ P)
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hb : ∃ C, ∀ t ω, Y t ω ∈ tsupport f → (∀ i, |u i t ω| ≤ C) ∧ ∀ i l, |v i l t ω| ≤ C)
    {K : ℝ≥0 → Ω → ℝ}
    (hK : ∀ r ω, K r ω = ∑ i, u i r ω * fderiv ℝ f (Y r ω) (EuclideanSpace.single i 1) +
      (∑ i, ∑ j, (∑ l, v i l r ω * v j l r ω) *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) (Y r ω)
          (EuclideanSpace.single j 1)) / 2)
    {s t : ℝ≥0} (hst : s ≤ t) {C : Set Ω} (hC : MeasurableSet[ℱ s] C) :
    ∫ ω in C, (f (Y t ω) - ∫ r, K r ω ∂(timeVolume 0 t)) ∂P =
      ∫ ω in C, (f (Y s ω) - ∫ r, K r ω ∂(timeVolume 0 s)) ∂P := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  -- `f(Y_0)` is bounded, and the stochastic integrals are in `L²`, so all are integrable
  obtain ⟨D, hD⟩ := hfc.exists_bound_of_continuous hf.continuous
  have h0 : Integrable (fun ω ↦ f (Y 0 ω)) P :=
    .of_bound (hf.continuous.measurable.comp hYm.of_uncurry_left).aestronglyMeasurable D
      (ae_of_all _ fun ω ↦ hD (Y 0 ω))
  have hI : ∀ (r : ℝ≥0) (l : Fin m), Integrable (itoIntegral (fun s ω ↦ B s ω l) ℱ P 0 r
      fun s ω ↦ ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) P :=
    fun r l ↦ (Lp.memLp _).integrable one_le_two
  -- by the Itô formula, the integral over `C` is that of `f(Y_0)` plus those of the noise
  have hsplit : ∀ r : ℝ≥0, ∫ ω in C, (f (Y r ω) - ∫ q, K q ω ∂(timeVolume 0 r)) ∂P =
      ∫ ω in C, f (Y 0 ω) ∂P + ∑ l, ∫ ω in C, itoIntegral (fun s ω ↦ B s ω l) ℱ P 0 r
        (fun s ω ↦ ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) ω ∂P := by
    intro r
    rw [integral_congr_ae (ae_restrict_of_ae
      (comp_sub_integral_ae_eq hB hBm hBc hY hYm hYa hYc hf hfc hb hK r)),
      integral_add h0.integrableOn (integrable_finsetSum _ fun l _ ↦ (hI r l).integrableOn),
      integral_finsetSum _ fun l _ ↦ (hI r l).integrableOn]
  -- the noise is a martingale
  have hmart : ∀ l : Fin m, ∫ ω in C, itoIntegral (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) ω ∂P =
      ∫ ω in C, itoIntegral (fun s ω ↦ B s ω l) ℱ P 0 s
        (fun s ω ↦ ∑ i, fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) * v i l s ω) ω ∂P := by
    intro l
    have hw := noise_regularity hY hYm hYa hf hfc hb l
    rw [← setIntegral_condExp (ℱ.le s) (hI t l) hC]
    exact integral_congr_ae (ae_restrict_of_ae
      (condExp_itoIntegral (hB.isFilteredPreBrownianReal_coord l) hw.1 hw.2.1 hst (hw.2.2 t)))
  rw [hsplit t, hsplit s, Finset.sum_congr rfl fun l _ ↦ hmart l]

/-- **A stopping time up to null sets is a random variable**: if, for every `t`, the event `{τ < t}`
agrees with an event of `ℱ_t` up to a null set, then `τ` is measurable up to a null set. -/
theorem aemeasurable_of_forall_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {τ : Ω → WithTop ℝ≥0}
    (hτ : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] ({ω | τ ω < t} : Set Ω)) :
    AEMeasurable τ P := by
  have ht : ∀ t : ℝ≥0, NullMeasurableSet {ω | τ ω < t} P := fun t ↦ by
    obtain ⟨C, hC, hCτ⟩ := hτ t
    exact (ℱ.le t C hC).nullMeasurableSet.congr hCτ
  -- the event `{τ < ∞}` is the union of the events `{τ < k}`
  have hx : ∀ x : WithTop ℝ≥0, NullMeasurableSet {ω | τ ω < x} P := fun x ↦ by
    cases x with
    | top =>
      have hU : {ω | τ ω < ⊤} = ⋃ k : ℕ, {ω | τ ω < ((k : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun hω ↦ ?_, fun ⟨k, hk⟩ ↦ hk.trans_le le_top⟩
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω.ne
        obtain ⟨k, hk⟩ := exists_nat_gt r
        exact ⟨k, hr ▸ WithTop.coe_lt_coe.2 hk⟩
      rw [hU]
      exact NullMeasurableSet.iUnion fun k ↦ ht k
    | coe t => exact ht t
  exact NullMeasurable.aemeasurable (measurable_of_Iio (δ := NullMeasurableSpace Ω P) hx)

section HelpersStopped

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- A random time `τ` with `E[τ] < ∞`, read as a number, is integrable. -/
private lemma integrable_untopA (hτ : AEMeasurable τ P)
    (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P := by
  refine ⟨((measurable_coe_nnreal_real.comp WithTop.measurable_untopA).comp_aemeasurable
    hτ).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.2 ((lintegral_mono fun ω ↦ ?_).trans_lt hτi)⟩
  rw [Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  cases τ ω with
  | top => exact le_top
  | coe r => exact (congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (WithTop.untopD_coe _ r)).le

/-- **Optional stopping for a process of linear growth**: let `M` be jointly measurable with
`|M_t| ≤ a + b t`, with almost every path continuous, and such that `M_s` and `M_t` have the same
integral over every event of `ℱ_s`, for `s ≤ t`. If `τ` is a stopping time up to null sets with
`E[τ] < ∞`, then `E[M_τ] = E[M_0]`. -/
private lemma integral_stoppedValue_eq_of_abs_le [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} {a b : ℝ}
    (hMm : Measurable (Function.uncurry M)) (hb : 0 ≤ b) (hMb : ∀ t ω, |M t ω| ≤ a + b * t)
    (hMc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    (hM : ∀ s t : ℝ≥0, s ≤ t → ∀ C, MeasurableSet[ℱ s] C →
      ∫ ω in C, M t ω ∂P = ∫ ω in C, M s ω ∂P)
    (hτ : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] ({ω | τ ω < t} : Set Ω))
    (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    ∫ ω, stoppedValue M τ ω ∂P = ∫ ω, M 0 ω ∂P := by
  have hτm := aemeasurable_of_forall_ae_eq hτ
  have hτf : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := (ae_lt_top' hτm hτi.ne).mono fun ω hω ↦ hω.ne
  have hint : ∀ t, Integrable (M t) P := fun t ↦
    .of_bound hMm.of_uncurry_left.aestronglyMeasurable (a + b * t) (ae_of_all _ (hMb t))
  have hle : ∀ {t T : ℝ≥0}, t ≤ T → ∀ ω, |M t ω| ≤ a + b * T := fun {t T} ht ω ↦
    (hMb t ω).trans (by gcongr)
  have hmin : ∀ T : ℝ≥0, AEStronglyMeasurable (fun ω ↦ M (min (τ ω).untopA T) ω) P := fun T ↦
    (hMm.comp_aemeasurable (((WithTop.measurable_untopA.comp_aemeasurable hτm).min
      aemeasurable_const).prodMk aemeasurable_id)).aestronglyMeasurable
  -- the claim for `min(τ, T)`, from the process `M_T - M_{min(t, T)}` at the time `τ`
  have hT : ∀ T : ℝ≥0, ∫ ω, M (min (τ ω).untopA T) ω ∂P = ∫ ω, M 0 ω ∂P := by
    intro T
    have h := setIntegral_stoppedValue_eq_zero_of_forall_ae_eq (P := P) (ℱ := ℱ) (τ := τ)
      (D := fun t ω ↦ M T ω - M (min t T) ω) (M := a + b * T + (a + b * T)) (A := Set.univ)
      (fun t ↦ hMm.of_uncurry_left.sub hMm.of_uncurry_left)
      (fun t ω ↦ (abs_sub _ _).trans (add_le_add (hle le_rfl ω) (hle (min_le_right _ _) ω)))
      (hMc.mono fun ω hω ↦
        continuous_const.sub (hω.comp (continuous_id.min continuous_const)))
      (fun t C hC ↦ by
        rw [integral_sub (hint T).integrableOn (hint _).integrableOn]
        rcases le_total t T with htT | htT
        · rw [min_eq_left htT, hM t T htT C hC, sub_self]
        · rw [min_eq_right htT, sub_self])
      (hτf.mono fun ω hω _ ↦ hω)
      (fun t ↦ by rw [Set.univ_inter]; exact hτ t)
    have h' : ∫ ω, (M T ω - M (min (τ ω).untopA T) ω) ∂P = 0 := by
      rw [setIntegral_univ] at h
      exact h
    rw [integral_sub (hint T) (.of_bound (hmin T) (a + b * T)
      (ae_of_all _ fun ω ↦ hle (min_le_right _ _) ω))] at h'
    have h0 := hM 0 T zero_le Set.univ MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h0
    linarith
  -- as `T → ∞`, the values at `min(τ, T)` are in the end those at `τ`
  have hlim : Tendsto (fun k : ℕ ↦ ∫ ω, M (min (τ ω).untopA k) ω ∂P) atTop
      (𝓝 (∫ ω, stoppedValue M τ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ a + b * (τ ω).untopA)
      (fun k ↦ hmin k) ((integrable_const a).add ((integrable_untopA hτm hτi).const_mul b))
      (fun k ↦ ae_of_all _ fun ω ↦ hle (min_le_left _ _) ω) (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge (τ ω).untopA
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [min_eq_left (hN.trans (Nat.cast_le.2 hk))]
    rfl
  exact tendsto_nhds_unique (hlim.congr fun k : ℕ ↦ hT k) tendsto_const_nhds

/-- For a jointly measurable `K` with `|K| ≤ D`, the integral `∫_0^t K dr` is continuous in `t`,
jointly measurable, and at most `D t` in absolute value. -/
private lemma integral_timeVolume_regularity (hKm : Measurable (Function.uncurry K)) {D : ℝ}
    (hD : ∀ r ω, |K r ω| ≤ D) :
    (∀ ω, Continuous fun t : ℝ≥0 ↦ ∫ r, K r ω ∂(timeVolume 0 t)) ∧
    Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦ ∫ r, K r ω ∂(timeVolume 0 t)) ∧
    ∀ (t : ℝ≥0) ω, |∫ r, K r ω ∂(timeVolume 0 t)| ≤ D * t := by
  have hc : ∀ ω, Continuous fun t : ℝ≥0 ↦ ∫ r, K r ω ∂(timeVolume 0 t) := fun ω ↦
    continuous_of_eq_add_integral_timeVolume (g := fun r ↦ K r ω) (v := 0)
      (fun t ↦ .of_bound hKm.of_uncurry_right.aestronglyMeasurable D
        (ae_of_all _ fun r ↦ hD r ω)) fun t ↦ (zero_add _).symm
  refine ⟨hc, measurable_uncurry_of_continuous_of_measurable hc fun t ↦
    (hKm.stronglyMeasurable.integral_prod_left (μ := timeVolume 0 t)).measurable, fun t ω ↦ ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := timeVolume 0 t) (f := fun r ↦ K r ω) (C := D)
    (ae_of_all _ fun r ↦ hD r ω)
  rwa [Measure.real, timeVolume_univ, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal, Real.norm_eq_abs] at h

/-- **The expectation at a stopping time**: let `F` be bounded and jointly measurable, with almost
every path continuous and `F_0 = c`, and let `K` be bounded and jointly measurable. Suppose that
`F_t - ∫_0^t K dr` and `F_s - ∫_0^s K dr` have the same integral over every event of `ℱ_s`, for
`s ≤ t`. If `τ` is a stopping time up to null sets with `E[τ] < ∞`, then
`E[F_τ] = c + E[∫_0^τ K dr]`. -/
private lemma integral_stoppedValue_eq_add_integral [IsProbabilityMeasure P] {F : ℝ≥0 → Ω → ℝ}
    {a b c : ℝ} (hFm : Measurable (Function.uncurry F)) (hFa : ∀ t ω, |F t ω| ≤ a)
    (hFc : ∀ᵐ ω ∂P, Continuous fun t ↦ F t ω) (hF0 : ∀ᵐ ω ∂P, F 0 ω = c)
    (hKm : Measurable (Function.uncurry K)) (hKb : ∀ r ω, |K r ω| ≤ b)
    (hM : ∀ s t : ℝ≥0, s ≤ t → ∀ C, MeasurableSet[ℱ s] C →
      ∫ ω in C, (F t ω - ∫ r, K r ω ∂(timeVolume 0 t)) ∂P =
        ∫ ω in C, (F s ω - ∫ r, K r ω ∂(timeVolume 0 s)) ∂P)
    (hτ : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] ({ω | τ ω < t} : Set Ω))
    (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    ∫ ω, stoppedValue F τ ω ∂P = c + ∫ ω, ∫ s, K s ω ∂(timeVolume 0 (τ ω).untopA) ∂P := by
  obtain ⟨hGc, hGm, hGb⟩ := integral_timeVolume_regularity hKm
    fun r ω ↦ (hKb r ω).trans (le_abs_self b)
  have hτm := aemeasurable_of_forall_ae_eq hτ
  have hσ : AEMeasurable (fun ω ↦ ((τ ω).untopA, ω)) P :=
    (WithTop.measurable_untopA.comp_aemeasurable hτm).prodMk aemeasurable_id
  -- optional stopping for `F_t - ∫_0^t K dr`
  have hstop := integral_stoppedValue_eq_of_abs_le (hFm.sub hGm) (abs_nonneg b)
    (fun t ω ↦ (abs_sub _ _).trans (add_le_add (hFa t ω) (hGb t ω)))
    (hFc.mono fun ω hω ↦ hω.sub (hGc ω)) hM hτ hτi
  -- at the time `0` this process is `c`
  have h0 : ∫ ω, (F 0 ω - ∫ r, K r ω ∂(timeVolume 0 0)) ∂P = c := by
    have h : (fun ω ↦ F 0 ω - ∫ r, K r ω ∂(timeVolume 0 0)) =ᵐ[P] fun _ ↦ c :=
      hF0.mono fun ω hω ↦ by
        have h1 : ∫ r, K r ω ∂(timeVolume 0 0) = 0 :=
          abs_nonpos_iff.1 ((hGb 0 ω).trans_eq (by rw [NNReal.coe_zero, mul_zero]))
        simp only [h1, hω, sub_zero]
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
  -- split the integral at the time `τ`
  have h1 : Integrable (fun ω ↦ F (τ ω).untopA ω) P :=
    .of_bound (hFm.comp_aemeasurable hσ).aestronglyMeasurable a (ae_of_all _ fun ω ↦ hFa _ ω)
  have h2 : Integrable (fun ω ↦ ∫ r, K r ω ∂(timeVolume 0 (τ ω).untopA)) P :=
    ((integrable_untopA hτm hτi).const_mul |b|).mono'
      (hGm.comp_aemeasurable hσ).aestronglyMeasurable (ae_of_all _ fun ω ↦ hGb _ ω)
  exact sub_eq_iff_eq_add.1 ((integral_sub h1 h2).symm.trans (hstop.trans h0))

/-- The integrand `K` of the time integral is bounded, if `u` and `v` are bounded while `Y` is in
the support of `f`. -/
private lemma exists_abs_drift_le (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hb : ∃ C, ∀ t ω, Y t ω ∈ tsupport f → (∀ i, |u i t ω| ≤ C) ∧ ∀ i l, |v i l t ω| ≤ C)
    (hK : ∀ r ω, K r ω = ∑ i, u i r ω * fderiv ℝ f (Y r ω) (EuclideanSpace.single i 1) +
      (∑ i, ∑ j, (∑ l, v i l r ω * v j l r ω) *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) (Y r ω)
          (EuclideanSpace.single j 1)) / 2) :
    ∃ D, ∀ r ω, |K r ω| ≤ D := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨D₁, hD₁⟩ := exists_abs_sum_le fun i ↦ exists_abs_mul_comp_le
    (continuous_fderiv_single hf i) (hfc.fderiv_apply ℝ _) (S := tsupport f)
    (fun z hz ↦ by rw [fderiv_of_notMem_tsupport ℝ hz]; rfl)
    (y := fun p : ℝ≥0 × Ω ↦ Y p.1 p.2) (a := fun p ↦ u i p.1 p.2)
    (fun p hp ↦ (hM p.1 p.2 hp).1 i)
  obtain ⟨D₂, hD₂⟩ := exists_abs_sum_le fun i ↦ exists_abs_sum_le fun j ↦ exists_abs_mul_comp_le
    (continuous_fderiv_fderiv_single hf i j) ((hfc.fderiv_apply ℝ _).fderiv_apply ℝ _)
    (S := tsupport f)
    (fun z hz ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hz (tsupport_fderiv_apply_subset ℝ _ h)]
      rfl)
    (y := fun p : ℝ≥0 × Ω ↦ Y p.1 p.2) (a := fun p ↦ ∑ l, v i l p.1 p.2 * v j l p.1 p.2)
    (M := ∑ _l : Fin m, |M| * |M|)
    (fun p hp ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (((hM p.1 p.2 hp).2 i l).trans (le_abs_self M))
        (((hM p.1 p.2 hp).2 j l).trans (le_abs_self M)) (abs_nonneg _) (abs_nonneg _)))
  refine ⟨D₁ + D₂ / 2, fun r ω ↦ ?_⟩
  rw [hK]
  refine (abs_add_le _ _).trans (add_le_add (hD₁ (r, ω)) ?_)
  rw [abs_div, abs_two]
  exact div_le_div_of_nonneg_right (hD₂ (r, ω)) zero_le_two

/-- The integrand `K` of the time integral is jointly measurable. -/
private lemma measurable_uncurry_drift (hY : IsItoProcessMultidim Y u v B ℱ P)
    (hYm : Measurable (Function.uncurry Y)) (hf : ContDiff ℝ 2 f)
    (hK : ∀ r ω, K r ω = ∑ i, u i r ω * fderiv ℝ f (Y r ω) (EuclideanSpace.single i 1) +
      (∑ i, ∑ j, (∑ l, v i l r ω * v j l r ω) *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) (Y r ω)
          (EuclideanSpace.single j 1)) / 2) :
    Measurable (Function.uncurry K) := by
  have hKe : Function.uncurry K = fun p : ℝ≥0 × Ω ↦
      ∑ i, u i p.1 p.2 * fderiv ℝ f (Y p.1 p.2) (EuclideanSpace.single i 1) +
      (∑ i, ∑ j, (∑ l, v i l p.1 p.2 * v j l p.1 p.2) *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) (Y p.1 p.2)
          (EuclideanSpace.single j 1)) / 2 := funext fun p ↦ hK p.1 p.2
  rw [hKe]
  exact (Finset.measurable_sum _ fun i _ ↦
    (hY.measurable_drift i).mul ((continuous_fderiv_single hf i).measurable.comp hYm)).add
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (Finset.measurable_sum _ fun l _ ↦
        (hY.mem_itoClassW i l 0).1.mul (hY.mem_itoClassW j l 0).1).mul
        ((continuous_fderiv_fderiv_single hf i j).measurable.comp hYm)).div_const 2)

end HelpersStopped

/-- **A function of an Itô process at a stopping time up to null sets** (from Øksendal, Lemma
7.3.2): let `Y` be the `n`-dimensional Itô process `Y_t = x + ∫_0^t u ds + ∫_0^t v dB`, let `f` be a
`C²` function with compact support, and let `u(t, ω)` and `v(t, ω)` be bounded on the set of
`(t, ω)` with `Y_t(ω)` in the support of `f`. Let `τ` be a random time with `E[τ] < ∞` such that,
for every `t`, the event `{τ < t}` agrees with an event of `ℱ_t` up to a null set. Then
`E[f(Y_τ)] = f(x) + E[∫_0^τ (∑_i u_i ∂_i f(Y_s) + ½ ∑_{i,j} (v vᵀ)_{ij} ∂_ij f(Y_s)) ds]`. The first
exit time of a diffusion from a Borel set satisfies the condition on the events `{τ < t}`, with no
assumption on the filtration. -/
theorem integral_comp_stoppedValue_eq_of_forall_ae_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : Fin n → ℝ≥0 → Ω → ℝ}
    {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (hY : IsItoProcessMultidim Y u v B ℱ P)
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) {x : EuclideanSpace ℝ (Fin n)}
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = x) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f)
    (hb : ∃ C, ∀ t ω, Y t ω ∈ tsupport f → (∀ i, |u i t ω| ≤ C) ∧ ∀ i l, |v i l t ω| ≤ C)
    {τ : Ω → WithTop ℝ≥0}
    (hτ : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] ({ω | τ ω < t} : Set Ω))
    (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    ∫ ω, f (stoppedValue Y τ ω) ∂P = f x + ∫ ω, ∫ s,
      (∑ i, u i s ω * fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) +
        (∑ i, ∑ j, (∑ l, v i l s ω * v j l s ω) *
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) (Y s ω)
            (EuclideanSpace.single j 1)) / 2) ∂(timeVolume 0 (τ ω).untopA) ∂P := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨a, ha⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨b, hb'⟩ := exists_abs_drift_le hf hfc hb fun _ _ ↦ rfl
  exact integral_stoppedValue_eq_add_integral (F := fun t ω ↦ f (Y t ω))
    (hf.continuous.measurable.comp hYm) (fun t ω ↦ ha (Y t ω))
    (hYc.mono fun ω hω ↦ hf.continuous.comp hω) (hY0.mono fun ω hω ↦ congrArg f hω)
    (measurable_uncurry_drift hY hYm hf fun _ _ ↦ rfl) hb'
    (fun s t hst C hC ↦ setIntegral_comp_sub_integral_eq_of_isItoProcessMultidim hB hBm hBc hY
      hYm hYa hYc hf hfc hb (fun _ _ ↦ rfl) hst hC) hτ hτi

/-- **The expectation of a function of a stopped Itô process** (Øksendal, Lemma 7.3.2): let `Y` be
the `n`-dimensional Itô process `Y_t = x + ∫_0^t u ds + ∫_0^t v dB`, let `f` be a `C²` function with
compact support, let `τ` be a stopping time with `E[τ] < ∞`, and let `u(t, ω)` and `v(t, ω)` be
bounded on the set of `(t, ω)` with `Y_t(ω)` in the support of `f`. Then
`E[f(Y_τ)] = f(x) + E[∫_0^τ (∑_i u_i ∂_i f(Y_s) + ½ ∑_{i,j} (v vᵀ)_{ij} ∂_ij f(Y_s)) ds]`. -/
theorem integral_comp_stoppedValue_eq_of_isItoProcessMultidim {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : Fin n → ℝ≥0 → Ω → ℝ}
    {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (hY : IsItoProcessMultidim Y u v B ℱ P)
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) {x : EuclideanSpace ℝ (Fin n)}
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = x) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f)
    (hb : ∃ C, ∀ t ω, Y t ω ∈ tsupport f → (∀ i, |u i t ω| ≤ C) ∧ ∀ i l, |v i l t ω| ≤ C)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    ∫ ω, f (stoppedValue Y τ ω) ∂P = f x + ∫ ω, ∫ s,
      (∑ i, u i s ω * fderiv ℝ f (Y s ω) (EuclideanSpace.single i 1) +
        (∑ i, ∑ j, (∑ l, v i l s ω * v j l s ω) *
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) (Y s ω)
            (EuclideanSpace.single j 1)) / 2) ∂(timeVolume 0 (τ ω).untopA) ∂P := by
  exact integral_comp_stoppedValue_eq_of_forall_ae_eq hB hBm hBc hY hYm hYa hYc hY0 hf hfc hb
    (fun t ↦ ⟨_, hτ.measurableSet_lt t, .rfl⟩) hτi

end AnalysisBase.Stochastic
