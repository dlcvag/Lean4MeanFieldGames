/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.CondExpPathFunctional
import AnalysisBase.Stochastic.CondExpTestFunctions
import AnalysisBase.Stochastic.DiffusionMarkovProperty
import AnalysisBase.Stochastic.ItoDiffusionBasic
import AnalysisBase.Stochastic.ProgressiveVersion
import AnalysisBase.Stochastic.SDEInitialLaw
import AnalysisBase.Stochastic.SDEStability
import AnalysisBase.Stochastic.StoppedIntegral

/-! # The strong Markov property for Itô diffusions

Øksendal, *Stochastic Differential Equations*, Theorem 7.2.4 and its extensions (7.2.4) and (7.2.5):
if `X` is an Itô diffusion and `τ` is a stopping time that is finite almost surely, then
`E[f(X_{τ+h}) | ℱ_τ](ω) = E^y[f(X_h)]` at `y = X_τ(ω)` (7.2.2), for every bounded Borel `f`.

**Proof.** The book restarts the equation at the random time `τ`, which needs the strong Markov
property of Brownian motion and integrals from a random time. Here the property passes from fixed
times to `τ` instead.

* For a bounded continuous function `F` of the values at finitely many times, let
  `u(y) = E^y[F(X)]`, which is continuous, and let `D_t = F(X_{t+·}) - u(X_t)`. By the Markov
  property at time `t`, `∫_A D_t dP = 0` for `A ∈ ℱ_t`. The paths of `D` are continuous, so
  `∫_A D_τ dP = 0` (`setIntegral_stoppedValue_eq_zero_of_forall_ae_eq`).
* So, on `A`, the law of the path `r ↦ X_{τ+r}` and the mixture of the laws of the diffusions `Y y`,
  with `y` distributed as `X_τ`, agree on the sets given by finitely many times, and then on all
  measurable sets of paths (`map_path_eq_bind_of_isItoDiffusion`). This needs of `τ` and `A` only
  that `A ∩ {τ < t}` is in `ℱ_t` up to a null set, for every `t`.
* With `A ∈ ℱ_τ` and an `ℱ_τ`-measurable version of `X_τ` (`exists_measurable_ae_eq_stoppedValue`),
  this is (7.2.5). The other two are the cases of finitely many times and of one.

## Main results

* `AnalysisBase.Stochastic.continuous_integral_comp_of_isItoDiffusion`: `y ↦ E^y[F(X)]` is
  continuous, for `F` bounded and continuous, at finitely many times.
* `AnalysisBase.Stochastic.measurable_map_path_of_isItoDiffusion`: the law of the diffusion on the
  space of paths is measurable in the starting point.
* `AnalysisBase.Stochastic.map_path_eq_bind_of_isItoDiffusion`: the strong Markov property for laws.
* `AnalysisBase.Stochastic.measurable_integral_path_comp_of_isItoDiffusion`: `y ↦ E^y[η]` is a Borel
  function.
* `AnalysisBase.Stochastic.condExp_path_comp_ae_eq_of_isStoppingTime`: (7.2.5).
* `AnalysisBase.Stochastic.condExp_comp_ae_eq_of_isStoppingTime`: Theorem 7.2.4.
* `AnalysisBase.Stochastic.condExp_prod_comp_ae_eq_of_isStoppingTime`: (7.2.4). -/

open MeasureTheory ProbabilityTheory Filter

open scoped NNReal ENNReal BoundedContinuousFunction

namespace AnalysisBase.Stochastic

/-- The integral of a bounded measurable function against the mixture `κ ∘ₘ μ` of the measures
`κ a` is the mixture of its integrals. -/
theorem integral_comp_of_forall_abs_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ] {f : β → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ∫ x, f x ∂(κ ∘ₘ μ) = ∫ a, ∫ x, f x ∂(κ a) ∂μ := by
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
    hf.aestronglyMeasurable, Measure.integral_compProd]
  exact Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable M
    (.of_forall fun p ↦ hM p.2)

section RandomTimes

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
  {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}

/-- **The expectation is a continuous function of the starting point**: for a bounded continuous
function `F` of the values at the times of a finite set `I`, `y ↦ E'[F(Y y)]` is continuous. -/
theorem continuous_integral_comp_of_isItoDiffusion
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P') (I : Finset ℝ≥0)
    (F : (I → EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    Continuous fun y ↦ ∫ ω', F (fun i ↦ Y y i ω') ∂P' := by
  obtain ⟨D, hD⟩ := (hY 0).exists_lipschitz
  obtain ⟨C, hC⟩ := exists_growth_of_lipschitz hD
  obtain ⟨hbm, hσm⟩ := measurable_of_lipschitz hD
  -- the times of `I`, listed by `Fin I.card`
  let r : C(Fin I.card → EuclideanSpace ℝ (Fin n), I → EuclideanSpace ℝ (Fin n)) :=
    ⟨fun z i ↦ z (I.equivFin i), by fun_prop⟩
  have h := continuous_integral_comp_of_isSDESolution (hY 0).brownian hbm hσm (fun _ _ ↦ hC)
    (fun _ _ ↦ hD) (fun y ↦ (hY y).isSDESolution (I.sup id))
    (h := fun j ↦ (I.equivFin.symm j : ℝ≥0))
    (fun j ↦ Finset.le_sup (f := id) (I.equivFin.symm j).2) (F.compContinuous r)
  simpa [r] using h

/-- The Markov property at a fixed time `t`, integrated over an event `C` of `ℱ_t`, for a bounded
continuous function `F` of the values at the times `t + i`, `i ∈ I`. -/
private lemma setIntegral_comp_eq_of_isItoDiffusion (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P') (I : Finset ℝ≥0)
    (F : (I → EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) (t : ℝ≥0) {C : Set Ω}
    (hC : MeasurableSet[ℱ t] C) :
    ∫ ω in C, F (fun i ↦ X (t + i) ω) ∂P =
      ∫ ω in C, ∫ ω', F (fun i ↦ Y (X t ω) i ω') ∂P' ∂P := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  have hXm : ∀ r, Measurable (X r) := fun r ↦ hX.measurable.of_uncurry_left
  have hG : Measurable fun z : Fin I.card → EuclideanSpace ℝ (Fin n) ↦
      F fun i ↦ z (I.equivFin i) :=
    F.continuous.measurable.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
  have h := condExp_comp_fin_ae_eq_of_isSDESolution hD hX.brownian hX.measurable_brownian
    hX.ae_continuous_brownian (Z := fun _ ↦ x) measurable_const (by simp)
    (hX.isSDESolution (t + I.sup id)) (hY 0).brownian (hY 0).measurable_brownian
    (hY 0).ae_continuous_brownian (fun y ↦ (hY y).isSDESolution (I.sup id)) le_rfl le_rfl
    (h := fun j ↦ (I.equivFin.symm j : ℝ≥0))
    (fun j ↦ Finset.le_sup (f := id) (I.equivFin.symm j).2) hG
    ⟨‖F‖, fun z ↦ F.norm_coe_le_norm _⟩
  simp only [Equiv.symm_apply_apply] at h
  have hint : Integrable (fun ω ↦ F fun i : I ↦ X (t + i) ω) P :=
    Integrable.of_bound (F.continuous.measurable.comp
      (measurable_pi_iff.2 fun i ↦ hXm _)).aestronglyMeasurable ‖F‖
      (.of_forall fun ω ↦ F.norm_coe_le_norm _)
  rw [← setIntegral_condExp (ℱ.le t) hint hC]
  exact setIntegral_congr_ae (ℱ.le t _ hC) (h.mono fun ω hω _ ↦ hω)

/-- The integral form of the strong Markov property, for a bounded continuous function `F` of the
values at the times `τ + i`, `i ∈ I`. -/
private lemma setIntegral_comp_untopA_add_eq (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P') {τ : Ω → WithTop ℝ≥0} {A : Set Ω}
    (hτm : AEMeasurable (fun ω ↦ (τ ω).untopA) P) (hAf : ∀ᵐ ω ∂P, ω ∈ A → τ ω ≠ ⊤)
    (hA : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] (A ∩ {ω | τ ω < t} : Set Ω))
    (I : Finset ℝ≥0) (F : (I → EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    ∫ ω in A, F (fun i ↦ X ((τ ω).untopA + i) ω) ∂P =
      ∫ ω in A, ∫ ω', F (fun i ↦ Y (stoppedValue X τ ω) i ω') ∂P' ∂P := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hP' := (hY 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ r, Measurable (X r) := fun r ↦ hX.measurable.of_uncurry_left
  have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := hX.ae_continuousOn.mono fun ω hω ↦
    continuousOn_univ.1 (hω.mono fun t _ ↦ Set.mem_Ici.2 zero_le)
  have hu := continuous_integral_comp_of_isItoDiffusion hY I F
  have hub : ∀ y, ‖∫ ω', F (fun i ↦ Y y i ω') ∂P'‖ ≤ ‖F‖ := fun y ↦ by
    have h := norm_integral_le_of_norm_le_const (μ := P') (f := fun ω' ↦ F fun i ↦ Y y i ω')
      (.of_forall fun ω' ↦ F.norm_coe_le_norm _)
    simpa using h
  have hm₁ : AEStronglyMeasurable (fun ω ↦ F fun i : I ↦ X ((τ ω).untopA + i) ω) P :=
    (F.continuous.measurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun i ↦
      hX.measurable.comp_aemeasurable
        ((hτm.add_const _).prodMk aemeasurable_id))).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable
      (fun ω ↦ ∫ ω', F (fun i ↦ Y (stoppedValue X τ ω) i ω') ∂P') P :=
    (hu.measurable.comp_aemeasurable
      (hX.measurable.comp_aemeasurable (hτm.prodMk aemeasurable_id))).aestronglyMeasurable
  have key : ∫ ω in A, (F (fun i ↦ X ((τ ω).untopA + i) ω) -
      ∫ ω', F (fun i ↦ Y (stoppedValue X τ ω) i ω') ∂P') ∂P = 0 := by
    refine setIntegral_stoppedValue_eq_zero_of_forall_ae_eq (P := P) (ℱ := ℱ) (τ := τ)
      (D := fun t ω ↦ F (fun i ↦ X (t + i) ω) - ∫ ω', F (fun i ↦ Y (X t ω) i ω') ∂P')
      (M := ‖F‖ + ‖F‖) (fun t ↦ ?_) (fun t ω ↦ ?_) ?_ (fun t C hC ↦ ?_) hAf hA
    · exact (F.continuous.measurable.comp (measurable_pi_iff.2 fun i ↦ hXm _)).sub
        (hu.measurable.comp (hXm t))
    · exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) (hub _))
    · filter_upwards [hXc] with ω hω
      exact (F.continuous.comp (continuous_pi fun i ↦ hω.comp (by fun_prop))).sub (hu.comp hω)
    · have h₁ : Integrable (fun ω ↦ F fun i : I ↦ X (t + i) ω) P :=
        Integrable.of_bound (F.continuous.measurable.comp
          (measurable_pi_iff.2 fun i ↦ hXm _)).aestronglyMeasurable ‖F‖
          (.of_forall fun ω ↦ F.norm_coe_le_norm _)
      have h₂ : Integrable (fun ω ↦ ∫ ω', F (fun i ↦ Y (X t ω) i ω') ∂P') P :=
        Integrable.of_bound (hu.measurable.comp (hXm t)).aestronglyMeasurable ‖F‖
          (.of_forall fun ω ↦ hub _)
      rw [integral_sub h₁.integrableOn h₂.integrableOn, sub_eq_zero]
      exact setIntegral_comp_eq_of_isItoDiffusion hX hY I F t hC
  rw [integral_sub, sub_eq_zero] at key
  · exact key
  · exact (Integrable.of_bound hm₁ ‖F‖ (.of_forall fun ω ↦ F.norm_coe_le_norm _)).integrableOn
  · exact (Integrable.of_bound hm₂ ‖F‖ (.of_forall fun ω ↦ hub _)).integrableOn

/-- The path of the diffusion started at `y` is a random element of the space of all paths. -/
private lemma measurable_path (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    (y : EuclideanSpace ℝ (Fin n)) : Measurable fun ω' r ↦ Y y r ω' :=
  measurable_pi_iff.2 fun _ ↦ (hY y).measurable.of_uncurry_left

/-- The law of the diffusion started at `y`, at the times of a finite set `I`, is measurable in
`y`. -/
private lemma measurable_map_finset (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    (I : Finset ℝ≥0) : Measurable fun y ↦ P'.map fun ω' (i : I) ↦ Y y i ω' := by
  have hP' := (hY 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hm : ∀ y, Measurable fun ω' (i : I) ↦ Y y i ω' := fun y ↦
    measurable_pi_iff.2 fun i ↦ (hY y).measurable.of_uncurry_left
  refine measurable_measure_of_forall_integral_boundedContinuous fun F ↦ ?_
  have he : ∀ y, ∫ z, F z ∂(P'.map fun ω' (i : I) ↦ Y y i ω') =
      ∫ ω', F (fun i ↦ Y y i ω') ∂P' := fun y ↦
    integral_map (hm y).aemeasurable F.continuous.measurable.aestronglyMeasurable
  simpa only [he] using (continuous_integral_comp_of_isItoDiffusion hY I F).measurable

/-- **The law of an Itô diffusion is a measurable function of the starting point**: the law of
`Y y` on the space of all paths, with the product σ-algebra, is a kernel. -/
theorem measurable_map_path_of_isItoDiffusion
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P') :
    Measurable fun y ↦ P'.map fun ω' r ↦ Y y r ω' := by
  have hP' := (hY 0).brownian.iIndepFun_coord.isProbabilityMeasure
  refine measurable_measure_of_forall_finset_restrict fun I S hS ↦ ?_
  have hm : ∀ y, Measurable fun ω' (i : I) ↦ Y y i ω' := fun y ↦
    measurable_pi_iff.2 fun i ↦ (hY y).measurable.of_uncurry_left
  have he : ∀ y, (P'.map fun ω' r ↦ Y y r ω') (I.restrict ⁻¹' S) =
      (P'.map fun ω' (i : I) ↦ Y y i ω') S := fun y ↦ by
    rw [Measure.map_apply (measurable_path hY y) (Finset.measurable_restrict I hS),
      Measure.map_apply (hm y) hS]
    rfl
  simpa only [he, Function.comp_def] using
    (Measure.measurable_coe hS).comp (measurable_map_finset hY I)

/-- **The strong Markov property, for laws**: let `τ` be a random time that is finite almost surely
on an event `A`, such that, for every `t`, `A ∩ {τ < t}` agrees with an event of `ℱ_t` up to a null
set. On `A`, the law of the path `r ↦ X_{τ+r}` is the mixture of the laws of the diffusions `Y y`,
with `y` distributed as `X_τ`. -/
theorem map_path_eq_bind_of_isItoDiffusion (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P') {τ : Ω → WithTop ℝ≥0} {A : Set Ω}
    (hτm : AEMeasurable (fun ω ↦ (τ ω).untopA) P) (hAf : ∀ᵐ ω ∂P, ω ∈ A → τ ω ≠ ⊤)
    (hA : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] (A ∩ {ω | τ ω < t} : Set Ω)) :
    (P.restrict A).map (fun ω r ↦ X ((τ ω).untopA + r) ω) =
      ((P.restrict A).map (stoppedValue X τ)).bind fun y ↦ P'.map fun ω' r ↦ Y y r ω' := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hP' := (hY 0).brownian.iIndepFun_coord.isProbabilityMeasure
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := (P.restrict A).map (stoppedValue X τ) with hμ
  have hXτ : AEMeasurable (stoppedValue X τ) (P.restrict A) :=
    (hX.measurable.comp_aemeasurable (hτm.prodMk aemeasurable_id)).restrict
  have hΦ : AEMeasurable (fun ω r ↦ X ((τ ω).untopA + r) ω) (P.restrict A) := by
    refine AEMeasurable.restrict ⟨fun ω r ↦ X (hτm.mk _ ω + r) ω, measurable_pi_iff.2 fun r ↦
      hX.measurable.comp ((hτm.measurable_mk.add_const r).prodMk measurable_id), ?_⟩
    filter_upwards [hτm.ae_eq_mk] with ω hω
    simp only [← hω]
  let κ : Kernel (EuclideanSpace ℝ (Fin n)) (ℝ≥0 → EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y ↦ P'.map fun ω' r ↦ Y y r ω', measurable_map_path_of_isItoDiffusion hY⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (P'.map fun ω' r ↦ Y y r ω'))⟩
  change _ = κ ∘ₘ μ
  -- the two laws agree on the sets given by the values at finitely many times
  have hcyl : ∀ s ∈ measurableCylinders fun _ : ℝ≥0 ↦ EuclideanSpace ℝ (Fin n),
      (P.restrict A).map (fun ω r ↦ X ((τ ω).untopA + r) ω) s = (κ ∘ₘ μ) s := fun s hs ↦ by
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).1 hs
    have hm : ∀ y, Measurable fun ω' (i : I) ↦ Y y i ω' := fun y ↦
      measurable_pi_iff.2 fun i ↦ (hY y).measurable.of_uncurry_left
    let κI : Kernel (EuclideanSpace ℝ (Fin n)) (I → EuclideanSpace ℝ (Fin n)) :=
      ⟨fun y ↦ P'.map fun ω' (i : I) ↦ Y y i ω', measurable_map_finset hY I⟩
    have hκI : IsMarkovKernel κI :=
      ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (P'.map fun ω' (i : I) ↦ Y y i ω'))⟩
    have hΦI : AEMeasurable (fun ω (i : I) ↦ X ((τ ω).untopA + i) ω) (P.restrict A) :=
      (Finset.measurable_restrict I).comp_aemeasurable hΦ
    have hI : (P.restrict A).map (fun ω (i : I) ↦ X ((τ ω).untopA + i) ω) = κI ∘ₘ μ := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
      have he : ∀ y, ∫ z, F z ∂(κI y) = ∫ ω', F (fun i ↦ Y y i ω') ∂P' := fun y ↦
        integral_map (hm y).aemeasurable F.continuous.measurable.aestronglyMeasurable
      rw [integral_map hΦI F.continuous.measurable.aestronglyMeasurable,
        setIntegral_comp_untopA_add_eq hX hY hτm hAf hA I F,
        integral_comp_of_forall_abs_le F.continuous.measurable F.norm_coe_le_norm]
      simp only [he]
      exact (integral_map hXτ (continuous_integral_comp_of_isItoDiffusion hY I
        F).measurable.aestronglyMeasurable).symm
    have hy : ∀ y, κI y S = κ y (cylinder I S) := fun y ↦ by
      change (P'.map fun ω' (i : I) ↦ Y y i ω') S = (P'.map fun ω' r ↦ Y y r ω') (cylinder I S)
      rw [Measure.map_apply (measurable_path hY y) hS.cylinder, Measure.map_apply (hm y) hS]
      rfl
    calc (P.restrict A).map (fun ω r ↦ X ((τ ω).untopA + r) ω) (cylinder I S)
        = (P.restrict A).map (fun ω (i : I) ↦ X ((τ ω).untopA + i) ω) S := by
          rw [Measure.map_apply_of_aemeasurable hΦ hS.cylinder,
            Measure.map_apply_of_aemeasurable hΦI hS]
          rfl
      _ = ∫⁻ y, κI y S ∂μ := by rw [hI, Measure.bind_apply hS κI.measurable.aemeasurable]
      _ = (κ ∘ₘ μ) (cylinder I S) := by
          rw [Measure.bind_apply hS.cylinder κ.measurable.aemeasurable]
          simp only [hy]
  exact ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders hcyl (hcyl _ (univ_mem_measurableCylinders _))

end RandomTimes

/-- **The right side of the strong Markov property is a Borel function** (Øksendal, (7.2.5)): let
`Y y`, `y ∈ ℝⁿ`, be Itô diffusions with the same coefficients, `Y y` started at `y` at time `0`, and
let `G` be a bounded function on the space of all paths `ℝ≥0 → ℝⁿ`, measurable for the product
σ-algebra. Then `y ↦ E'[G(Y y)]` is Borel measurable. -/
theorem measurable_integral_path_comp_of_isItoDiffusion {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {G : (ℝ≥0 → EuclideanSpace ℝ (Fin n)) → ℝ} (hG : Measurable G)
    (hGb : ∃ M, ∀ w, |G w| ≤ M) :
    Measurable fun y ↦ ∫ ω', G (fun r ↦ Y y r ω') ∂P' := by
  -- `hGb` makes the integrals finite; measurability does not need it
  have _ := hGb
  let κ : Kernel (EuclideanSpace ℝ (Fin n)) (ℝ≥0 → EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y ↦ P'.map fun ω' r ↦ Y y r ω', measurable_map_path_of_isItoDiffusion hY⟩
  have he : ∀ y, ∫ w, G w ∂(κ y) = ∫ ω', G (fun r ↦ Y y r ω') ∂P' := fun y ↦
    integral_map (measurable_path hY y).aemeasurable hG.aestronglyMeasurable
  simpa only [he] using
    (StronglyMeasurable.integral_kernel (κ := κ) hG.stronglyMeasurable).measurable

/-- **The strong Markov property for functionals of the path** (Øksendal, (7.2.5)): under the
assumptions of `condExp_comp_ae_eq_of_isStoppingTime`, let `G` be a bounded function on the space of
all paths `ℝ≥0 → ℝⁿ`, measurable for the product σ-algebra, so that `η = G(X)` is a bounded
`M_∞`-measurable random variable and `θ_τ η = G(r ↦ X_{τ+r})`. Then
`E[θ_τ η | ℱ_τ](ω) = E'[G(Y y)]` at `y = X_τ(ω)`, for almost every `ω`. -/
theorem condExp_path_comp_ae_eq_of_isStoppingTime {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {G : (ℝ≥0 → EuclideanSpace ℝ (Fin n)) → ℝ} (hG : Measurable G)
    (hGb : ∃ M, ∀ w, |G w| ≤ M) :
    P[fun ω ↦ G (fun r ↦ X ((τ ω).untopA + r) ω) | hτ.measurableSpace] =ᵐ[P]
      fun ω ↦ ∫ ω', G (fun r ↦ Y (stoppedValue X τ ω) r ω') ∂P' := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hP' := (hY 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := hX.ae_continuousOn.mono fun ω hω ↦
    continuousOn_univ.1 (hω.mono fun t _ ↦ Set.mem_Ici.2 zero_le)
  have hτm : Measurable fun ω ↦ (τ ω).untopA :=
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl).untopA
  have hΦ : Measurable fun ω r ↦ X ((τ ω).untopA + r) ω := measurable_pi_iff.2 fun r ↦
    hX.measurable.comp ((hτm.add_const r).prodMk measurable_id)
  have hXτ : Measurable (stoppedValue X τ) := hX.measurable.comp (hτm.prodMk measurable_id)
  have hκ := measurable_map_path_of_isItoDiffusion hY
  -- a version of `X_τ` that is measurable for `ℱ_τ`
  obtain ⟨ξ, hξ, hξX⟩ := exists_measurable_ae_eq_stoppedValue hX.adapted hXc hτ
  -- the integral form over the events of `ℱ_τ`, for the sets given by finitely many times
  have hPQ : ∀ (I : Finset ℝ≥0) (S : Set (I → EuclideanSpace ℝ (Fin n))), MeasurableSet S →
      ∀ C, MeasurableSet[hτ.measurableSpace] C →
        P (C ∩ (fun ω r ↦ X ((τ ω).untopA + r) ω) ⁻¹' (I.restrict ⁻¹' S)) =
          ∫⁻ ω in C, (P'.map fun ω' r ↦ Y (ξ ω) r ω') (I.restrict ⁻¹' S) ∂P := fun I S hS C hC ↦ by
    have hS' : MeasurableSet (I.restrict ⁻¹' S : Set (ℝ≥0 → EuclideanSpace ℝ (Fin n))) :=
      Finset.measurable_restrict I hS
    have hq : Measurable fun y ↦ (P'.map fun ω' r ↦ Y y r ω') (I.restrict ⁻¹' S) :=
      (Measure.measurable_coe hS').comp hκ
    have h := congrArg (fun ν ↦ ν (I.restrict ⁻¹' S)) (map_path_eq_bind_of_isItoDiffusion hX hY
      hτm.aemeasurable (A := C) (hτf.mono fun ω hω _ ↦ hω)
      fun t ↦ ⟨C ∩ {ω | τ ω < t}, measurableSet_inter_lt hτ hC t, .rfl⟩)
    rw [Measure.map_apply hΦ hS', Measure.restrict_apply (hΦ hS'), Set.inter_comm,
      Measure.bind_apply hS' hκ.aemeasurable, lintegral_map hq hXτ] at h
    rw [h]
    exact lintegral_congr_ae (ae_restrict_of_ae (hξX.mono fun ω hω ↦ by simp only [hω]))
  have h := condExp_comp_ae_eq_of_forall_finset_restrict (P := P)
    (Q := fun y ↦ P'.map fun ω' r ↦ Y y r ω') hτ.measurableSpace_le hξ hΦ
    (fun I S hS ↦ (Measure.measurable_coe (Finset.measurable_restrict I hS)).comp hκ) hPQ hG hGb
  refine h.trans (hξX.mono fun ω hω ↦ ?_)
  simp only [hω]
  exact integral_map (measurable_path hY _).aemeasurable hG.aestronglyMeasurable

/-- **The strong Markov property for Itô diffusions** (Øksendal, Theorem 7.2.4): let `X` be the Itô
diffusion started at `x` at time `0`, and let `Y y`, `y ∈ ℝⁿ`, be Itô diffusions with the same
coefficients, `Y y` started at `y` at time `0`, on one probability space `(Ω', P')`. Let `τ` be a
stopping time, finite almost surely. Then `E[f(X_{τ+h}) | ℱ_τ](ω) = E'[f(Y y h)]` at `y = X_τ(ω)`
(7.2.2), for almost every `ω`, for every bounded Borel function `f` and `h ≥ 0`. -/
theorem condExp_comp_ae_eq_of_isStoppingTime {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M)
    (h : ℝ≥0) :
    P[fun ω ↦ f (X ((τ ω).untopA + h) ω) | hτ.measurableSpace] =ᵐ[P]
      fun ω ↦ ∫ ω', f (Y (stoppedValue X τ ω) h ω') ∂P' :=
  condExp_path_comp_ae_eq_of_isStoppingTime hX hY hτ hτf (G := fun w ↦ f (w h))
    (hf.comp (measurable_pi_apply h)) (hfb.imp fun _ hM w ↦ hM (w h))

/-- **The strong Markov property at several times** (Øksendal, (7.2.4)): under the assumptions of
`condExp_comp_ae_eq_of_isStoppingTime`, let `f_1, …, f_k` be bounded Borel functions and
`h_1, …, h_k ≥ 0`. Then, for almost every `ω`,
`E[f_1(X_{τ+h_1}) ⋯ f_k(X_{τ+h_k}) | ℱ_τ](ω) = E'[f_1(Y y h_1) ⋯ f_k(Y y h_k)]` at `y = X_τ(ω)`.
The times need not be in increasing order. -/
theorem condExp_prod_comp_ae_eq_of_isStoppingTime {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτf : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {k : ℕ}
    {f : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, Measurable (f i))
    (hfb : ∀ i, ∃ M, ∀ y, |f i y| ≤ M) (h : Fin k → ℝ≥0) :
    P[fun ω ↦ ∏ i, f i (X ((τ ω).untopA + h i) ω) | hτ.measurableSpace] =ᵐ[P]
      fun ω ↦ ∫ ω', ∏ i, f i (Y (stoppedValue X τ ω) (h i) ω') ∂P' := by
  choose M hM using hfb
  refine condExp_path_comp_ae_eq_of_isStoppingTime hX hY hτ hτf (G := fun w ↦ ∏ i, f i (w (h i)))
    (Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply (h i)))
    ⟨∏ i, M i, fun w ↦ ?_⟩
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hM i _

end AnalysisBase.Stochastic
