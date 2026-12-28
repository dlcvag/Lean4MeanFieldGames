/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.AugmentedFiltration
import AnalysisBase.Stochastic.BrownianExistence
import AnalysisBase.Stochastic.BrownianOfUnitIntegrand
import AnalysisBase.Stochastic.ItoIntegralChangeOfIntegrator
import AnalysisBase.Stochastic.ItoProcessMultidimBrownian

/-!
# Weak solutions of Tanaka's equation (Øksendal, Example 5.3.2)

Tanaka's equation is `dX_t = sign(X_t) dB_t`, `X_0 = 0`, where `sign(x) = 1` for `x ≥ 0` and
`sign(x) = -1` for `x < 0`. Øksendal, *Stochastic Differential Equations*, Example 5.3.2, finds a
weak solution by choosing for `X` any Brownian motion and setting `B_t = ∫_0^t sign(X_s) dX_s`.
Then `B` is a Brownian motion for the filtration (the "if" half of Theorem 8.4.2,
`exists_isFilteredPreBrownianReal_itoIntegralW`), and by the change of integrator
(`itoIntegral_ae_eq_itoIntegral_mul`), `∫_0^t sign(X_s) dB_s = ∫_0^t sign(X_s)² dX_s = X_t`.

Every weak solution is a Brownian motion for its filtration (`isFilteredPreBrownianReal_of_tanaka`),
so any two weak solutions have the finite-dimensional laws of Brownian motion, which is the
example's weak uniqueness.

The book's sign is written out, since Mathlib's `Real.sign 0 = 0`.

## Main results

* `AnalysisBase.Stochastic.exists_isContinuousItoProcess_tanaka`: every Brownian motion `X`, for a
  filtration whose `ℱ_0` contains the null sets, solves Tanaka's equation for a Brownian motion
  `B = ∫ sign(X) dX`.
* `AnalysisBase.Stochastic.exists_weak_solution_tanaka`: Tanaka's equation has a weak solution.
* `AnalysisBase.Stochastic.map_eq_map_of_tanaka`: any two weak solutions have the same
  finite-dimensional distributions.
-/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Every Brownian motion solves Tanaka's equation weakly** (Øksendal, Example 5.3.2): let `X`
be a real Brownian motion for `ℱ`, jointly measurable with almost every path continuous, where
`ℱ_0` contains the measurable null sets. Then `B_t = ∫_0^t sign(X_s) dX_s` has a version that is
a Brownian motion for `ℱ`, jointly measurable with every path continuous, and
`dX_t = sign(X_t) dB_t` with `X_0 = 0`. -/
theorem exists_isContinuousItoProcess_tanaka {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hX : IsFilteredPreBrownianReal X ℱ P) (hXm : Measurable (Function.uncurry X))
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsFilteredPreBrownianReal B ℱ P ∧ Measurable (Function.uncurry B) ∧
      (∀ ω, Continuous fun t ↦ B t ω) ∧
      (∀ t, B t =ᵐ[P] itoIntegralW X ℱ P 0 t (fun s ω ↦ if 0 ≤ X s ω then 1 else -1)) ∧
      IsContinuousItoProcess X (fun _ _ ↦ 0) (fun t ω ↦ if 0 ≤ X t ω then 1 else -1) B ℱ P ∧
      X 0 =ᵐ[P] 0 := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  set v : ℝ≥0 → Ω → ℝ := fun t ω ↦ if 0 ≤ X t ω then 1 else -1 with hv_def
  have hvm : Measurable (Function.uncurry v) :=
    Measurable.ite (measurableSet_le measurable_const hXm) measurable_const measurable_const
  have hva : Adapted ℱ v := fun t ↦
    Measurable.ite (measurableSet_le measurable_const (hX.adapted t)) measurable_const
      measurable_const
  have hv1 : ∀ t ω, v t ω ^ 2 = 1 := fun t ω ↦ by
    simp only [hv_def]
    split_ifs <;> norm_num
  have hvabs : ∀ t ω, |v t ω| ≤ 1 := fun t ω ↦ by
    simp only [hv_def]
    split_ifs <;> norm_num
  have hvv : (fun s ω ↦ v s ω * v s ω) = fun _ _ ↦ (1 : ℝ) := by
    funext s ω
    simp only [hv_def]
    split_ifs <;> norm_num
  have hvL2 : ∀ T, MemLp (Function.uncurry v) 2 ((timeVolume 0 T).prod P) := fun T ↦
    MemLp.of_bound hvm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact hvabs z.1 z.2)
  have h1L2 : ∀ T, MemLp (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) 2
      ((timeVolume 0 T).prod P) := fun T ↦ memLp_const 1
  obtain ⟨B, hBm, -, hBc, hBX, hB⟩ :=
    exists_isFilteredPreBrownianReal_itoIntegralW hX hXm hXc hnull hvm hva hv1
  refine ⟨B, hB, hBm, hBc, hBX, ?_, hX.eval_zero_ae_eq_zero⟩
  refine
    { mem_itoClassW := fun T ↦ ⟨hvm, hva, ae_of_all _ fun ω ↦ by
        simp only [hv1, ENNReal.ofReal_one, lintegral_one]
        exact measure_lt_top _ _⟩
      measurable_drift := measurable_const
      adapted_drift := fun _ ↦ measurable_const
      ae_lintegral_drift_lt_top := ae_of_all _ fun _ _ ↦ by simp
      ae_eq := fun t ↦ ?_
      measurable := hXm
      adapted := hX.adapted
      ae_continuous := hXc }
  -- `∫_0^t sign(X) dB = ∫_0^t sign(X)² dX = ∫_0^t 1 dX = X_t`.
  have h1 := itoIntegralW_ae_eq_itoIntegral hB (zero_le) hvm hva (hvL2 t)
  have h2 := itoIntegral_ae_eq_itoIntegral_mul hX hB hvm hva hvabs (T := t)
    (fun s _ ↦ hBX s) hvm hva (hvL2 t)
  rw [hvv] at h2
  have h3 := itoIntegralW_ae_eq_itoIntegral hX (zero_le) (f := fun _ _ ↦ (1 : ℝ))
    measurable_const (fun _ ↦ measurable_const) (h1L2 t)
  have h4 := itoIntegralW_one_ae hX hXc t
  filter_upwards [h1, h2, h3, h4, hX.eval_zero_ae_eq_zero] with ω h1 h2 h3 h4 h0
  change X t ω = X 0 ω + ∫ _, (0 : ℝ) ∂(timeVolume 0 t) + itoIntegralW B ℱ P 0 t v ω
  rw [integral_zero, h1, h2, ← h3, h4, h0]
  ring

/-- **Tanaka's equation has a weak solution** (Øksendal, Example 5.3.2): on some probability
space there are a filtration `ℱ`, a Brownian motion `B` for `ℱ`, jointly measurable with every path
continuous, and a continuous Itô process `X` with `dX_t = sign(X_t) dB_t` and `X_0 = 0`. -/
theorem exists_weak_solution_tanaka :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (X B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsFilteredPreBrownianReal B ℱ P ∧
        Measurable (Function.uncurry B) ∧ (∀ ω, Continuous fun t ↦ B t ω) ∧
        IsContinuousItoProcess X (fun _ _ ↦ 0) (fun t ω ↦ if 0 ≤ X t ω then 1 else -1) B ℱ P ∧
        X 0 =ᵐ[P] 0 := by
  obtain ⟨Ω, mΩ, P, W, ℱ, hP, hWm, hWc, hW⟩ := exists_isFilteredPreBrownianReal
  have hW' : IsFilteredPreBrownianReal W (Filtration.supNull ℱ P) P :=
    hW.of_sup_null fun _ ↦ rfl
  have hnull : ∀ s, MeasurableSet s → P s = 0 →
      MeasurableSet[Filtration.supNull ℱ P 0] s := fun s hs hPs ↦
    (le_sup_right : nullSigma P ≤ ℱ 0 ⊔ nullSigma P) s
      (MeasurableSpace.measurableSet_generateFrom ⟨hs, hPs⟩)
  obtain ⟨B, hB, hBm, hBc, -, hX, hX0⟩ :=
    exists_isContinuousItoProcess_tanaka hW' hWm (ae_of_all _ hWc) hnull
  exact ⟨Ω, mΩ, P, Filtration.supNull ℱ P, W, B, hP, hB, hBm, hBc, hX, hX0⟩

/-- The finite-dimensional laws of a real pre-Brownian motion at any times `t : Fin k → ℝ≥0`
(repetitions allowed) depend only on the times (used for Øksendal, Example 5.3.2). -/
private lemma map_eval_eq_of_isPreBrownianReal {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {X : ℝ≥0 → Ω → ℝ} {X' : ℝ≥0 → Ω' → ℝ} {P : Measure Ω}
    {P' : Measure Ω'} (hX : IsPreBrownianReal X P) (hX' : IsPreBrownianReal X' P')
    (hXm : ∀ t, Measurable (X t)) (hX'm : ∀ t, Measurable (X' t)) {k : ℕ}
    (t : Fin k → ℝ≥0) :
    P.map (fun ω i ↦ X (t i) ω) = P'.map (fun ω i ↦ X' (t i) ω) := by
  classical
  set I : Finset ℝ≥0 := Finset.univ.image t
  have hmem : ∀ i, t i ∈ I := fun i ↦ Finset.mem_image_of_mem t (Finset.mem_univ i)
  set F : (I → ℝ) → (Fin k → ℝ) := fun y i ↦ y ⟨t i, hmem i⟩
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hR : Measurable fun ω (j : I) ↦ X j ω := measurable_pi_iff.mpr fun j ↦ hXm j
  have hR' : Measurable fun ω (j : I) ↦ X' j ω := measurable_pi_iff.mpr fun j ↦ hX'm j
  have hcomp : (fun ω i ↦ X (t i) ω) = F ∘ fun ω (j : I) ↦ X j ω := rfl
  have hcomp' : (fun ω i ↦ X' (t i) ω) = F ∘ fun ω (j : I) ↦ X' j ω := rfl
  have hlaw : P.map (fun ω (j : I) ↦ X j ω) = P'.map (fun ω (j : I) ↦ X' j ω) :=
    (hX.hasLaw I).map_eq.trans (hX'.hasLaw I).map_eq.symm
  rw [hcomp, hcomp', ← Measure.map_map hF hR, ← Measure.map_map hF hR', hlaw]

/-- **Weak uniqueness for Tanaka's equation** (Øksendal, Example 5.3.2): any two weak solutions,
on two probability spaces, have the same finite-dimensional distributions, since both are
Brownian motions (`isFilteredPreBrownianReal_of_tanaka`). -/
theorem map_eq_map_of_tanaka {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {B X : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hX : IsContinuousItoProcess X (fun _ _ ↦ 0) (fun t ω ↦ if 0 ≤ X t ω then 1 else -1) B ℱ P)
    (hX0 : X 0 =ᵐ[P] 0) {B' X' : ℝ≥0 → Ω' → ℝ} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    (hB' : IsFilteredPreBrownianReal B' ℱ' P') (hBm' : Measurable (Function.uncurry B'))
    (hBc' : ∀ᵐ ω ∂P', Continuous fun t ↦ B' t ω)
    (hX' : IsContinuousItoProcess X' (fun _ _ ↦ 0)
      (fun t ω ↦ if 0 ≤ X' t ω then 1 else -1) B' ℱ' P')
    (hX0' : X' 0 =ᵐ[P'] 0) {k : ℕ} (t : Fin k → ℝ≥0) :
    P.map (fun ω i ↦ X (t i) ω) = P'.map (fun ω i ↦ X' (t i) ω) :=
  map_eval_eq_of_isPreBrownianReal
    (isFilteredPreBrownianReal_of_tanaka hB hBm hBc hX hX0).toIsPreBrownianReal
    (isFilteredPreBrownianReal_of_tanaka hB' hBm' hBc' hX' hX0').toIsPreBrownianReal
    (fun _ ↦ hX.measurable.comp measurable_prodMk_left)
    (fun _ ↦ hX'.measurable.comp measurable_prodMk_left) t

end AnalysisBase.Stochastic
