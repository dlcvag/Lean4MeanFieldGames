/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MatherTimeAverages

/-!
# Mather's minimization problem over flow-invariant measures (Theorem 7.9)

Helper file for `PDEBase.Control.MatherMeasures`: formalizes Theorem 7.9 (`thm: another char of H
bar at 0`, `chapter-weakkam.tex`, lines 337–343, proof lines 355–397) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: `-c` is the least value of `∫ L dμ` over all
flow-invariant probability measures `μ` on `𝕋ⁿ × ℝⁿ` of finite action.

## Proof outline

* **Lower bound (`neg_le_integral_of_isFlowInvariant`):** Given a continuous periodic cell
  solution `v` at `c`, `action_inequality_Icc` along `[0, 1]` on each orbit of the Euler–Lagrange
  flow gives `v(π Φ₁(q)) - v(π q) ≤ ∫₀¹ (L(Φ_s(q)) + c) ds`. Integrating over any flow-invariant
  probability measure `μ` of finite action kills the left-hand side by invariance, and Fubini's
  theorem reduces the right-hand side to `(∫ L dμ) + c`.
* **Attainment (`isLeast_integral_flowInvariant_aux`):** `exists_timeAverage_matherMeasure` supplies
  a flow-invariant probability measure of finite action attaining `-c`.

## Main declarations

* `PDEBase.Control.neg_le_integral_of_isFlowInvariant`
* `PDEBase.Control.isLeast_integral_flowInvariant_aux`
* `PDEBase.Control.integral_eq_neg_of_isMatherMeasure`
* `PDEBase.Control.isMatherMeasure_of_integral_eq_neg`
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology intervalIntegral

open scoped BoundedContinuousFunction NNReal

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

private lemma periodic_section_quotient_min {E : Type*} {f : Euc n → E} (hf : IsPeriodic f)
    (x : Euc n) : f (torusSection n (torusQuotient n x)) = f x := by
  have h : torusQuotient n (torusSection n (torusQuotient n x)) = torusQuotient n x :=
    (cellEquiv n).symm_apply_apply (torusQuotient n x)
  obtain ⟨k, hk⟩ := (torusQuotient_eq_iff _ _).1 h
  rw [hk]
  exact hf k x

private lemma torusLagrangian_flow_eq (hL : IsPeriodicTonelli L θ) (s : ℝ) (q : TorusPhase n) :
    torusLagrangian L (torusEulerLagrangeFlow L s q) =
      L (eulerLagrangeFlow L s (torusPhaseLift n q)).1
        (eulerLagrangeFlow L s (torusPhaseLift n q)).2 := by
  unfold torusLagrangian torusEulerLagrangeFlow torusPhaseProj
  simp only
  exact periodic_section_quotient_min (hL.periodic _) _

/-- **Lower bound for flow-invariant probability measures** (Tran, `chapter-weakkam.tex`, lines
360–374): if `c` is a cell constant of `H = hamOfTonelli L` at `0` and `μ` is a flow-invariant
probability measure on `𝕋ⁿ × ℝⁿ` for which `L` is integrable, then `-c ≤ ∫ L dμ`. -/
theorem neg_le_integral_of_isFlowInvariant (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) (μ : ProbabilityMeasure (TorusPhase n))
    (hμ : IsFlowInvariant L (μ : Measure (TorusPhase n)))
    (hL_int : Integrable (torusLagrangian L) (μ : Measure (TorusPhase n))) :
    -c ≤ ∫ q, torusLagrangian L q ∂(μ : Measure (TorusPhase n)) := by
  obtain ⟨v, hv_cont, hv_per, hv⟩ := hc
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨Kv, hKv⟩ := hH.exists_lipschitz_of_subsolution 0 c hv_cont
    (by simpa only [zero_add] using hv.1)
  have hv_sub : v ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c :=
    ⟨⟨Kv, hKv⟩, hv_per, by simpa only [zero_add] using hv.1⟩
  let m : Measure (TorusPhase n) := (μ : Measure (TorusPhase n))
  have hm_prob : IsProbabilityMeasure m := μ.prop
  have hflow_cont : Continuous (fun p : ℝ × TorusPhase n => torusEulerLagrangeFlow L p.1 p.2) :=
    continuous_torusEulerLagrangeFlow hL
  have hL_cont : Continuous (torusLagrangian L) := continuous_torusLagrangian hL
  let F : ℝ × TorusPhase n → ℝ := fun p => torusLagrangian L (torusEulerLagrangeFlow L p.1 p.2)
  have hF_meas : Measurable F := (hL_cont.comp hflow_cont).measurable
  have hL_meas : Measurable (torusLagrangian L) := hL_cont.measurable
  have hinv_int : ∀ s : ℝ, ∫ q, F (s, q) ∂m = ∫ q, torusLagrangian L q ∂m := by
    intro s
    have hs_meas : Measurable (torusEulerLagrangeFlow L s) :=
      (hflow_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [← integral_map hs_meas.aemeasurable hL_meas.aestronglyMeasurable, (hμ s).map_eq]
  have hint_prod : Integrable F ((volume.restrict (Ioc (0 : ℝ) 1)).prod m) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => ?_, ?_⟩
    · exact ((hμ s).integrable_comp hL_meas.aestronglyMeasurable).2 hL_int
    · have hnorm_eq : (fun s : ℝ => ∫ q, ‖F (s, q)‖ ∂m) =
          fun _ => ∫ q, ‖torusLagrangian L q‖ ∂m := by
        funext s
        have hs_meas : Measurable (torusEulerLagrangeFlow L s) :=
          (hflow_cont.comp (continuous_const.prodMk continuous_id)).measurable
        rw [← integral_map hs_meas.aemeasurable hL_meas.norm.aestronglyMeasurable, (hμ s).map_eq]
      rw [hnorm_eq]
      exact integrable_const _
  have hswap := integral_integral_swap (f := fun s q => F (s, q)) hint_prod
  have hF_eq_int : ∫ q, (∫ s in Ioc (0 : ℝ) 1, F (s, q)) ∂m =
      ∫ q, torusLagrangian L q ∂m := by
    rw [← hswap]
    have hconst : (fun s : ℝ => ∫ q, F (s, q) ∂m) = fun _ => ∫ q, torusLagrangian L q ∂m :=
      funext hinv_int
    rw [hconst, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
      sub_zero, one_mul]
  let vT : TorusPhase n → ℝ := fun q => v (torusSection n q.1)
  have hvT_cont : Continuous vT := (continuous_torusLiftFn hv_cont hv_per).comp continuous_fst
  obtain ⟨Mv_raw, hMv⟩ := exists_bound_periodic_prod (f := fun z : Euc n × Euc n => v z.1)
    (hv_cont.comp continuous_fst) (fun k y _ => hv_per k y) 0
  have hvT_bdd : ∀ q, ‖vT q‖ ≤ max Mv_raw 0 := fun q =>
    (by simpa using hMv (torusSection n q.1) 0 (by simp : ‖(0 : Euc n)‖ ≤ 0) :
      |vT q| ≤ Mv_raw).trans (le_max_left _ _)
  have hvT_int : Integrable vT m :=
    Integrable.mono' (integrable_const (max Mv_raw 0)) hvT_cont.aestronglyMeasurable
      (ae_of_all _ hvT_bdd)
  have hvT1_int : Integrable (fun q => vT (torusEulerLagrangeFlow L 1 q)) m :=
    ((hμ 1).integrable_comp hvT_cont.measurable.aestronglyMeasurable).2 hvT_int
  have hvT_inv : ∫ q, (vT (torusEulerLagrangeFlow L 1 q) - vT q) ∂m = 0 := by
    rw [integral_sub hvT1_int hvT_int]
    have h1_meas : Measurable (torusEulerLagrangeFlow L 1) :=
      (hflow_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [← integral_map h1_meas.aemeasurable hvT_cont.aestronglyMeasurable, (hμ 1).map_eq, sub_self]
  have hpoint : ∀ q : TorusPhase n,
      vT (torusEulerLagrangeFlow L 1 q) - vT q ≤ (∫ s in Ioc (0 : ℝ) 1, F (s, q)) + c := by
    intro q
    obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL (torusPhaseLift n q)
    have hflow_eq : ∀ t, eulerLagrangeFlow L t (torusPhaseLift n q) = (γ t, deriv γ t) :=
      eulerLagrangeFlow_eq hL hγ hγ0 hγd0
    have hact := action_inequality_Icc hL hv_sub zero_le_one (hγ.1.contDiffOn)
    have h0 : v (γ 0) = vT q := by
      rw [hγ0]
      rfl
    have h1 : v (γ 1) = vT (torusEulerLagrangeFlow L 1 q) := by
      have h1_eq : (eulerLagrangeFlow L 1 (torusPhaseLift n q)).1 = γ 1 := by
        rw [hflow_eq 1]
      change v (γ 1) = v (torusSection n (torusQuotient n (eulerLagrangeFlow L 1
        (torusPhaseLift n q)).1))
      rw [periodic_section_quotient_min hv_per, h1_eq]
    have hderiv_eq : ∀ s ∈ uIcc (0 : ℝ) 1, derivWithin γ (Icc 0 1) s = deriv γ s := by
      intro s hs
      exact (hγ.1.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ (by simpa [uIcc_of_le zero_le_one] using hs))
    have hint_L : IntervalIntegrable (fun s => F (s, q)) volume 0 1 :=
      (hL_cont.comp (hflow_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
        0 1
    have hcongr : (∫ s in (0 : ℝ)..1, (L (γ s) (derivWithin γ (Icc 0 1) s) + c)) =
        (∫ s in Ioc (0 : ℝ) 1, F (s, q)) + c := by
      rw [intervalIntegral.integral_add]
      · simp only [intervalIntegral.integral_const, sub_zero, one_smul]
        congr 1
        rw [← intervalIntegral.integral_of_le zero_le_one]
        refine intervalIntegral.integral_congr fun s hs => ?_
        dsimp only [F]
        rw [hderiv_eq s hs, torusLagrangian_flow_eq hL s q, hflow_eq s]
      · refine hint_L.congr fun s hs => ?_
        rw [uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hs.1.le, hs.2⟩
        dsimp only [F]
        rw [hderiv_eq s hs', torusLagrangian_flow_eq hL s q, hflow_eq s]
      · exact intervalIntegrable_const
    rw [h0, h1, hcongr] at hact
    exact hact
  have hRHS_int : Integrable (fun q => (∫ s in Ioc (0 : ℝ) 1, F (s, q)) + c) m :=
    hint_prod.integral_prod_right.add (integrable_const c)
  have hv_sub_int : Integrable (fun q => vT (torusEulerLagrangeFlow L 1 q) - vT q) m :=
    hvT1_int.sub hvT_int
  have hint_mono := integral_mono hv_sub_int hRHS_int hpoint
  rw [hvT_inv, integral_add hint_prod.integral_prod_right (integrable_const c),
    hF_eq_int, MeasureTheory.integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at hint_mono
  linarith

/-- **Theorem 7.9** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: another char of H bar at 0`, `chapter-weakkam.tex`, lines 337–343): `-c` is the least value
of `∫ L dμ` over flow-invariant probability measures of finite action. -/
theorem isLeast_integral_flowInvariant_aux (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    IsLeast {r : ℝ | ∃ μ : ProbabilityMeasure (TorusPhase n),
      IsFlowInvariant L (μ : Measure (TorusPhase n)) ∧
        Integrable (torusLagrangian L) (μ : Measure (TorusPhase n)) ∧
        r = ∫ q, torusLagrangian L q ∂(μ : Measure (TorusPhase n))} (-c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv_cont, hv_per, hv⟩ := id hc
    obtain ⟨μ, hinv, _, hL_int, heq, -⟩ :=
      exists_timeAverage_matherMeasure hL hv_cont hv_per hv 0
    exact ⟨μ, hinv, hL_int, heq.symm⟩
  · rintro r ⟨μ, hinv, hL_int, rfl⟩
    exact neg_le_integral_of_isFlowInvariant hL hc μ hinv hL_int

/-- Every Mather measure attains the minimum `-c` of Theorem 7.9. -/
lemma integral_eq_neg_of_isMatherMeasure (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) (μ : ProbabilityMeasure (TorusPhase n))
    (hμ : IsMatherMeasure L μ) :
    ∫ q, torusLagrangian L q ∂(μ : Measure (TorusPhase n)) = -c := by
  obtain ⟨v, hv_cont, hv_per, hv⟩ := id hc
  obtain ⟨μ₀, hinv₀, _, hL_int₀, heq₀, -⟩ :=
    exists_timeAverage_matherMeasure hL hv_cont hv_per hv 0
  have hle : ∫ q, torusLagrangian L q ∂(μ : Measure (TorusPhase n)) ≤ -c :=
    heq₀ ▸ hμ.2.2 μ₀ hinv₀ hL_int₀
  have hge : -c ≤ ∫ q, torusLagrangian L q ∂(μ : Measure (TorusPhase n)) :=
    neg_le_integral_of_isFlowInvariant hL hc μ hμ.1 hμ.2.1
  exact le_antisymm hle hge

/-- A flow-invariant probability measure of finite action attaining `-c` is a Mather measure. -/
lemma isMatherMeasure_of_integral_eq_neg (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) (μ : ProbabilityMeasure (TorusPhase n))
    (hinv : IsFlowInvariant L (μ : Measure (TorusPhase n)))
    (hL_int : Integrable (torusLagrangian L) (μ : Measure (TorusPhase n)))
    (heq : ∫ q, torusLagrangian L q ∂(μ : Measure (TorusPhase n)) = -c) :
    IsMatherMeasure L μ :=
  ⟨hinv, hL_int, fun ν hν hν_int =>
    heq.symm ▸ neg_le_integral_of_isFlowInvariant hL hc ν hν hν_int⟩

end PDEBase.Control

end
