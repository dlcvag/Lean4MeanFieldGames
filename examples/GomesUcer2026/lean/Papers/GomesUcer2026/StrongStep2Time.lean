/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Trace
import Papers.GomesUcer2026.StrongMuImproved
import AnalysisBase.BoundedVariation.CylinderBVProduct

/-!
# Step 2: the time derivative of `υ_n`, `eq:upsilon_t.singular.removed`

Gomes and Üçer, proof of Proposition `lem:hjb-limsup` (`main.tex` 2392-2412): since
`(υ*)_t^s ≥ 0` (`upsilon.jumps.forward`),

`-(υ_n)_t(z) ≤ ∫ (-(υ*)_t^{ac})(z') K_{ξ_n,τ_n}(z' - z) dz'` for `t > 0`,

with `(υ*)_t^{ac} = υ_t^{ac}` on `(0,T)` and `0` for `t > T`.

* `timeDeriv_upsilonTest`: `(υ_n)_t` is the time derivative of the half mollification of `υ*`;
* `neg_timeDeriv_upsilonTest_le`: the inequality above.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Time

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d}
  {τυ : SignedMeasure (Q d)} {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- The pairing of a nonnegative `C¹` test with `υ_t`, with the singular part dropped. -/
theorem integral_rnDeriv_le_test (hτ : τυ.variation (openCylinder d T)ᶜ = 0)
    (hs : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τυ.singularPart (cylinderMeasure d T) A)
    (φ : C1PeriodicTest d) (hφ : ∀ z, 0 ≤ φ.toCylinder z) :
    ∫ z, φ.toCylinder z * τυ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T ≤
      ∫ᵛ z, φ.toCylinder z ∂•τυ := by
  obtain ⟨M, hM0, hM⟩ := test_bound φ T
  set S : Set (Q d) := openCylinder d T with hS
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  set ψ : Q d → ℝ := S.indicator φ.toCylinder with hψ
  have hψm : Measurable ψ := (measurable_toCylinder φ).indicator hSm
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => indicator_nonneg (fun w _ => hφ w) z
  have hψM : ∀ z, |ψ z| ≤ M := by
    intro z
    by_cases hz : z ∈ S
    · rw [hψ, indicator_of_mem hz]
      exact hM z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2
    · rw [hψ, indicator_of_notMem hz]; simpa using hM0
  have hvar : ∀ᵐ z ∂τυ.variation, z ∈ S := mem_ae_iff.mpr hτ
  have e1 : ∫ᵛ z, φ.toCylinder z ∂•τυ = ∫ᵛ z, ψ z ∂•τυ := by
    refine VectorMeasure.integral_congr_ae ?_
    filter_upwards [hvar] with z hz
    simp only [hψ, indicator_of_mem hz]
  have e2 : ∫ z, φ.toCylinder z * τυ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T =
      ∫ z, ψ z * τυ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_cyl d T] with z hz
    have : z ∈ S := ⟨hz, mem_univ _⟩
    simp only [hψ, indicator_of_mem this]
  rw [e1, e2]
  exact integral_mul_rnDeriv_le (cylinderMeasure d T) τυ hs hψm hψ0
    (C := M) fun z => (le_abs_self _).trans (hψM z)

/-- The time derivative of `υ_n` is that of the half mollification of `υ*`
(the other two terms of `upsilon_n.defined` do not depend on `t`). -/
theorem timeDeriv_upsilonTest {τυ : SignedMeasure (Q d)} (M : Mollifiers d)
    (P : Step2Params d T τυ) (hT : 0 < T) (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ)
    (q : Q d) :
    (upsilonTest D M P hT hυ n).timeDeriv q =
      fderiv ℝ (halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
        (extendTerminal T υ (terminalValue D))) (cylinderSection d q) (1, 0) := by
  have hH : ContDiff ℝ ∞ (halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
      (extendTerminal T υ (terminalValue D))) :=
    contDiff_halfMollify (contDiff_halfKernel M.smooth_t M.smooth_x)
      (hasCompactSupport_halfKernel M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n))
      (locallyIntegrable_extendTerminal hT hυ (integrable_terminalValue D))
  have hHd := hH.differentiable (by simp)
  set z := cylinderSection d q with hz
  set hm := halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
    (extendTerminal T υ (terminalValue D)) with hhm
  have hs : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ((T : ℝ), p.2))
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z :=
    (hasFDerivAt_const T z).prodMk hasFDerivAt_snd
  have hse : (ContinuousLinearMap.prod (0 : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (1, 0) = 0 := by simp
  have h1 := (hHd (T, z.2)).hasFDerivAt.comp z hs
  have h2 := ((D.uT.contDiff.differentiable (by simp)) (T, z.2)).hasFDerivAt.comp z hs
  have h3 := ((hHd z).hasFDerivAt.add h2).sub h1
  change fderiv ℝ (upsilonTest D M P hT hυ n).toFun z (1, 0) = _
  have h4 : HasFDerivAt (upsilonTest D M P hT hυ n).toFun _ z := h3
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hse, map_zero]
  ring

/-- **`eq:upsilon_t.singular.removed`** (`main.tex` 2405-2412): for `t > 0`,
`-(υ_n)_t(z) ≤ (K_n * (-(υ*)_t^{ac}))(z)`, `(υ*)_t^{ac} = υ_t^{ac}` on `(0,T)` and `0` after. -/
theorem neg_timeDeriv_upsilonTest_le {τυ : SignedMeasure (Q d)} (M : Mollifiers d)
    (P : Step2Params d T τυ) (hT : 0 < T) (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (n : ℕ)
    (q : Q d) (hq : 0 < q.1) :
    -(upsilonTest D M P hT hυ.bv.2.1 n).timeDeriv q ≤
      halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
        (extendTerminal T (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0))
        (cylinderSection d q) := by
  have hτ0 := P.τ_pos n
  set K := halfKernel M.ζt M.ζx (P.τ n) (P.ξ n) with hKdef
  have hK : ContDiff ℝ ∞ K := contDiff_halfKernel M.smooth_t M.smooth_x
  have hKc : HasCompactSupport K :=
    hasCompactSupport_halfKernel M.supp_t M.supp_x hτ0 (P.ξ_pos n)
  have hKt : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), v.1 ≤ 0 → K v = 0 := fun v hv =>
    halfKernel_eq_zero_of_not_mem M.supp_t hτ0 (Or.inl hv)
  have hK0 : ∀ v, 0 ≤ K v := fun v =>
    halfKernel_nonneg M.nonneg_t M.nonneg_x hτ0 (P.ξ_pos n) v
  set z := cylinderSection d q with hz
  have hz0 : 0 < z.1 := hq
  set φ := kernelTest hK hKc z with hφ
  have hrn : Integrable (τυ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    τυ.integrable_rnDeriv _
  -- the lower bound for `(υ*)_t` tested against the kernel
  have hI := integral_rnDeriv_le_test (d := d) (T := T) hυ.bv.2.2.2.1 hυ.sing_nonneg φ
    (fun w => kernelTest_nonneg hK hKc hK0 z _)
  have hge := fderiv_halfMollify_time_ge hυ.bv hυ.traces (integrable_terminalValue D)
    hυ.terminal_le hK hKc hKt hK0 hz0 (I₀ := ∫ w, φ.toCylinder w *
      τυ.rnDeriv (cylinderMeasure d T) w ∂cylinderMeasure d T) hI
  have htd := timeDeriv_upsilonTest D M P hT hυ.bv.2.1 n q
  -- the pairing as a half mollification of the extension of `υ_t^{ac}`
  set B : ℝ := max T (z.1 + P.τ n + 1) with hB
  have hTB : T ≤ B := le_max_left _ _
  have hbz : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), B - z.1 ≤ v.1 → K v = 0 := fun v hv =>
    halfKernel_eq_zero_of_not_mem M.supp_t hτ0 (Or.inr (by
      have := le_max_right T (z.1 + P.τ n + 1); linarith))
  set rnE : Q d → ℝ := extendTerminal T (fun w => τυ.rnDeriv (cylinderMeasure d T) w)
    (fun _ => 0) with hrnE
  have hrnEint : Integrable rnE (cylinderMeasure d B) :=
    integrable_extendTerminal hT hrn (integrable_zero _ _ _) B
  have hmoll := halfMollify_eq_integral_test hK hKc hKt hz0.le hbz hrnEint
  have hred : ∫ w, rnE w * φ.toCylinder w ∂cylinderMeasure d B =
      ∫ w, φ.toCylinder w * τυ.rnDeriv (cylinderMeasure d T) w ∂cylinderMeasure d T := by
    set S : Set (Q d) := Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) with hS
    have hae : ∀ᵐ w ∂cylinderMeasure d B, w.1 ∈ Ioo 0 B :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have h1 : ∫ w in S, rnE w * φ.toCylinder w ∂cylinderMeasure d B =
        ∫ w, rnE w * φ.toCylinder w ∂cylinderMeasure d B := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [hae] with w hw hwS
      have : ¬ w.1 < T := fun h => hwS ⟨⟨hw.1, h⟩, mem_univ _⟩
      simp [hrnE, extendTerminal_of_ge hT (not_lt.1 this)]
    rw [← h1]
    show ∫ w, rnE w * φ.toCylinder w ∂((cylinderMeasure d B).restrict S) = _
    rw [hS, cylinderMeasure_restrict_eq (d := d) hTB]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_cyl d T] with w hw
    simp only [hrnE, extendTerminal_of_mem hw.1 hw.2]
    ring
  have hneg : halfMollify K (extendTerminal T (fun w => -(τυ.rnDeriv (cylinderMeasure d T) w))
      (fun _ => 0)) z = -halfMollify K rnE z := by
    have e : extendTerminal T (fun w => -(τυ.rnDeriv (cylinderMeasure d T) w))
        (fun _ => (0 : ℝ)) = fun w => -(rnE w) := by
      funext w
      simp only [hrnE, extendTerminal]
      split_ifs <;> simp
    rw [e]
    unfold halfMollify
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp [periodicLift]
  rw [hneg, hmoll, hred, htd]
  linarith

end Time

end

end Papers.GomesUcer2026
