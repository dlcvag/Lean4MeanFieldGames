/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Assembly
import AnalysisBase.BoundedVariation.HalfMollifierComparison

/-!
# Step 2: the mollifiers and the approximating sequence `υ_n`

Gomes and Üçer, `main.tex` 1239 (`kernel-mollification`), 2260-2290 (`eq:upsilon-mollified`,
`upsilon_n.defined`).

* `Mollifiers d`: the two bumps `ζ̂` (time, support in `(0,1)`) and `ζ̄` (space, support in the unit
  ball), nonnegative, smooth, of integral one, and `exists_mollifiers`;
* `correctedTest`: `υ_n(z) = υ_{ξ,τ}(z) + u_T(z.2) - υ_{ξ,τ}(T, z.2)` as a periodic `C¹` test.
  By `halfMollify_halfKernel_terminal`, `υ_{ξ,τ}(T,x) = ∫ u_T(x') ξ^{-d} ζ̄((x'-x)/ξ) dx'`
  (`torusMollify`), so this is the paper's `υ_n`; the terminal value is `u_T` by definition.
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

section Mollifiers

/-- The mollifiers of the paper: `ζ̂` in time, `ζ̄` in space. -/
structure Mollifiers (d : ℕ) where
  ζt : ℝ → ℝ
  ζx : EuclideanSpace ℝ (Fin d) → ℝ
  smooth_t : ContDiff ℝ ∞ ζt
  smooth_x : ContDiff ℝ ∞ ζx
  supp_t : Function.support ζt ⊆ Ioo 0 1
  supp_x : Function.support ζx ⊆ Metric.closedBall 0 1
  nonneg_t : ∀ s, 0 ≤ ζt s
  nonneg_x : ∀ y, 0 ≤ ζx y
  int_t : ∫ s, ζt s = 1
  int_x : ∫ y, ζx y = 1
  cs_t : HasCompactSupport ζt
  bdd_x : ∃ Mx : ℝ, ∀ y, ζx y ≤ Mx

/-- Mollifiers exist. -/
theorem exists_mollifiers (d : ℕ) : Nonempty (Mollifiers d) := by
  let ft : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let fx : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨⟨ft.normed volume, fx.normed volume, ft.contDiff_normed, fx.contDiff_normed, ?_, ?_,
    ft.nonneg_normed, fx.nonneg_normed, ft.integral_normed, fx.integral_normed,
    ft.hasCompactSupport_normed, ?_⟩⟩
  · rw [ft.support_normed_eq]
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    constructor <;> simp only [ft] at hx <;> linarith [hx.1, hx.2]
  · rw [fx.support_normed_eq]
    exact Metric.ball_subset_closedBall
  · obtain ⟨M, hM⟩ := (fx.continuous_normed (μ := volume)).bddAbove_range_of_hasCompactSupport
      fx.hasCompactSupport_normed
    exact ⟨M, fun y => hM ⟨y, rfl⟩⟩

end Mollifiers

section Corrected

variable {d : ℕ}

/-- **The corrected mollification** `υ_n(z) = υ_{ξ,τ}(z) + ψ(T, z.2) - υ_{ξ,τ}(T, z.2)` as a
periodic `C¹` test, for a smooth compactly supported kernel `K`, a function `F` with locally
integrable periodic lift, and a periodic `C¹` terminal value `ψ`
(`main.tex` 2281-2285, `upsilon_n.defined`). -/
def correctedTest {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : LocallyIntegrable (periodicLift F) volume) (ψ : C1PeriodicTest d) (T : ℝ) :
    C1PeriodicTest d where
  toFun z := halfMollify K F z + ψ (T, z.2) - halfMollify K F (T, z.2)
  contDiff := by
    have hH : ContDiff ℝ 1 (halfMollify K F) :=
      (contDiff_halfMollify hK hKc hF).of_le (by exact_mod_cast le_top)
    have hs : ContDiff ℝ 1 fun z : ℝ × EuclideanSpace ℝ (Fin d) => (T, z.2) :=
      contDiff_const.prodMk contDiff_snd
    exact (hH.add (ψ.contDiff.comp hs)).sub (hH.comp hs)
  periodic := by
    intro t k x
    have h1 := halfMollify_periodic K F t k x
    have h2 := halfMollify_periodic K F T k x
    have h3 := ψ.periodic T k x
    simp only at h1 h2 h3 ⊢
    rw [h1, h2, h3]

theorem correctedTest_apply {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : LocallyIntegrable (periodicLift F) volume) (ψ : C1PeriodicTest d) (T : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    correctedTest hK hKc hF ψ T z =
      halfMollify K F z + ψ (T, z.2) - halfMollify K F (T, z.2) := rfl

/-- The terminal value of the corrected mollification is that of `ψ`: `υ_n(T,·) = u_T`. -/
theorem correctedTest_terminal {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : LocallyIntegrable (periodicLift F) volume) (ψ : C1PeriodicTest d) (T : ℝ)
    (x : UnitAddTorus (Fin d)) :
    (correctedTest hK hKc hF ψ T).toCylinder (T, x) = ψ.toCylinder (T, x) := by
  simp only [C1PeriodicTest.toCylinder, Function.comp, cylinderSection, correctedTest_apply]
  ring

/-- The spatial derivative of the corrected mollification (`main.tex` 2300-2306,
`Dupsilon_n.formula`): for a point `q` of positive time,
`∂ᵢ υ_n(q) = (mollification of ∂ᵢ υ*)(q) + ∂ᵢ u_T(q.2) - (mollification of ∂ᵢ υ*)(T, q.2)`,
the last mollification being, at time `T`, that of `∂ᵢ u_T`. -/
theorem spaceDeriv_correctedTest {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) (hKt : ∀ v, v.1 ≤ 0 → K v = 0) {τ : ℝ}
    (hKτ : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), τ < v.1 → K v = 0)
    {F : ℝ × UnitAddTorus (Fin d) → ℝ} (hF : LocallyIntegrable (periodicLift F) volume)
    (ψ : C1PeriodicTest d) {T : ℝ} (hT : 0 < T) {i : Fin d} {Gi : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hw : HasWeakSpaceDerivHalf i F Gi) (q : ℝ × UnitAddTorus (Fin d)) (hq : 0 < q.1) :
    (correctedTest hK hKc hF ψ T).spaceDeriv i q =
      halfMollify K Gi (cylinderSection d q) +
        (ψ.spaceDeriv i (T, q.2) - halfMollify K Gi (T, torusSection d q.2)) := by
  have hH : ContDiff ℝ ∞ (halfMollify K F) := contDiff_halfMollify hK hKc hF
  have hHd : Differentiable ℝ (halfMollify K F) := hH.differentiable (by simp)
  set z := cylinderSection d q with hz
  set e : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1) with he
  have hs : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ((T : ℝ), p.2))
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z :=
    (hasFDerivAt_const T z).prodMk hasFDerivAt_snd
  have hse : (ContinuousLinearMap.prod (0 : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) e = e := by
    simp [he]
  have h1 := (hHd (T, z.2)).hasFDerivAt.comp z hs
  have h2 := ((ψ.contDiff.differentiable (by simp)) (T, z.2)).hasFDerivAt.comp z hs
  have h3 := ((hHd z).hasFDerivAt.add h2).sub h1
  have hfd : fderiv ℝ (correctedTest hK hKc hF ψ T).toFun z e =
      fderiv ℝ (halfMollify K F) z e + fderiv ℝ ψ.toFun (T, z.2) e -
        fderiv ℝ (halfMollify K F) (T, z.2) e := by
    have h4 : HasFDerivAt (correctedTest hK hKc hF ψ T).toFun _ z := h3
    rw [h4.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, hse]
  have hz1 : 0 < z.1 := hq
  have hb : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), (z.1 + τ + 1) - z.1 - 1 < v.1 → K v = 0 :=
    fun v hv => hKτ v (by linarith)
  have hb' : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), (T + τ + 1) - T - 1 < v.1 → K v = 0 :=
    fun v hv => hKτ v (by linarith)
  have g1 := fderiv_halfMollify_space hK hKc hKt hz1 hb hF i hw
  have g2 := fderiv_halfMollify_space hK hKc hKt hT (z := (T, z.2)) hb' hF i hw
  change fderiv ℝ (correctedTest hK hKc hF ψ T).toFun z e = _
  rw [hfd, g1]
  have g2' : fderiv ℝ (halfMollify K F) (T, z.2) e = halfMollify K Gi (T, torusSection d q.2) := g2
  rw [g2']
  have hψ : (fderiv ℝ ψ.toFun (T, z.2)) e = ψ.spaceDeriv i (T, q.2) := rfl
  rw [hψ]
  ring

/-- The spatial derivative of a time-independent periodic `C¹` function is time-independent. -/
theorem fderiv_timeIndependent (ψ : C1PeriodicTest d) (h : ∀ t x, ψ (t, x) = ψ (0, x)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ ψ.toFun (t, x) (0, v) = fderiv ℝ ψ.toFun (0, x) (0, v) := by
  have hfun : ψ.toFun = fun p => ψ.toFun (0, p.2) := funext fun p => h p.1 p.2
  have hd : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ψ.toFun (0, p.2))
      ((fderiv ℝ ψ.toFun (0, x)).comp
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))))
      (t, x) :=
    ((ψ.contDiff.differentiable (by simp)) (0, x)).hasFDerivAt.comp (t, x)
      ((hasFDerivAt_const (0 : ℝ) (t, x)).prodMk hasFDerivAt_snd)
  have e : fderiv ℝ ψ.toFun (t, x) = fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ψ.toFun (0, p.2)) (t, x) := by rw [← hfun]
  rw [e, hd.fderiv]
  simp

/-- **The weak spatial derivative of the terminal value** on every cylinder `(0,b)`: the
hypothesis `huT` of `hasWeakSpaceDerivHalf_extendTerminal` for `u_T = D.uT`, time-independent. -/
theorem hasWeakSpaceDeriv_terminal {T α β : ℝ} {b g : ℝ≥0∞} (D : Data d T α β b g) (i : Fin d)
    (c : ℝ) :
    HasWeakSpaceDeriv (T := c) i (fun z => terminalValue D z.2)
      (fun z => D.uT.spaceDeriv i (T, z.2)) := by
  have e1 : (fun z : ℝ × UnitAddTorus (Fin d) => terminalValue D z.2) = D.uT.toCylinder := by
    funext z
    simp only [terminalValue, C1PeriodicTest.toCylinder, Function.comp, cylinderSection]
    rw [D.uT_timeIndependent T, D.uT_timeIndependent z.1]
  have e2 : (fun z : ℝ × UnitAddTorus (Fin d) => D.uT.spaceDeriv i (T, z.2)) =
      D.uT.spaceDeriv i := by
    funext z
    simp only [C1PeriodicTest.spaceDeriv, cylinderSection]
    exact (fderiv_timeIndependent D.uT D.uT_timeIndependent T _ _).trans
      (fderiv_timeIndependent D.uT D.uT_timeIndependent z.1 _ _).symm
  rw [e1, e2]
  exact AnalysisBase.Sobolev.CylinderGreen.hasWeakSpaceDeriv_c1 c D.uT i

end Corrected

end

end Papers.GomesUcer2026
