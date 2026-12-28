/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyAdapter

/-!
# The Minty limit (`main.tex` lines 2070-2108)

`minty_limit`: the limit `(m, u)` of `extract_limits` satisfies the variational inequality
(`FiniteVI`) for all continuous nonnegative `ρ` with `ρ(0,·) = m₀` and periodic `C¹` `φ` with
`φ(T,·) = u_T`. Following the paper: the first, second and third integrals of
`variational-ineq-epsi` pass to the limit by the weak convergences of `extract_limits`, the
`ε`-terms vanish by `regularization_vanishes`, and the `u_t` term (the paper's
`green-limit-argument`) by `endpoint_defect_limit`, which already contains the approximation of
continuous `ρ` by `C¹` tests.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Minty

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- **The Minty limit** (`main.tex` 2070-2108, from `variational-ineq-epsi` to `weak-sol`). -/
theorem minty_limit [Fact (1 ≤ ENNReal.ofReal α)] [Fact (1 ≤ ENNReal.ofReal (bp β))]
    (hAB : Alternative D) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (mn : ℕ → CylinderLp d T b) (un : ℕ → SobolevGraph d T g)
    (hsol : ∀ n, Regularized D (ε n) (mn n) (un n)) (L : Limits D mn un) :
    FiniteVI T D.H D.G D.m₀ (terminalValue D) (L.m : Q d → ℝ) L.u (L.grad : Q d → E d) L.τ
      L.a L.bT := by
  refine ⟨(Lp.memLp L.m).integrable Fact.out, L.m_nonneg, L.bv, L.traces, ?_⟩
  intro ρ φ hρc hρ0 hρm₀ hφT F
  haveI hcjb : b.HolderConjugate (ENNReal.ofReal (bp β)) := by
    rw [D.hb]; exact holder_bp D.hβ
  haveI hcja : (ENNReal.ofReal α).HolderConjugate (ENNReal.ofReal α.conjExponent) :=
    (Real.HolderConjugate.conjExponent D.hα).ennrealOfReal
  haveI : Fact (1 ≤ ENNReal.ofReal α.conjExponent) :=
    ⟨by rw [ENNReal.one_le_ofReal]; exact (Real.HolderConjugate.conjExponent D.hα).symm.lt.le⟩
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := Fact.out
  have hεk : ∀ n, 0 < ε (L.k n) ∧ ε (L.k n) ≤ 1 := fun n => hε _
  -- integrability of the fixed pieces
  have hh : Integrable (hfun D ρ φ) (cylinderMeasure d T) := (memLp_hfun D hρc).integrable hq1
  have j1 : Integrable (fun z => ρ z * hfun D ρ φ z) (cylinderMeasure d T) :=
    integrable_rho_mul hρc hh
  have j2 : ∀ m : CylinderLp d T b,
      Integrable (fun z => m z * hfun D ρ φ z) (cylinderMeasure d T) := fun m =>
    (Lp.memLp m).integrable_mul (memLp_hfun D hρc)
  have hkm := memLp_kfun D hρc (φ := φ)
  have hgm : MemLp (L.grad : Q d → E d) (ENNReal.ofReal α) (cylinderMeasure d T) := Lp.memLp _
  have i1 : Integrable (fun z => ρ z * φ.timeDeriv z) (cylinderMeasure d T) :=
    integrable_rho_mul hρc ((φ.timeDeriv_memLp_top T).integrable (by simp))
  have i3 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (testGradient φ z))
      (cylinderMeasure d T) :=
    integrable_inner_of_memLp hkm ((memLp_top_testGradient φ).mono_exponent le_top) D.hα
  have i4 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (L.grad z)) (cylinderMeasure d T) :=
    integrable_inner_of_memLp hkm hgm D.hα
  have haI : Integrable L.a (torusMeasure d) := L.traces.2.2.1
  have hbI : Integrable L.bT (torusMeasure d) := L.traces.2.2.2.1
  -- the endpoint terms: `endpoint_defect_limit`
  obtain ⟨Cb, hCb⟩ := tau_a_bound D hAB
  obtain ⟨hτint, hσint, hAint, hlimτ⟩ := endpoint_defect_limit (T := T)
    (fun n => val (un (L.k n))) (fun n => (dxL D (un (L.k n)) : Q d → E d))
    (fun n => (cylinderMeasure d T).withDensityᵥ (dt (un (L.k n))))
    (fun n => initialTrace D.hT g (un (L.k n))) (terminalValue D) L.u (L.grad : Q d → E d) L.τ
    L.a L.bT L.initial
    (fun n => bv_of_sobolev D (un (L.k n)))
    (fun n => hasTimeTraces_congr_right (traces_of_sobolev D (un (L.k n))) (hsol (L.k n)).2.1)
    L.bv L.traces L.bulk L.initial_weak
    ⟨Cb, fun n => hCb _ (hεk n).1 (hεk n).2 _ _ (hsol (L.k n))⟩ ρ hρc
  obtain ⟨Kρ, hKρ⟩ := exists_rho_bound hρc
  have hτn : ∀ n, (∫ᵛ z, ρ z ∂•((cylinderMeasure d T).withDensityᵥ (dt (un (L.k n))))) =
      ∫ z, ρ z * dt (un (L.k n)) z ∂cylinderMeasure d T := fun n =>
    integral_withDensityᵥ_bounded (integrable_dt D _) (aesm_of_continuousOn hρc) hKρ
  have hB := hlimτ.congr hτn
  simp only [hρm₀] at hB
  -- the three weak convergences
  have hA : Tendsto (fun n => ∫ z, (mn (L.k n)) z * hfun D ρ φ z ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, L.m z * hfun D ρ φ z ∂cylinderMeasure d T)) :=
    tendsto_pairing_of_weak (p := b) (q := ENNReal.ofReal (bp β))
      (g := fun n => mn (L.k n)) L.mass_weak (memLp_hfun D hρc)
  have hC0 := tendsto_inner_pairing_of_weak (p := ENNReal.ofReal α)
    (q := ENNReal.ofReal α.conjExponent) (g := fun n => dxL D (un (L.k n)))
    L.gradient_weak hkm
  have hC : Tendsto (fun n => ∫ z, inner ℝ (kfun D ρ φ z) (dx (un (L.k n)) z)
      ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, inner ℝ (kfun D ρ φ z) (L.grad z) ∂cylinderMeasure d T)) := by
    have e1 : (∫ z, inner ℝ (kfun D ρ φ z) (L.grad z) ∂cylinderMeasure d T) =
        ∫ z, inner ℝ (L.grad z) (kfun D ρ φ z) ∂cylinderMeasure d T :=
      integral_congr_ae (Eventually.of_forall fun z => (real_inner_comm _ _).symm)
    rw [e1]
    refine hC0.congr (fun n => ?_)
    refine integral_congr_ae ?_
    filter_upwards [dxL_ae D (un (L.k n))] with z hz
    rw [hz]
    exact real_inner_comm _ _
  have hD := L.initial_weak ⟨D.m₀, D.m₀_continuous⟩
  simp only [ContinuousMap.coe_mk] at hD
  -- the regularizing terms
  obtain ⟨Cε, hCε, hbasic⟩ := basic_estimates D
  have hE := regularization_vanishes (d := d) (T := T) (g := g) (C := Cε) D.gamma_gt_one D.hg
    (fun n => ε (L.k n)) (fun n => (hεk n).1) (hε0.comp L.strict.tendsto_atTop)
    (fun n => un (L.k n))
    (fun n => (hbasic _ (hεk n).1 (hεk n).2 _ _ (hsol (L.k n))).2.2.2.1) (phiS D φ)
  -- the limit of the nonnegative expressions
  have hlim := ((((tendsto_const_nhds (x := ∫ z, ρ z * hfun D ρ φ z ∂cylinderMeasure d T)).sub
      hA).add (((tendsto_const_nhds (x := -(∫ z, ρ z * φ.timeDeriv z ∂cylinderMeasure d T))).add
      hB).add ((tendsto_const_nhds (x := ∫ z, inner ℝ (kfun D ρ φ z) (testGradient φ z)
        ∂cylinderMeasure d T)).sub hC))).sub
      ((tendsto_const_nhds (x := ∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d)).sub hD)).add
      hE
  have hnn := ge_of_tendsto' hlim (fun n =>
    vi_expanded D hρc hρ0 (hεk n).1 (hsol (L.k n)) hφT)
  -- the integrability and the value of the pieces of the conclusion
  have jj : Integrable (fun z => ρ z * hfun D ρ φ z - L.m z * hfun D ρ φ z)
      (cylinderMeasure d T) := j1.sub (j2 _)
  have ii : Integrable (fun z => inner ℝ (kfun D ρ φ z) (testGradient φ z) -
      inner ℝ (kfun D ρ φ z) (L.grad z)) (cylinderMeasure d T) := i3.sub i4
  have hF : F = fun z => (ρ z * hfun D ρ φ z - L.m z * hfun D ρ φ z) +
      (inner ℝ (kfun D ρ φ z) (testGradient φ z) - inner ℝ (kfun D ρ φ z) (L.grad z)) := by
    funext z
    simp only [F, hfun, kfun, inner_smul_left, inner_sub_right, conj_trivial]
    ring
  have hint : (∫ z, F z ∂cylinderMeasure d T) =
      ((∫ z, ρ z * hfun D ρ φ z ∂cylinderMeasure d T) -
        ∫ z, L.m z * hfun D ρ φ z ∂cylinderMeasure d T) +
      ((∫ z, inner ℝ (kfun D ρ φ z) (testGradient φ z) ∂cylinderMeasure d T) -
        ∫ z, inner ℝ (kfun D ρ φ z) (L.grad z) ∂cylinderMeasure d T) := by
    rw [hF, integral_add jj ii, integral_sub j1 (j2 _), integral_sub i3 i4]
  have hface := integrable_test_face φ 0
  have hm₀ : Integrable (fun x => D.m₀ x * (φ.toCylinder (0, x) - L.a x)) (torusMeasure d) :=
    integrable_m₀_mul D (hface.sub haI)
  have hmsplit : (∫ x, D.m₀ x * (φ.toCylinder (0, x) - L.a x) ∂torusMeasure d) =
      (∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) -
        ∫ x, D.m₀ x * L.a x ∂torusMeasure d := by
    have e : (fun x => D.m₀ x * (φ.toCylinder (0, x) - L.a x)) =
        fun x => D.m₀ x * φ.toCylinder (0, x) - D.m₀ x * L.a x := funext fun x => mul_sub _ _ _
    rw [e, integral_sub (integrable_m₀_mul D hface) (integrable_m₀_mul D haI)]
  have hρT : Continuous (fun x => ρ (T, x)) :=
    hρc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨D.hT.le, le_rfl⟩, mem_univ x⟩)
  obtain ⟨KT, hKT⟩ := isCompact_univ.exists_bound_of_continuousOn hρT.continuousOn
  have hTint : Integrable (fun x => ρ (T, x) * (terminalValue D x - L.bT x)) (torusMeasure d) := by
    have hu : Integrable (fun x => terminalValue D x - L.bT x) (torusMeasure d) :=
      (integrable_test_face D.uT T).sub hbI
    exact hu.bdd_mul hρT.aestronglyMeasurable
      (Eventually.of_forall fun x => hKT x (mem_univ x))
  have hFi : Integrable F (cylinderMeasure d T) := by
    rw [hF]; exact jj.add ii
  refine ⟨hFi, hσint, i1, hm₀, hTint, ?_⟩
  rw [hint, hmsplit]
  linarith [hnn]

end Minty

end

end Papers.GomesUcer2026
