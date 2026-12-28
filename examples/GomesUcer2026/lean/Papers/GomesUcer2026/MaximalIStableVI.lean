/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStableLimit
import Papers.GomesUcer2026.MintyLimit
import Papers.GomesUcer2026.StrongIsWeak

/-!
# The variational inequality in the limit of `strong-ae-stable`

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3096-3098): "passing to the limit in
`weak-sol` for `(m, u_n)`, using Green's formula to rewrite the term `∫ μ d(u_n)_t` and the
cancellation of the endpoint traces because `μ(0,·) = m₀`, we deduce that `(m, u_∞)` is a solution
to Problem `prob.vi` in the sense of Definition `def.weak.sol`".

`StableLimit.finiteVI`: `FiniteVI` for `(m, w)` with the limit data `(h, σ, a₀, b₀)`. For each `n`
the inequality holds by `strong_is_weak_cyl`. The expression is linear in `(g, τ, a, b)`; the
gradient term converges by weak `L^α` convergence, the time measure term by
`endpoint_defect_limit_var`, the initial and terminal terms by the weak-* limit `A` and the `L¹`
limit `βT`. At `t = 0` the terms `∫ ρ(0,·) dA = ∫ m₀ dA` cancel (the paper's cancellation); at
`t = T` the terms `βT` cancel.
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

section VI

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  {D : Data d T α β b g} {m : Q d → ℝ} {S : StableSeq D m} {w : Q d → ℝ}
  [Fact (1 ≤ ENNReal.ofReal α)]

include S in
/-- **The variational inequality for the limit** (`main.tex` 3096-3098). -/
theorem StableLimit.finiteVI (L : StableLimit S w) :
    FiniteVI T D.H D.G D.m₀ (terminalValue D) m w (L.h : Q d → E d) L.σ L.a₀ L.b₀ := by
  refine ⟨(S.sol 0).density_integrable, (S.sol 0).density_nonneg, L.bv, L.traces, ?_⟩
  intro ρ φ hρc hρ0 hρm₀ hφT F
  haveI hcjb : (ENNReal.ofReal β).HolderConjugate (ENNReal.ofReal (bp β)) := holder_bp D.hβ
  haveI hcja : (ENNReal.ofReal α).HolderConjugate (ENNReal.ofReal α.conjExponent) :=
    (Real.HolderConjugate.conjExponent D.hα).ennrealOfReal
  haveI : Fact (1 ≤ ENNReal.ofReal α.conjExponent) :=
    ⟨by rw [ENNReal.one_le_ofReal]; exact (Real.HolderConjugate.conjExponent D.hα).symm.lt.le⟩
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le
  set μ := cylinderMeasure d T with hμ
  have hm := S.hm
  -- integrability of the fixed pieces
  have hh : Integrable (hfun D ρ φ) μ := (memLp_hfun D hρc).integrable hq1
  have j1 : Integrable (fun z => ρ z * hfun D ρ φ z) μ := integrable_rho_mul hρc hh
  have j2 : Integrable (fun z => m z * hfun D ρ φ z) μ :=
    hm.integrable_mul (memLp_hfun D hρc)
  have hkm := memLp_kfun D hρc (φ := φ)
  have hgm : MemLp (L.h : Q d → E d) (ENNReal.ofReal α) μ := Lp.memLp _
  have i1 : Integrable (fun z => ρ z * φ.timeDeriv z) μ :=
    integrable_rho_mul hρc ((φ.timeDeriv_memLp_top T).integrable (by simp))
  have i3 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (testGradient φ z)) μ :=
    integrable_inner_of_memLp hkm ((memLp_top_testGradient φ).mono_exponent le_top) D.hα
  have i4 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (L.h z)) μ :=
    integrable_inner_of_memLp hkm hgm D.hα
  have haI : Integrable L.a₀ (torusMeasure d) := L.traces.2.2.1
  have hbI : Integrable L.b₀ (torusMeasure d) := L.traces.2.2.2.1
  -- the time measure and the endpoint terms
  obtain ⟨C, hC0, hCb⟩ := S.uniform
  obtain ⟨hτint, hσint, hAint, hlimτ⟩ := endpoint_defect_limit_var (T := T)
    (fun n => S.v (L.k n)) (fun n => S.gr (L.k n)) (fun n => S.τ (L.k n))
    (fun n => S.a (L.k n)) (fun n => S.bT (L.k n)) L.βT w (L.h : Q d → E d) L.σ L.a₀ L.b₀ L.A
    (fun n => (S.sol (L.k n)).value_bv) (fun n => (S.sol (L.k n)).traces)
    L.bv L.traces L.bulk L.A_weak L.βT_int L.βT_L1
    ⟨C + C, fun n => by
      obtain ⟨-, -, c3, c4, -⟩ := hCb (L.k n)
      linarith⟩ ρ hρc
  simp only [hρm₀] at hlimτ
  obtain ⟨KT, hKT⟩ : ∃ KT : ℝ, ∀ x, |ρ (T, x)| ≤ KT := by
    obtain ⟨K, hK⟩ := isCompact_closedQ.exists_bound_of_continuousOn hρc
    exact ⟨K, fun x => by simpa [Real.norm_eq_abs] using hK (T, x) ⟨⟨D.hT.le, le_rfl⟩, mem_univ _⟩⟩
  have hρT : Continuous (fun x => ρ (T, x)) :=
    hρc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨D.hT.le, le_rfl⟩, mem_univ x⟩)
  have hρTb : ∀ {f : UnitAddTorus (Fin d) → ℝ}, Integrable f (torusMeasure d) →
      Integrable (fun x => ρ (T, x) * f x) (torusMeasure d) := fun hf =>
    hf.bdd_mul hρT.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hKT x)
  -- the gradient term
  have hC0 := tendsto_inner_pairing_of_weak (p := ENNReal.ofReal α)
    (q := ENNReal.ofReal α.conjExponent) (g := fun n => S.gL (L.k n)) L.grad_weak hkm
  have hC : Tendsto (fun n => ∫ z, inner ℝ (kfun D ρ φ z) (S.gr (L.k n) z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (kfun D ρ φ z) (L.h z) ∂μ)) := by
    have e1 : (∫ z, inner ℝ (kfun D ρ φ z) (L.h z) ∂μ) =
        ∫ z, inner ℝ (L.h z) (kfun D ρ φ z) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z => (real_inner_comm _ _).symm)
    rw [e1]
    refine hC0.congr (fun n => ?_)
    refine integral_congr_ae ?_
    filter_upwards [S.gL_ae (L.k n)] with z hz
    rw [hz]
    exact real_inner_comm _ _
  -- the initial term
  have hD := L.A_weak ⟨D.m₀, D.m₀_continuous⟩
  simp only [ContinuousMap.coe_mk] at hD
  -- the terminal term
  have hT5 : Tendsto (fun n => ∫ x, ρ (T, x) * (terminalValue D x - S.bT (L.k n) x)
      ∂torusMeasure d) atTop (𝓝 (∫ x, ρ (T, x) * (terminalValue D x - L.βT x)
      ∂torusMeasure d)) := by
    have := tendsto_integral_mul_of_L1 (μ := torusMeasure d)
      (un := fun n x => terminalValue D x - S.bT (L.k n) x)
      (v := fun x => terminalValue D x - L.βT x) (ψ := fun x => ρ (T, x))
      (fun n => (integrable_test_face D.uT T).sub (S.sol (L.k n)).traces.2.2.2.1)
      ((integrable_test_face D.uT T).sub L.βT_int) hρT.aestronglyMeasurable (M := KT)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hKT x) (by
        refine L.βT_L1.congr (fun n => integral_congr_ae (Eventually.of_forall fun x => ?_))
        simp only
        rw [show terminalValue D x - S.bT (L.k n) x - (terminalValue D x - L.βT x) =
          -(S.bT (L.k n) x - L.βT x) by ring, abs_neg])
    simpa only [mul_comm] using this
  -- the decomposition of `F`
  have hFdec : ∀ g' : Q d → E d, MemLp g' (ENNReal.ofReal α) μ →
      Integrable (fun z => (ρ z - m z) * (φ.timeDeriv z -
          D.H z (testGradient φ z) (Real.toNNReal (ρ z))) +
        ρ z * inner ℝ (D.G z (testGradient φ z) (Real.toNNReal (ρ z)))
          (testGradient φ z - g' z)) μ ∧
      (∫ z, ((ρ z - m z) * (φ.timeDeriv z -
          D.H z (testGradient φ z) (Real.toNNReal (ρ z))) +
        ρ z * inner ℝ (D.G z (testGradient φ z) (Real.toNNReal (ρ z)))
          (testGradient φ z - g' z)) ∂μ) =
        ((∫ z, ρ z * hfun D ρ φ z ∂μ) - ∫ z, m z * hfun D ρ φ z ∂μ) +
        ((∫ z, inner ℝ (kfun D ρ φ z) (testGradient φ z) ∂μ) -
          ∫ z, inner ℝ (kfun D ρ φ z) (g' z) ∂μ) := by
    intro g' hg'
    have i5 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (g' z)) μ :=
      integrable_inner_of_memLp hkm hg' D.hα
    have jj : Integrable (fun z => ρ z * hfun D ρ φ z - m z * hfun D ρ φ z) μ := j1.sub j2
    have ii : Integrable (fun z => inner ℝ (kfun D ρ φ z) (testGradient φ z) -
        inner ℝ (kfun D ρ φ z) (g' z)) μ := i3.sub i5
    have hF : (fun z => (ρ z - m z) * (φ.timeDeriv z -
          D.H z (testGradient φ z) (Real.toNNReal (ρ z))) +
        ρ z * inner ℝ (D.G z (testGradient φ z) (Real.toNNReal (ρ z)))
          (testGradient φ z - g' z)) =
        fun z => (ρ z * hfun D ρ φ z - m z * hfun D ρ φ z) +
          (inner ℝ (kfun D ρ φ z) (testGradient φ z) - inner ℝ (kfun D ρ φ z) (g' z)) := by
      funext z
      simp only [hfun, kfun, inner_smul_left, inner_sub_right, conj_trivial]
      ring
    rw [hF]
    refine ⟨jj.add ii, ?_⟩
    rw [integral_add jj ii, integral_sub j1 j2, integral_sub i3 i5]
  have hmsplit : ∀ a' : UnitAddTorus (Fin d) → ℝ, Integrable a' (torusMeasure d) →
      Integrable (fun x => D.m₀ x * (φ.toCylinder (0, x) - a' x)) (torusMeasure d) ∧
      (∫ x, D.m₀ x * (φ.toCylinder (0, x) - a' x) ∂torusMeasure d) =
        (∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) -
          ∫ x, D.m₀ x * a' x ∂torusMeasure d := by
    intro a' ha'
    have hface := integrable_test_face φ 0
    refine ⟨integrable_m₀_mul D (hface.sub ha'), ?_⟩
    have e : (fun x => D.m₀ x * (φ.toCylinder (0, x) - a' x)) =
        fun x => D.m₀ x * φ.toCylinder (0, x) - D.m₀ x * a' x := funext fun x => mul_sub _ _ _
    rw [e, integral_sub (integrable_m₀_mul D hface) (integrable_m₀_mul D ha')]
  -- the nonnegative expressions
  have hnn : ∀ n, 0 ≤ ((∫ z, ρ z * hfun D ρ φ z ∂μ) - ∫ z, m z * hfun D ρ φ z ∂μ) +
        ((∫ z, inner ℝ (kfun D ρ φ z) (testGradient φ z) ∂μ) -
          ∫ z, inner ℝ (kfun D ρ φ z) (S.gr (L.k n) z) ∂μ) +
      (∫ᵛ z, ρ z ∂•S.τ (L.k n)) - (∫ z, ρ z * φ.timeDeriv z ∂μ) -
      ((∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) -
        ∫ x, D.m₀ x * S.a (L.k n) x ∂torusMeasure d) +
      ∫ x, ρ (T, x) * (terminalValue D x - S.bT (L.k n) x) ∂torusMeasure d := fun n => by
    have h := ((strong_is_weak_cyl D (S.sol (L.k n)) (S.four (L.k n))).2.2.2.2 ρ φ hρc hρ0
      hρm₀ hφT).2.2.2.2.2
    rw [(hFdec _ (S.four (L.k n)).2.1).2, (hmsplit _ (S.sol (L.k n)).traces.2.2.1).2] at h
    exact h
  have hlim := (((((tendsto_const_nhds (x := (∫ z, ρ z * hfun D ρ φ z ∂μ) -
      ∫ z, m z * hfun D ρ φ z ∂μ)).add ((tendsto_const_nhds (x := ∫ z,
        inner ℝ (kfun D ρ φ z) (testGradient φ z) ∂μ)).sub hC)).add hlimτ).sub
      (tendsto_const_nhds (x := ∫ z, ρ z * φ.timeDeriv z ∂μ))).sub
      ((tendsto_const_nhds (x := ∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d)).sub hD)).add
      hT5
  have hfin := ge_of_tendsto' hlim hnn
  -- the conclusion
  obtain ⟨hFi, hFeq⟩ := hFdec (L.h : Q d → E d) hgm
  obtain ⟨hm₀i, hm₀eq⟩ := hmsplit L.a₀ haI
  have hTint : Integrable (fun x => ρ (T, x) * (terminalValue D x - L.b₀ x)) (torusMeasure d) :=
    hρTb ((integrable_test_face D.uT T).sub hbI)
  refine ⟨hFi, hσint, i1, hm₀i, hTint, ?_⟩
  have hT6 : (∫ x, ρ (T, x) * (L.βT x - L.b₀ x) ∂torusMeasure d) +
      (∫ x, ρ (T, x) * (terminalValue D x - L.βT x) ∂torusMeasure d) =
      ∫ x, ρ (T, x) * (terminalValue D x - L.b₀ x) ∂torusMeasure d := by
    have e1 : Integrable (fun x => ρ (T, x) * (L.βT x - L.b₀ x)) (torusMeasure d) :=
      hρTb (L.βT_int.sub hbI)
    have e2 : Integrable (fun x => ρ (T, x) * (terminalValue D x - L.βT x)) (torusMeasure d) :=
      hρTb ((integrable_test_face D.uT T).sub L.βT_int)
    rw [← integral_add e1 e2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hm₀a : (∫ x, D.m₀ x * L.a₀ x ∂torusMeasure d) = ∫ x, D.m₀ x * L.a₀ x ∂torusMeasure d := rfl
  rw [hFeq, hm₀eq]
  linarith [hfin, hT6]

end VI

end

end Papers.GomesUcer2026
