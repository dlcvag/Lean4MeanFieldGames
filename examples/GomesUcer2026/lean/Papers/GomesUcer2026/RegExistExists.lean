/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.RegExistCoercive2
import AnalysisBase.Lp.NonnegCone
import AnalysisBase.Lp.Reflexive

/-!
# Regularized existence: coercivity of `A_ε` and `prop:regularized-solutions`

Gomes and Üçer, `prop:regularized-solutions` (`main.tex` 1509–1514, proof 1515–1550) and
the paragraph "Finding Regularized Solutions" (1440–1457). `regOp_coercive` is coercivity of `A_ε`
on `𝒦` (`eq:coercive.Aepsi`, 1534–1546); `regularized_exists` applies the abstract existence
theorem `AnalysisBase.Monotone.exists_strong_vi` (`thm:monotone.abstract-weak`) to
`X = L^β × W^{1,γ}_T`, the closed convex set `𝒦 = {x | 0 ≤ x.1}` and the operator `regOp D ε`, and
translates the solution `x` back to `(m_ε, u_ε) = (x.1, u_T + x.2)` with `Regularized D ε m_ε u_ε`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Coercive

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem norm_m_pow {m : CylinderLp d T b} (hm : 0 ≤ m) :
    ‖m‖ ^ β = ∫ z, (m z) ^ β ∂cylinderMeasure d T := by
  have hβ0 : 0 < β := by linarith [D.hβ]
  have hb := D.hb
  subst hb
  rw [norm_rpow_eq_integral hβ0 m]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_nonneg m).2 hm] with z hz
  rw [Real.norm_of_nonneg hz]

/-- **Coercivity of `A_ε` on `𝒦`** (`main.tex` 1534–1546), `ε > 0`. -/
theorem regOp_coercive {ε : ℝ} (hε : 0 < ε) :
    AnalysisBase.Monotone.IsCoerciveOperator
      {x : CylinderLp d T b × ↥(terminalWeakGraph d T g) | 0 ≤ x.1} (regOp D ε) := by
  obtain ⟨C₃, c₅, C₁₁, hC₃, hc₅, hbound⟩ := coercive_integral_bound D hε
  set c₉ := max (T ^ gamma α β) 1 with hc₉def
  have hc₉ : 0 < c₉ := lt_max_of_lt_right one_pos
  refine AnalysisBase.Monotone.isCoerciveOperator_of_product_power_lower_bound
    (K := {x : CylinderLp d T b × ↥(terminalWeakGraph d T g) | 0 ≤ x.1})
    (A := regOp D ε) (w₀ := 0) (p := β) (q := gamma α β) (a := 1 / C₃)
    (b := ε * min c₅ 1 / c₉) (C := C₁₁) (show (0 : CylinderLp d T b) ≤ 0 from le_rfl)
    D.hβ D.gamma_gt_one (by positivity) (by have := lt_min hc₅ one_pos; positivity) ?_
  intro w hw
  have h := hbound w hw
  have h1 := norm_m_pow D hw
  have h2 := norm_pow_le_energy D w.2
  set It := ∫ z, |dt (toSob d T g w.2) z| ^ gamma α β ∂cylinderMeasure d T
  set Ix := ∫ z, ‖dx (toSob d T g w.2) z‖ ^ gamma α β ∂cylinderMeasure d T
  have hIt0 : 0 ≤ It := integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hIx0 : 0 ≤ Ix := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hm1 : min c₅ 1 ≤ c₅ := min_le_left _ _
  have hm2 : min c₅ 1 ≤ 1 := min_le_right _ _
  have hm0 : 0 < min c₅ 1 := lt_min hc₅ one_pos
  have e1 : 1 / C₃ * ‖w.1‖ ^ β = (∫ z, (w.1 z) ^ β ∂cylinderMeasure d T) / C₃ := by
    rw [h1]; ring
  have e2 : ε * min c₅ 1 / c₉ * ‖w.2‖ ^ gamma α β ≤ ε * min c₅ 1 * (It + Ix) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₉]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε * min c₅ 1)
    nlinarith [this]
  have e3 : ε * min c₅ 1 * (It + Ix) ≤ ε * (c₅ * Ix + It) := by
    have : min c₅ 1 * (It + Ix) ≤ c₅ * Ix + It := by
      nlinarith [mul_le_mul_of_nonneg_right hm1 hIx0, mul_le_mul_of_nonneg_right hm2 hIt0,
        mul_nonneg hm0.le hIt0, mul_nonneg hm0.le hIx0]
    nlinarith [mul_le_mul_of_nonneg_left this hε.le]
  nlinarith [e1, e2, e3, h]

end Coercive

section Existence

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- `𝒦 = {x ∈ X | 0 ≤ x.1}` is convex. -/
theorem convex_admissible :
    Convex ℝ {x : CylinderLp d T b × ↥(terminalWeakGraph d T g) | 0 ≤ x.1} := by
  have h : Convex ℝ {f : CylinderLp d T b | 0 ≤ f} := by
    have := (AnalysisBase.Lp.convex_nonnegCone (p := b) (μ := cylinderMeasure d T))
    convert this using 1
    ext f
    exact (Lp.coeFn_nonneg f).symm
  exact h.linear_preimage (LinearMap.fst ℝ (CylinderLp d T b) ↥(terminalWeakGraph d T g))

/-- `𝒦` is closed. -/
theorem isClosed_admissible :
    IsClosed {x : CylinderLp d T b × ↥(terminalWeakGraph d T g) | 0 ≤ x.1} :=
  (isClosed_Ici (a := (0 : CylinderLp d T b))).preimage continuous_fst

/-- `X = L^β × W^{1,γ}_T` is reflexive. -/
theorem reflexive_X :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (CylinderLp d T b × ↥(terminalWeakGraph d T g))) := by
  have hb1 : 1 < b := by
    rw [D.hb, ENNReal.one_lt_ofReal]; exact D.hβ
  have hg1 : 1 < g := by
    rw [D.hg, ENNReal.one_lt_ofReal]; exact D.gamma_gt_one
  have hb2 : b ≠ ⊤ := by rw [D.hb]; exact ENNReal.ofReal_ne_top
  have hg2 : g ≠ ⊤ := by rw [D.hg]; exact ENNReal.ofReal_ne_top
  exact AnalysisBase.FunctionalAnalysis.reflexive_prod
    (AnalysisBase.Lp.reflexive_lp hb1 hb2) (terminalWeakGraph_reflexive d T g hg1 hg2)

/-- **`prop:regularized-solutions`** (`main.tex` 1509–1514): for every `ε > 0` there is a solution
`(m_ε, u_ε) ∈ 𝒦` of the variational inequality for `A_ε`, in the sense of `Regularized`. -/
theorem regularized_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u := by
  obtain ⟨x, hx, hsol⟩ := AnalysisBase.Monotone.exists_strong_vi (reflexive_X D)
    (convex_admissible D) (isClosed_admissible D) (regOp_monotone D hε.le) (regOp_coercive D hε)
    (regOp_hemicontinuous D ε)
  have hx0 : 0 ≤ x.1 := hx
  have hxtr : terminalTrace D.hT g (toSob d T g x.2) = 0 :=
    (mem_terminalWeakGraph_iff_terminalTrace_eq_zero D.hT (toSob d T g x.2)).1 x.2.2
  refine ⟨x.1, liftU D x, hx0, ?_, integrable_form_parts D x.1 (liftU D x), ?_⟩
  · have h : terminalTrace D.hT g (liftU D x) = terminalTrace D.hT g (liftT D) := by
      rw [liftU, map_add, hxtr, add_zero]
    rw [h]
    exact terminalTrace_liftT D
  · intro μ v hμ hv
    have hv0 : terminalTrace D.hT g (v - liftT D) = 0 := terminalTrace_sub_liftT D hv
    have hvmem : (v - liftT D).1 ∈ terminalWeakGraph d T g :=
      (mem_terminalWeakGraph_iff_terminalTrace_eq_zero D.hT (v - liftT D)).2 hv0
    have := hsol (μ, ⟨(v - liftT D).1, hvmem⟩) hμ
    rw [regOp_apply] at this
    have e : toSob d T g ((μ, (⟨(v - liftT D).1, hvmem⟩ : ↥(terminalWeakGraph d T g))) - x).2 =
        v - liftU D x := by
      apply Subtype.ext
      funext j
      simp [liftU, toSob_apply, sub_sub]
    rw [e] at this
    exact this

end Existence

end

end Papers.GomesUcer2026
