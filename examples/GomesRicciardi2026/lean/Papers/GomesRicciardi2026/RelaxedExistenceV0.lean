/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceBounds

/-!
# The positive part of the initial values (packet P9, paper 1886, first line of `pos_est`)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

`v0_pos_bound`: for `v ∈ C¹(Q̄_T)` with `v(T) = u_T` and `S ∈ L^{q'}` with `-v_t + H(x,∇v) ≤ S`,

  `∫_Ω v(0)⁺ ≤ ∫_Ω |u_T| + C μ(Q_T) + ∫∫ |S|`.

The paper gets `∫_{A_n} v^n(0) ≤ ∫_{A_n} u_T + C(‖α^n‖ + 1)` from the Hölder estimate `eq:holder`;
here it follows from the equation alone (`v_t ≥ H - S ≥ -C - |S|`, integrated in `t` against the
indicator of `A = {v(0) ≥ 0}`), so this instance needs no open hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section V0

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- `H ≥ -C` on the open box (growth `item2`). -/
theorem H_ge_neg (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (p : Point N) : -C ≤ H x p := by
  have h := (hp.H_growth x hx p).1
  have : 0 ≤ C⁻¹ * vnorm p ^ r :=
    mul_nonneg (inv_nonneg.mpr hp.C_pos.le) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  linarith

/-- **The first line of `pos_est`** (1886), from the equation. -/
theorem v0_pos_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C) (v : C1Cyl a b T)
    (hv : v ∈ termSet a b T uT) {S : SpaceTime N → ℝ}
    (hS : MemLp S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hAS : ∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ S z) :
    ∫ x, max (v.val (0, x)) 0 ∂(boxMeasure a b) ≤
      (∫ x, |uT x| ∂(boxMeasure a b)) + C * (cylMeasure a b T).real univ +
        ∫ z, |S z| ∂(cylMeasure a b T) := by
  classical
  have hT := hp.time_pos
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal (conjExp q) :=
    ENNReal.one_le_ofReal.mpr (one_lt_conjExp hp.q_gt).le
  have hv0m : Measurable fun x => v.val (0, x) := v.measurable_val.comp measurable_prodMk_left
  set A0 : Set (Point N) := {x | 0 ≤ v.val (0, x)} with hA0def
  have hA0 : MeasurableSet A0 := measurableSet_le measurable_const hv0m
  set ψ : Point N → ℝ := A0.indicator (fun _ => 1) with hψdef
  have hψm : Measurable ψ := measurable_const.indicator hA0
  have hψb : ∀ x, |ψ x| ≤ 1 := fun x => by
    by_cases hx : x ∈ A0 <;> simp [hψdef, hx]
  have hG := v.integral_weight_dt hT hψm hψb
  have hdtI : Integrable v.dt (cylMeasure a b T) :=
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      v.continuousOn_dt_Icc
  have hv0c : ContinuousOn (fun x => v.val (0, x)) (Icc a b) :=
    v.continuousOn_val_Icc.comp (Continuous.prodMk_right 0).continuousOn
      (fun x hx => ⟨⟨le_rfl, hT.le⟩, hx⟩)
  have hv0I : Integrable (fun x => max (v.val (0, x)) 0) (boxMeasure a b) :=
    AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      ((continuous_id.max continuous_const).comp_continuousOn hv0c)
  have huT : Integrable uT (boxMeasure a b) := by
    refine AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b ?_
    rw [← boxClosed_eq_Icc]; exact hp.uT_c1.continuousOn
  have hψuT : Integrable (fun x => ψ x * uT x) (boxMeasure a b) :=
    huT.norm.mono' (hψm.aestronglyMeasurable.mul huT.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        calc ‖ψ x‖ * ‖uT x‖ ≤ 1 * ‖uT x‖ := by
              gcongr; rw [Real.norm_eq_abs]; exact hψb x
          _ = ‖uT x‖ := one_mul _)
  -- the right side of `hG`
  have hRHS : ∫ x, ψ x * (v.val (T, x) - v.val (0, x)) ∂(boxMeasure a b) =
      (∫ x, ψ x * uT x ∂(boxMeasure a b)) - ∫ x, max (v.val (0, x)) 0 ∂(boxMeasure a b) := by
    rw [← integral_sub hψuT hv0I]
    refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [hv x (boxOpen_subset a b hx)]
    by_cases h0 : x ∈ A0
    · have : 0 ≤ v.val (0, x) := h0
      simp [hψdef, h0, max_eq_left this]
    · have : v.val (0, x) < 0 := not_le.mp h0
      simp [hψdef, h0, max_eq_right this.le]
  -- the left side of `hG`
  have hSI : Integrable S (cylMeasure a b T) := hS.integrable hq1
  have hfI : Integrable (fun z => -(C + |S z|)) (cylMeasure a b T) :=
    ((integrable_const C).add hSI.abs).neg
  have hgI : Integrable (fun z : SpaceTime N => ψ z.2 * v.dt z) (cylMeasure a b T) :=
    hdtI.norm.mono' ((hψm.comp measurable_snd).aestronglyMeasurable.mul hdtI.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_mul]
        calc ‖ψ z.2‖ * ‖v.dt z‖ ≤ 1 * ‖v.dt z‖ := by
              gcongr; rw [Real.norm_eq_abs]; exact hψb z.2
          _ = ‖v.dt z‖ := one_mul _)
  have hLHS : (∫ z, -(C + |S z|) ∂(cylMeasure a b T)) ≤
      ∫ z, ψ z.2 * v.dt z ∂(cylMeasure a b T) := by
    refine integral_mono_ae hfI hgI ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    have h1 := hAS z hz
    have h2 := H_ge_neg hp hz.2 (v.grad z)
    have h3 := le_abs_self (S z)
    have hC := hp.C_pos
    by_cases h0 : z.2 ∈ A0
    · simp only [hψdef, h0, Set.indicator_of_mem]
      linarith
    · simp only [hψdef, h0, Set.indicator_of_notMem, not_false_eq_true, zero_mul]
      have := abs_nonneg (S z)
      linarith
  have hconst : (∫ z, -(C + |S z|) ∂(cylMeasure a b T)) =
      -(C * (cylMeasure a b T).real univ + ∫ z, |S z| ∂(cylMeasure a b T)) := by
    rw [integral_neg, integral_add (integrable_const C) hSI.abs, integral_const]
    simp [smul_eq_mul, mul_comm]
  have huTle : (∫ x, ψ x * uT x ∂(boxMeasure a b)) ≤ ∫ x, |uT x| ∂(boxMeasure a b) := by
    refine integral_mono hψuT huT.abs fun x => ?_
    have := hψb x
    calc ψ x * uT x ≤ |ψ x * uT x| := le_abs_self _
      _ = |ψ x| * |uT x| := abs_mul _ _
      _ ≤ 1 * |uT x| := by gcongr
      _ = |uT x| := one_mul _
  rw [hRHS] at hG
  rw [hconst] at hLHS
  linarith

end V0

end GomesRicciardiChallenge
end
