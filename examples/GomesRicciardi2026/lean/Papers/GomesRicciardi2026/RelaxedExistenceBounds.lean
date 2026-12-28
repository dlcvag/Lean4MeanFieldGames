/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceClip

/-!
# A priori bounds for the minimizing sequence (packet P9, paper 1862–1932): positive parts

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. The one new hypothesis is `LateralHolder`, which
was an open point at that stage and is now proved (`lateralHolder`, `LateralHolderMain.lean`); the
new lemmas are proved.

* `LateralHolder`: the second line of `pos_est` (1887): for `v ∈ C¹(Q̄_T)` with
  `v(T) = u_T` and `S ∈ L^{q'}` with `-v_t + H(x,∇v) ≤ S`, the lateral integral of `v⁺` is at most
  `C(‖S‖_{L^{q'}} + 1)`. It is the integrated form of the one-sided Hölder estimate `eq:holder`
  between time `t` and `T` at the points of the boundary, with `u_T` bounded. Not proved in this
  file; see `lateralHolder`.
* `integral_abs_le_eLpNorm`: `∫|S| ≤ ‖S‖_{L^p} μ(X)^{1-1/p}` (Hölder);
* `norm_le_of_rpow_le`: from `c M^p ≤ L + c₃(M+1)` to a bound of `M` (the last step of 1901–1906);
* `C1Cyl.measurable_val`;
* `v0_pos_bound`: the first line of `pos_est` (1886), proved from the equation without the Hölder
  estimate: `∫ v(0)⁺ ≤ ∫|u_T| + C μ(Q_T) + ∫|S|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

/-- **`LateralHolder`** (paper 1887, second line of `pos_est`; `gap:boundary-holder`):
there is `C` such that for every `v ∈ C¹(Q̄_T)` with `v(T) = u_T` and every `S ∈ L^{q'}(Q_T)` with
`-v_t + H(x,∇v) ≤ S` in the cylinder,
`∬_{(0,T) × ∂Ω} v⁺ ≤ C (‖S‖_{L^{q'}(Q_T)} + 1)`.

It is proved by `lateralHolder`. It follows from `v(t,x) ≤ u_T(x) + C(T-t)^κ(‖S‖+1)` at boundary
points `x` (the estimate `eq:holder` between `t` and `T`, uniform up to `∂Ω`) and `u_T` bounded; the
printed `lem:holder` is an interior estimate. -/
def LateralHolder {N : ℕ} (a b : Point N) (T : ℝ) (H : Point N → Point N → ℝ)
    (uT : Point N → ℝ) (q : ℝ) : Prop :=
  ∃ CL : ℝ, ∀ (v : C1Cyl a b T) (S : SpaceTime N → ℝ), v ∈ termSet a b T uT →
    MemLp S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) →
    (∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ S z) →
    ∫ z, max (v.val z) 0 ∂(lateralMeasure a b T) ≤
      CL * ((eLpNorm S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal + 1)

/-- **Hölder**: `∫ |S| ≤ ‖S‖_{L^p} μ(X)^{1 - 1/p}` on a finite measure space, `p ≥ 1`. -/
theorem integral_abs_le_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p) {S : α → ℝ}
    (hS : MemLp S (ENNReal.ofReal p) μ) :
    ∫ x, |S x| ∂μ ≤ (eLpNorm S (ENNReal.ofReal p) μ).toReal * (μ.real univ) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hS.aestronglyMeasurable
  have htr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hexp : 0 ≤ 1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal p).toReal := by
    rw [htr]
    simp only [ENNReal.toReal_one, div_one]
    have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    linarith
  have hne : μ univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal p).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)
  have hne2 : eLpNorm S (ENNReal.ofReal p) μ * μ univ ^
      (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
    exact ENNReal.mul_ne_top hS.eLpNorm_ne_top hne
  have h2 := ENNReal.toReal_mono hne2 h1
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, htr] at h2
  simp only [ENNReal.toReal_one, div_one] at h2
  change _ ≤ _ * (μ univ).toReal ^ (1 - 1 / p) at h2
  have h3 : ∫ x, |S x| ∂μ = (eLpNorm S 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    · exact integral_norm_eq_lintegral_enorm hS.aestronglyMeasurable
    · exact hS.aestronglyMeasurable
  rw [h3]
  exact h2

/-- **From `c M^p ≤ L + c₃(M+1)` to a bound of `M`** (the last step of 1901–1906: `‖α‖ ≤ C`). -/
theorem norm_le_of_rpow_le {p : ℝ} (hp : 1 < p) {c L c3 M : ℝ} (hc : 0 < c) (hc3 : 0 ≤ c3)
    (hM : 0 ≤ M) (h : c * M ^ p ≤ L + c3 * (M + 1)) :
    M ≤ max 1 (((|L| + 2 * c3) / c) ^ (p - 1)⁻¹) := by
  by_cases hM1 : M ≤ 1
  · exact hM1.trans (le_max_left _ _)
  rw [not_le] at hM1
  refine le_trans ?_ (le_max_right _ _)
  have hMpos : 0 < M := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hsplit : M ^ p = M ^ (p - 1) * M := by
    rw [← Real.rpow_add_one hMpos.ne']; ring_nf
  have hLM : L ≤ |L| * M := by
    calc L ≤ |L| := le_abs_self L
      _ ≤ |L| * M := by nlinarith [abs_nonneg L]
  have h1 : c * M ^ (p - 1) * M ≤ (|L| + 2 * c3) * M := by
    rw [mul_assoc, ← hsplit]
    nlinarith [abs_nonneg L]
  have h2 : c * M ^ (p - 1) ≤ |L| + 2 * c3 := le_of_mul_le_mul_right h1 hMpos
  have h3 : M ^ (p - 1) ≤ (|L| + 2 * c3) / c := by rw [le_div_iff₀ hc]; linarith
  have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hM _) h3 (inv_nonneg.mpr hp1.le)
  rwa [Real.rpow_rpow_inv hM hp1.ne'] at h4

section Smooth

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- A `C¹` pair is a measurable function on the whole space. -/
theorem C1Cyl.measurable_val (v : C1Cyl a b T) : Measurable v.val := by
  classical
  have hs : MeasurableSet (closedCylinder a b T) := by
    rw [closedCylinder_eq_Icc_gen]; exact measurableSet_Icc.prod measurableSet_Icc
  have hfun : v.val = (closedCylinder a b T).piecewise v.val (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ closedCylinder a b T
    · simp [Set.piecewise, hz]
    · simp [Set.piecewise, hz, C1Cyl.val, AnalysisBase.FunctionalAnalysis.extendByZero]
  rw [hfun]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hs
  rw [closedCylinder_eq_Icc_gen]
  exact v.continuousOn_val_Icc

end Smooth

end GomesRicciardiChallenge
end
