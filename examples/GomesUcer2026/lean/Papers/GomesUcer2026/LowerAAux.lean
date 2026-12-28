/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.DerivativeEstimates
import AnalysisBase.Sobolev.CylinderNegativePart

/-!
# Auxiliary facts for `prop:uepsi-lower-bound-A` (`main.tex` 1722–1830)

* `affineTime c T K`: the test `(t,x) ↦ c (T - t) + K` and its jets;
* `convex_ray_ineq`: `D_pH · p - H(p) ≥ -H(0)` when the gradient is monotone;
* `power_trick`: `(c^(γ-1) - |s|^(γ-2) s)(c - s) ≥ 0` with equality only at `s = c`
  (`remove-u-epsi-by-increasing-function-trick-blue`, `main.tex` 1747–1750);
* `integral_dt_general`: `∫_Q w_t = ∫ tr_T w - ∫ tr_0 w`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderRepresentative

namespace Papers.GomesUcer2026

noncomputable section

/-- The test `(t,x) ↦ c (T - t) + K`. -/
def affineTime (d : ℕ) (c T K : ℝ) : C1PeriodicTest d where
  toFun := fun p => c * (T - p.1) + K
  contDiff := by fun_prop
  periodic := fun _ _ _ => rfl

theorem affineTime_hasFDerivAt {d : ℕ} (c T K : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (affineTime d c T K).toFun
      ((-c) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) p := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub T).const_mul c).add_const K
  exact h.congr_fderiv (by rw [neg_smul, smul_neg])

theorem affineTime_timeDeriv {d : ℕ} (c T K : ℝ) (z : Q d) :
    (affineTime d c T K).timeDeriv z = -c := by
  unfold C1PeriodicTest.timeDeriv
  have := (affineTime_hasFDerivAt (d := d) c T K (cylinderSection d z)).fderiv
  simp [this]

theorem affineTime_spaceDeriv {d : ℕ} (c T K : ℝ) (i : Fin d) (z : Q d) :
    (affineTime d c T K).spaceDeriv i z = 0 := by
  unfold C1PeriodicTest.spaceDeriv
  have := (affineTime_hasFDerivAt (d := d) c T K (cylinderSection d z)).fderiv
  simp [this]

theorem affineTime_toCylinder {d : ℕ} (c T K : ℝ) (z : Q d) :
    (affineTime d c T K).toCylinder z = c * (T - z.1) + K := rfl

section Convex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `D_pH(p) · p - H(p) ≥ -H(0)` for a function with monotone continuous gradient. -/
theorem convex_ray_ineq {f : F → ℝ} {G : F → F} (hG : ∀ p, HasGradientAt f (G p) p)
    (hGc : Continuous G) (hmon : ∀ p₁ p₂, 0 ≤ inner ℝ (G p₁ - G p₂) (p₁ - p₂)) (p : F) :
    -f 0 ≤ inner ℝ (G p) p - f p := by
  have hrad : ∀ s ∈ Icc (0 : ℝ) 1, inner ℝ (G (s • p)) p ≤ inner ℝ (G p) p := by
    intro s hs
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, one_smul]
    · have h := hmon (s • p) p
      have e : s • p - p = (s - 1) • p := by rw [sub_smul, one_smul]
      rw [e, inner_smul_right, inner_sub_left] at h
      by_contra hcon
      have hcon' : 0 < inner ℝ (G (s • p)) p - inner ℝ (G p) p := by linarith [not_le.1 hcon]
      have : 0 < (1 - s) * (inner ℝ (G (s • p)) p - inner ℝ (G p) p) :=
        mul_pos (by linarith) hcon'
      nlinarith
  have h := sub_eq_integral_ray hG hGc p 0 1
  simp only [one_smul, zero_smul] at h
  have hle : ∫ s in (0 : ℝ)..1, inner ℝ (G (s • p)) p ≤ ∫ s in (0 : ℝ)..1, inner ℝ (G p) p :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_inner_ray hGc p).intervalIntegrable _ _) intervalIntegrable_const hrad
  simp at hle
  linarith

end Convex

/-- `|s|^(γ-2) s` is `s^(γ-1)` for `s ≥ 0`. -/
theorem F_nonneg {γ s : ℝ} (hγ : 1 < γ) (hs : 0 ≤ s) : |s| ^ (γ - 2) * s = s ^ (γ - 1) := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : γ - 1 ≠ 0)]; simp
  · rw [abs_of_pos h, ← Real.rpow_add_one h.ne']; congr 1; ring

theorem F_neg {γ s : ℝ} (hs : s < 0) : |s| ^ (γ - 2) * s = -(-s) ^ (γ - 1) := by
  rw [abs_of_neg hs, show (γ - 1) = (γ - 2) + 1 by ring, Real.rpow_add (neg_pos.2 hs),
    Real.rpow_one]
  ring

/-- `(c^(γ-1) - |s|^(γ-2) s)(c - s) ≥ 0`, with equality only at `s = c`. -/
theorem power_trick {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c) (s : ℝ) :
    0 ≤ (c ^ (γ - 1) - |s| ^ (γ - 2) * s) * (c - s) ∧
      ((c ^ (γ - 1) - |s| ^ (γ - 2) * s) * (c - s) = 0 → s = c) := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hcpos : 0 < c ^ (γ - 1) := Real.rpow_pos_of_pos hc _
  rcases lt_trichotomy s c with h | h | h
  · have hlt : |s| ^ (γ - 2) * s < c ^ (γ - 1) := by
      rcases le_or_gt 0 s with hs | hs
      · rw [F_nonneg hγ hs]; exact Real.rpow_lt_rpow hs h hγ1
      · rw [F_neg hs]; have := Real.rpow_pos_of_pos (neg_pos.2 hs) (γ - 1); linarith
    have := mul_pos (sub_pos.2 hlt) (sub_pos.2 h)
    exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  · subst h; simp
  · have hs : 0 ≤ s := by linarith
    have hlt : c ^ (γ - 1) < |s| ^ (γ - 2) * s := by
      rw [F_nonneg hγ hs]; exact Real.rpow_lt_rpow hc.le h hγ1
    have := mul_pos_of_neg_of_neg (sub_neg.2 hlt) (sub_neg.2 h)
    exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩

section DtGeneral

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- `∫_Q w_t = ∫ tr_T w - ∫ tr_0 w` for every element of the Sobolev graph. -/
theorem integral_dt_general (w : SobolevGraph d T g) :
    ∫ z, dt w z ∂cylinderMeasure d T =
      ∫ x, (terminalTrace D.hT g w x - initialTrace D.hT g w x) ∂torusMeasure d := by
  have hgi : Integrable (dt w) ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) :=
    integrable_dt D w
  have h1 : ∫ z, dt w z ∂cylinderMeasure d T =
      ∫ x, (∫ r in Ioo (0 : ℝ) T, dt w (r, x)) ∂torusMeasure d := integral_prod_symm _ hgi
  rw [h1]
  have hs0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 D.hT.le
  have hT' : T ∈ Icc 0 T := right_mem_Icc.2 D.hT.le
  have h := sliceTrace_sub_eq_toLp_intervalSlice D.hT hs0 hT' w
  have h2 := Lp.coeFn_sub (sliceTrace D.hT g hT' w) (sliceTrace D.hT g hs0 w)
  rw [h] at h2
  have h3 := MemLp.coeFn_toLp (memLp_intervalSlice hs0 hT' (Lp.memLp (w.1 (some none))))
  refine integral_congr_ae ?_
  filter_upwards [h2, h3] with x h2x h3x
  have e1 : ∫ r in (0 : ℝ)..T, dt w (r, x) = ∫ r in Ioo (0 : ℝ) T, dt w (r, x) := by
    rw [intervalIntegral.integral_of_le D.hT.le, integral_Ioc_eq_integral_Ioo]
  rw [Pi.sub_apply] at h2x
  have h5 : ∫ r in (0 : ℝ)..T, w.1 (some none) (r, x) = ∫ r in (0 : ℝ)..T, dt w (r, x) := rfl
  have h6 : terminalTrace D.hT g w x = sliceTrace D.hT g hT' w x := rfl
  have h7 : initialTrace D.hT g w x = sliceTrace D.hT g hs0 w x := rfl
  rw [h6, h7]
  linarith

end DtGeneral

end

end Papers.GomesUcer2026
