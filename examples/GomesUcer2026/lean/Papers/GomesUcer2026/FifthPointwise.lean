/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyLimit

/-!
# Pointwise inputs of the fifth bound (`main.tex` 2127-2135)

The chain of inequalities for
`h_ε = -(u_ε)_t + H(Du,0) + D_pH(Du,0)·(Du_ε - Du)`:

1. convexity of `H(z,·,0)` (the paper's Remark `rmk:cxty`): `H(z,q,0) ≥ H(z,p,0) +
D_pH(z,p,0)·(q-p)`.
   At `m > 0` this is monotonicity of `D_pH(z,·,m)` (the coupled monotonicity of `Data` at equal
   densities), integrated along a segment; at `m = 0` it passes to the limit by continuity of `H`
   and `D_pH` in `m`;
2. the Hamilton–Jacobi inequality `(u_ε)_t ≥ H(Du_ε, m_ε)` (`hj_complementarity`);
3. the `H`-deviation bound (`DensityDeviation`).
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

section Convex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A function with a continuous monotone gradient lies above its tangent. -/
theorem gradient_ineq_of_monotone {f : F → ℝ} {G : F → F}
    (hG : ∀ p, HasGradientAt f (G p) p) (hGc : Continuous G)
    (hmon : ∀ p₁ p₂, 0 ≤ inner ℝ (G p₁ - G p₂) (p₁ - p₂)) (p q : F) :
    f p + inner ℝ (G p) (q - p) ≤ f q := by
  set v : F := q - p with hv
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (p + s • v)) (inner ℝ (G (p + s • v)) v) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => p + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add p
    have h2 := (hG (p + s • v)).hasFDerivAt.comp_hasDerivAt s h1
    exact HasDerivAt.congr_deriv h2 (by simp)
  have hcont : Continuous fun s : ℝ => inner ℝ (G (p + s • v)) v :=
    (hGc.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hftc : ∫ s in (0 : ℝ)..1, inner ℝ (G (p + s • v)) v = f (p + (1 : ℝ) • v) - f (p + (0 : ℝ) • v) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (hcont.intervalIntegrable _ _)
  have hle : ∫ s in (0 : ℝ)..1, inner ℝ (G p) v ≤ ∫ s in (0 : ℝ)..1, inner ℝ (G (p + s • v)) v := by
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun s hs => ?_
    rcases hs.1.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have h := hmon (p + s • v) p
      rw [add_sub_cancel_left, inner_smul_right] at h
      have := nonneg_of_mul_nonneg_right h hpos
      rw [inner_sub_left] at this
      linarith
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, zero_smul, add_zero,
    smul_eq_mul, one_mul] at hle hftc
  have hqe : p + v = q := by rw [hv]; abel
  rw [hqe] at hftc
  linarith

end Convex

section Pointwise

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- Convexity of `H(z,·,0)` (`rmk:cxty`), with the gradient `D_pH(z,·,0)`. -/
theorem H_zero_tangent : ∀ᵐ z ∂cylinderMeasure d T, ∀ p q : E d,
    D.H z p 0 + inner ℝ (D.G z p 0) (q - p) ≤ D.H z q 0 := by
  filter_upwards [D.continuous_HG, D.gradient_H, D.monotone_HG] with z hc hgr hmon p q
  have hpos : ∀ m : ℝ≥0, 0 < m →
      D.H z p m + inner ℝ (D.G z p m) (q - p) ≤ D.H z q m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    exact gradient_ineq_of_monotone (f := fun w => D.H z w m) (G := fun w => D.G z w m)
      (fun w => hgr w m) (hc.2.comp (continuous_id.prodMk continuous_const))
      (fun p₁ p₂ => by
        have h := hmon p₁ p₂ m m
        rw [sub_self, mul_zero, zero_add, ← smul_sub, inner_smul_left] at h
        simp only [conj_trivial] at h
        exact nonneg_of_mul_nonneg_right h hm0) p q
  have hclosed : IsClosed {m : ℝ≥0 | D.H z p m + inner ℝ (D.G z p m) (q - p) ≤ D.H z q m} := by
    refine isClosed_le ?_ ?_
    · exact (hc.1.comp (continuous_const.prodMk continuous_id)).add
        ((hc.2.comp (continuous_const.prodMk continuous_id)).inner continuous_const)
    · exact hc.1.comp (continuous_const.prodMk continuous_id)
  have h0 : (0 : ℝ≥0) ∈ closure (Ioi (0 : ℝ≥0)) := by
    have hne : (Ioi (0 : ℝ≥0)).Nonempty := ⟨1, show (0 : ℝ≥0) < 1 from one_pos⟩
    rw [closure_Ioi' hne]; exact (le_refl (0 : ℝ≥0))
  have hsub : closure (Ioi (0 : ℝ≥0)) ⊆
      {m : ℝ≥0 | D.H z p m + inner ℝ (D.G z p m) (q - p) ≤ D.H z q m} :=
    hclosed.closure_subset_iff.2 (fun m hm => hpos m hm)
  exact hsub h0

end Pointwise

end

end Papers.GomesUcer2026
