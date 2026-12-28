/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.FifthPointwise

/-!
# Remark `rmk:cxty`: convexity in the momentum and monotonicity in the density

Gomes and Üçer, Remark `rmk:cxty` (`main.tex` 555-559), used throughout Section 5 (proof of
`weak.is.strong`): for a.e. `z`, `H(z,p,·)` is nonincreasing on `ℝ≥0` and `H(z,·,m)` is convex for
every `m ≥ 0`. The case `m = 0` of the tangent-line inequality is `H_zero_tangent`
(`FifthPointwise.lean`); the case `m > 0` is the same argument.

* `H_antitone_density`: `m₂ ≤ m₁ → H z p m₁ ≤ H z p m₂`.
* `H_tangent`: `H(z,p,m) + D_pH(z,p,m)·(q-p) ≤ H(z,q,m)` for all `m ≥ 0`.
* `H_convexOn`: `H(z,·,m)` is convex.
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

section Convexity

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- `H(z,p,·)` is nonincreasing (`rmk:cxty`, first half): `A1` with `p₁ = p₂`. -/
theorem H_antitone_density : ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (m₁ m₂ : ℝ≥0),
    m₂ ≤ m₁ → D.H z p m₁ ≤ D.H z p m₂ := by
  filter_upwards [D.monotone_HG] with z hmon p m₁ m₂ h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h0 := hmon p p m₁ m₂
    rw [sub_self, inner_zero_right, add_zero] at h0
    have hpos : (0 : ℝ) < (m₁ : ℝ) - m₂ := sub_pos.2 (by exact_mod_cast hlt)
    have := nonneg_of_mul_nonneg_left h0 hpos
    linarith

/-- The tangent-line inequality of `H(z,·,m)`, for every density `m ≥ 0`
(`rmk:cxty`, second half). -/
theorem H_tangent : ∀ᵐ z ∂cylinderMeasure d T, ∀ (p q : E d) (m : ℝ≥0),
    D.H z p m + inner ℝ (D.G z p m) (q - p) ≤ D.H z q m := by
  filter_upwards [H_zero_tangent D, D.continuous_HG, D.gradient_H, D.monotone_HG]
    with z h0 hc hgr hmon p q m
  rcases eq_zero_or_pos m with rfl | hm
  · exact h0 p q
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    exact gradient_ineq_of_monotone (f := fun w => D.H z w m) (G := fun w => D.G z w m)
      (fun w => hgr w m) (hc.2.comp (continuous_id.prodMk continuous_const))
      (fun p₁ p₂ => by
        have h := hmon p₁ p₂ m m
        rw [sub_self, mul_zero, zero_add, ← smul_sub, inner_smul_left] at h
        simp only [conj_trivial] at h
        exact nonneg_of_mul_nonneg_right h hm0) p q

/-- `H(z,·,m)` is convex for every `m ≥ 0`. -/
theorem H_convexOn : ∀ᵐ z ∂cylinderMeasure d T, ∀ m : ℝ≥0,
    ConvexOn ℝ Set.univ (fun q : E d => D.H z q m) := by
  filter_upwards [H_tangent D] with z htan m
  refine ⟨convex_univ, fun p _ q _ a c ha hc hac => ?_⟩
  set r : E d := a • p + c • q with hr
  have h1 := htan r p m
  have h2 := htan r q m
  have hsum : a • (p - r) + c • (q - r) = 0 := by
    have e : a • (p - r) + c • (q - r) = (a • p + c • q) - (a + c) • r := by module
    rw [e, hac, one_smul, ← hr, sub_self]
  have h4 : a * inner ℝ (D.G z r m) (p - r) + c * inner ℝ (D.G z r m) (q - r) = 0 := by
    have := congrArg (fun w => inner ℝ (D.G z r m) w) hsum
    simpa [inner_add_right, inner_smul_right] using this
  simp only [smul_eq_mul]
  have h5 : a * D.H z r m + c * D.H z r m = D.H z r m := by rw [← add_mul, hac, one_mul]
  have h6 := mul_le_mul_of_nonneg_left h1 ha
  have h7 := mul_le_mul_of_nonneg_left h2 hc
  nlinarith

end Convexity

end

end Papers.GomesUcer2026
