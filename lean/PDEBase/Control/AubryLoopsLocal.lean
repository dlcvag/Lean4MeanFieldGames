/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLoopsStrict

/-!
# A point whose loops have action bounded below is not in the projected Aubry set

Helper file for `PDEBase.Control.AubryLagrangian`, for Step 2 of the proof of Theorem 7.42 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines
1855–1921).

Assume the loops at `y` of duration `> δ` have action at least `a > 0`. The constant loop gives
`L(y, 0) + c > 0`, so `q = D_vL(y, 0)` has `H(y, q) < c`, hence `H(x, q) < c` near `y + ℤⁿ`. Every
action `r` of a curve from `y + ℤⁿ` to a point `x` near `y` is at least `⟪q, x - y⟫`: if the
curve has duration `≤ σ` and small action it stays near its starting point (the Lipschitz estimate
`exists_dist_le`) and `L(γ, γ') + c ≥ ⟪q, γ'⟫`; otherwise the curve and a straight segment back to
`y` form a loop of duration `> σ`, whose action is at least some `a'` (the book's remark on
multiples of a loop), so `r ≥ a' - O(|x - y|)`. Hence `S(x, y) ≥ ⟪q, x - y⟫` near `y`, so
`q ∈ D⁻S(·, y)(y)` while `H(y, q) < c`: the supersolution test fails at `y`.

## Main declarations

* `PDEBase.Control.inner_le_actionOf`
* `PDEBase.Control.not_mem_projectedAubrySet_of_loops_lower_bound` -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- The constant curve `y` with velocity `0`. -/
lemma isActionCurve_const (y : Euc n) {T : ℝ} (hT : 0 < T) :
    IsActionCurve L (fun _ => y) (fun _ => 0) 0 T where
  lt := hT
  int_vel := intervalIntegrable_const
  int_lag := intervalIntegrable_const
  eq_int s hs := by simp

/-- The constant loop at `y` of duration `δ + 1` has action `(δ + 1) (L(y, 0) + c)`, so if the
loops of duration `> δ` have action at least `a > 0`, then `L(y, 0) + c > 0`. -/
lemma pos_of_loops_lower_bound {c δ a : ℝ} {y : Euc n} (hδ : 0 < δ) (ha : 0 < a)
    (hlow : ∀ r ∈ loopActionValues L c δ y, a ≤ r) : 0 < L y 0 + c := by
  have hT : 0 < δ + 1 := by linarith
  have hcur := isActionCurve_const (L := L) y hT
  have hmem := mem_loop_of_curve (c := c) (δ := δ) (y := y) (k := 0) hcur (by linarith)
    (by ext i; simp [latticeVec]) rfl
  have h1 := hlow _ hmem
  have e : actionOf L c (fun _ => y) (fun _ => 0) 0 (δ + 1) = (δ + 1) * (L y 0 + c) := by
    simp [actionOf]
    ring
  rw [e] at h1
  by_contra hneg
  push_neg at hneg
  nlinarith

/-- A lattice vector of norm `< 1` is zero. -/
lemma eq_zero_of_norm_latticeVec_lt_one {k : Fin n → ℤ} (h : ‖latticeVec k‖ < 1) : k = 0 := by
  funext i
  by_contra hi
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
    exact_mod_cast this
  have h2 : |(k i : ℝ)| ≤ ‖latticeVec k‖ := by
    have := PiLp.norm_apply_le (latticeVec k) i
    simpa [latticeVec] using this
  linarith

/-- `H(y, D_vL(y, 0)) = -L(y, 0)`. -/
lemma hamOfTonelli_DvL_zero (hL : IsPeriodicTonelli L θ) (y : Euc n) :
    hamOfTonelli L y (DvL L y 0) = -L y 0 := by
  unfold hamOfTonelli
  rw [velOfMom_DvL' hL]
  simp

/-- **Fenchel's inequality along a curve**: if `H(γ(s), q) ≤ c` along the curve, then
`⟪q, γ b - γ a⟫ ≤ ∫ₐᵇ (L(γ, ω) + c)`. -/
lemma inner_le_actionOf (hL : IsPeriodicTonelli L θ) {c : ℝ} (q : Euc n) {γ ω : ℝ → Euc n}
    {a b : ℝ} (h : IsActionCurve L γ ω a b)
    (hH : ∀ s ∈ Icc a b, hamOfTonelli L (γ s) q ≤ c) :
    inner ℝ q (γ b - γ a) ≤ actionOf L c γ ω a b := by
  have hdisp : γ b - γ a = ∫ σ in a..b, ω σ := by
    have := h.eq_int b ⟨h.lt.le, le_rfl⟩
    rw [this]
    abel
  have hint : IntervalIntegrable (fun s => inner ℝ q (ω s)) volume a b := by
    rw [intervalIntegrable_iff]
    have := (innerSL ℝ q).integrable_comp (intervalIntegrable_iff.mp h.int_vel)
    simpa [IntegrableOn] using this
  have e : ∫ s in a..b, inner ℝ q (ω s) = inner ℝ q (γ b - γ a) := by
    rw [hdisp]
    have := (innerSL ℝ q).intervalIntegral_comp_comm h.int_vel
    simpa using this
  rw [← e]
  refine intervalIntegral.integral_mono_on h.lt.le hint (h.int_lag_add c) fun s hs => ?_
  have h1 := inner_sub_le_hamOfTonelli hL (γ s) q (ω s)
  have h2 := hH s hs
  linarith

private lemma mul_le_of_le_div_succ {Q r b : ℝ} (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hr0 : 0 ≤ r)
    (hr : r ≤ b / (Q + 1)) : Q * r ≤ b := by
  have hQ1 : 0 < Q + 1 := by linarith
  rw [le_div_iff₀ hQ1] at hr
  nlinarith

end PDEBase.Control

end
