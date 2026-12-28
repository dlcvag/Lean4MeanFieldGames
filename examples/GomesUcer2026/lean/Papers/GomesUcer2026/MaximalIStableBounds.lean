/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalInitial
import Papers.GomesUcer2026.MaximalTraces

/-!
# Uniform bounds for monotone sequences in `𝒰(m)`: the first step of `strong-ae-stable`

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3080-3095), first paragraph: for
`u₁ ≤ u₂ ≤ …` in `𝒰(m)` the total variation of `((u_n)_t, Du_n)` and the `L¹` norm of the traces are
bounded uniformly in `n`.

* `integral_negPart_mono`: `u ≤ v` gives `∫ (v(0))⁻ ≤ ∫ (u(0))⁻`, the paper's
  `un-trivial-lowerbound` (the traces are ordered, `HasTimeTraces.le`).
* `integral_rpow_grad_le`: the unweighted bound `∫ |Du|^α ≤ C (∫ w + K |𝕋ᵈ| + ∫ u(0)⁻)` for every
  element of `𝒮(m)` (`Du-Lalpha:mfgsolution`), `w = C (m^{β-1} + V)`. It uses the coercivity of `H`,
  the Hamilton-Jacobi inequality and the Green formula with the test `1`.

The paper derives the second bound through `prop:u-derivatives-bound`; the route here is shorter
(it integrates the coercivity inequality directly) and gives the same estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Mono

variable {d : ℕ} {T : ℝ} {u v : Q d → ℝ} {a a' b b' : UnitAddTorus (Fin d) → ℝ}

/-- `un-trivial-lowerbound` (`main.tex` 3085-3087): ordered functions have ordered negative parts
of their initial traces. -/
theorem integral_negPart_mono (hu : HasTimeTraces T u a b) (hv : HasTimeTraces T v a' b')
    (huv : ∀ᵐ z ∂cylinderMeasure d T, u z ≤ v z) :
    (∫ x, max (-(a' x)) 0 ∂torusMeasure d) ≤ ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨hle, -⟩ := HasTimeTraces.le hu hv huv
  refine integral_mono_ae (hv.2.2.1.neg.pos_part) (hu.2.2.1.neg.pos_part) ?_
  filter_upwards [hle] with x hx
  exact max_le_max (neg_le_neg hx) le_rfl

end Mono

section Constant

variable {d : ℕ}

/-- The constant test `1`. -/
def oneTest (d : ℕ) : C1PeriodicTest d where
  toFun := fun _ => 1
  contDiff := contDiff_const
  periodic := fun _ _ _ => rfl

theorem oneTest_toCylinder (z : Q d) : (oneTest d).toCylinder z = 1 := rfl

theorem oneTest_timeDeriv (z : Q d) : (oneTest d).timeDeriv z = 0 := by
  simp [C1PeriodicTest.timeDeriv, oneTest]

end Constant

section Grad

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

include D in
/-- **`Du-Lalpha:mfgsolution`** (`main.tex` 3085-3090) for the class `𝒮(m)`:
`∫ |Du|^α ≤ C (∫ w + K |𝕋ᵈ| + ∫ u(0)⁻)` with `w = C (m^{β-1} + V)` and `u_T ≤ K`; the constant
does not depend on `u`. -/
theorem integral_rpow_grad_le (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {K : ℝ} (hK : ∀ x, terminalValue D x ≤ K)
    (hBV : HasAnisotropicBV T u gr τ) (htr : HasTimeTraces T u a bT)
    (hα : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T))
    (hsing : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)
    (hj : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0)
    (hterm : ∀ᵐ x ∂torusMeasure d, bT x ≤ terminalValue D x) :
    (∫ z, ‖gr z‖ ^ α ∂cylinderMeasure d T) ≤
      D.C * ((∫ z, D.C * (‖m z‖ ^ (β - 1) + D.V z) ∂cylinderMeasure d T) +
        K * (torusMeasure d).real univ + ∫ x, max (-(a x)) 0 ∂torusMeasure d) := by
  have hβ := D.hβ
  have hα1 := D.hα
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one hβ).le
  set μ := cylinderMeasure d T with hμ
  set w : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hwdef
  have hw : MemLp w (ENNReal.ofReal (bp β)) μ :=
    ((memLp_pow_of_memLp hβ hm).add D.potential).const_mul D.C
  have hwint : Integrable w μ := hw.integrable hq1
  have hrn : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ _
  have hgint : Integrable (fun z => ‖gr z‖ ^ α) μ := by
    have := hα.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  -- pointwise: `|Du|^α ≤ C (u_t^ac + w)`
  have hpt : ∀ᵐ z ∂μ, ‖gr z‖ ^ α ≤ D.C * (τ.rnDeriv μ z + w z) := by
    filter_upwards [hj, D.growth, hm0] with z h1 h2 h3
    have h4 := (h2 (gr z) (Real.toNNReal (m z))).2.2
    rw [Real.coe_toNNReal _ h3] at h4
    have hC := D.hC
    have h5 : ‖gr z‖ ^ α / D.C ≤ τ.rnDeriv μ z + D.C * (m z ^ (β - 1) + D.V z) := by linarith
    have h6 : ‖m z‖ = m z := by rw [Real.norm_eq_abs, abs_of_nonneg h3]
    simp only [hwdef, h6]
    rw [div_le_iff₀ hC] at h5
    linarith
  have hint1 : (∫ z, ‖gr z‖ ^ α ∂μ) ≤ ∫ z, D.C * (τ.rnDeriv μ z + w z) ∂μ :=
    integral_mono_ae hgint ((hrn.add hwint).const_mul D.C) hpt
  rw [integral_const_mul, integral_add hrn hwint] at hint1
  -- `∫ u_t^ac ≤ τ(Q) = ∫ b - ∫ a`
  obtain ⟨a', b', htr', -, hgreen⟩ := bv_time_trace_green u gr τ hBV
  obtain ⟨hae, hbe⟩ := hasTimeTraces_unique htr htr'
  obtain ⟨-, -, hbi, hai, hg⟩ := hgreen (oneTest d)
  have hone : (∫ z, u z * (oneTest d).timeDeriv z ∂μ) = 0 := by
    simp [oneTest_timeDeriv]
  rw [hone, zero_add] at hg
  simp only [oneTest_toCylinder, mul_one] at hg
  have hlow : (∫ z, 1 * τ.rnDeriv μ z ∂μ) ≤ ∫ᵛ z, (1 : ℝ) ∂•τ :=
    integral_mul_rnDeriv_le μ τ hsing measurable_const (fun _ => zero_le_one) (C := 1)
      (fun _ => le_rfl)
  simp only [one_mul] at hlow
  have hai' : Integrable a' (torusMeasure d) := by simpa [oneTest_toCylinder] using hai
  have hbi' : Integrable b' (torusMeasure d) := by simpa [oneTest_toCylinder] using hbi
  have hbK : (∫ x, b' x ∂torusMeasure d) ≤ ∫ x, K ∂torusMeasure d := by
    refine integral_mono_ae hbi' (integrable_const K) ?_
    filter_upwards [hbe, hterm] with x h1 h2
    rw [← h1]; exact h2.trans (hK x)
  have haK : (-(∫ x, a' x ∂torusMeasure d)) ≤ ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
    rw [← integral_neg]
    refine integral_mono_ae hai'.neg (htr.2.2.1.neg.pos_part) ?_
    filter_upwards [hae] with x hx
    rw [← hx]; exact le_max_left _ _
  rw [integral_const] at hbK
  simp only [smul_eq_mul] at hbK
  have hC := D.hC
  have : ∫ z, τ.rnDeriv μ z ∂μ ≤ K * (torusMeasure d).real univ +
      ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
    have e : (∫ z, τ.rnDeriv μ z ∂μ) ≤ (∫ x, b' x ∂torusMeasure d) - ∫ x, a' x ∂torusMeasure d := by
      linarith
    rw [mul_comm]
    linarith
  have := mul_le_mul_of_nonneg_left this hC.le
  linarith

end Grad

end

end Papers.GomesUcer2026
