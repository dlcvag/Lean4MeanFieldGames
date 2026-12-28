/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongTransport

/-!
# The classes `𝒰(m)` and `𝒮(m)` and the first bound on `𝒰(m)`

Gomes and Üçer, Definition `def:u-classes-at-given-m` (`main.tex` 380-400), on the cylinder model,
and the first estimate of Proposition `prop:uinitial.and.m.bound:mfgsolution`
(`main.tex` 2871-2885).

* `ValueClassCyl D m`: the class `𝒰(m)`: `u` with data `(Du, u_t, u(0,·), u(T,·))` such that
  `(m,u)` is an MFG-solution (`IsMFGSolutionCyl`) with the five integrability bounds
  (`FourBounds`, `FifthBound`). Mirrors `TimeDependentMFGChallenge.ValueClassU`.
* `SubsolutionClassCyl D m`: the class `𝒮(m)`: `u ∈ BV` with the same bounds, `u_t^s ≥ 0`,
  `-u_t^ac + H(Du,m) ≤ 0` almost everywhere, and `u(T,·) ≤ u_T`. Mirrors
  `TimeDependentMFGChallenge.SubsolutionClassS`.
* `valueClass_subset`: `𝒰(m) ⊆ 𝒮(m)`.
* `neg_rnDeriv_le`, `integral_negPart_rnDeriv_le`: the bound `∫ ((u_t)⁻)^β' ≤ C` of
  `ut.minus-Lbeta':mfgsolution`, with `C = ∫ (C₀(m^{β-1} + V))^β'` independent of `u`.

All the definitions here are new and need the owner's approval.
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

section Classes

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- The class `𝒰(m)` (`def:Um`): value functions `u` such that `(m,u)` is an MFG-solution
satisfying the five integrability bounds, for some derivative data of `u`. -/
def ValueClassCyl (m : Q d → ℝ) : Set (Q d → ℝ) :=
  {u | ∃ (gr : Q d → E d) (τ : SignedMeasure (Q d)) (a bT : UnitAddTorus (Fin d) → ℝ),
    IsMFGSolutionCyl D m u gr τ a bT ∧ FourBounds T α β m gr τ ∧ FifthBound T β D.H gr τ}

/-- The class `𝒮(m)` (`def:Um-tilde`): admissible subsolutions; no transport equation and no
initial condition. -/
def SubsolutionClassCyl (m : Q d → ℝ) : Set (Q d → ℝ) :=
  {u | ∃ (gr : Q d → E d) (τ : SignedMeasure (Q d)) (a bT : UnitAddTorus (Fin d) → ℝ),
    HasAnisotropicBV T u gr τ ∧ HasTimeTraces T u a bT ∧
    FourBounds T α β m gr τ ∧ FifthBound T β D.H gr τ ∧
    (∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A) ∧
    (∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0) ∧
    ∀ᵐ x ∂torusMeasure d, bT x ≤ terminalValue D x}

/-- `𝒰(m) ⊆ 𝒮(m)` (`main.tex` 399). -/
theorem valueClass_subset (m : Q d → ℝ) : ValueClassCyl D m ⊆ SubsolutionClassCyl D m := by
  rintro u ⟨gr, τ, a, bT, hsol, h4, h5⟩
  exact ⟨gr, τ, a, bT, hsol.value_bv, hsol.traces, h4, h5, hsol.hj_singular_nonneg, hsol.hj_le,
    hsol.terminal_le⟩

end Classes

section Bounds

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}

/-- The Hamilton-Jacobi inequality with the lower bound `eq:assH.lower.simple` of `H` gives
`-u_t^ac ≤ C (m^{β-1} + V)` (`hjb-estimated-wo-Du:mfgsolution`, `main.tex` 2885). -/
theorem neg_rnDeriv_le (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hle : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0) :
    ∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) ≤ D.C * (m z ^ (β - 1) + D.V z) := by
  filter_upwards [hm0, hle, D.growth] with z hm hl hg
  have h := (hg (gr z) (Real.toNNReal (m z))).2.2
  rw [Real.coe_toNNReal _ hm] at h
  have hC := D.hC
  have : 0 ≤ ‖gr z‖ ^ α / D.C := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hC.le
  linarith

/-- **`ut.minus-Lbeta':mfgsolution`** (`main.tex` 2884-2887): for `m ∈ L^β` and a solution of the
Hamilton-Jacobi inequality, `∫ ((u_t^ac)⁻)^β' ≤ ∫ (C (m^{β-1} + V))^β'`, a bound independent of
`u`. -/
theorem integral_negPart_rnDeriv_le (hβ : 1 < β)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hle : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0) :
    Integrable (fun z => (D.C * (m z ^ (β - 1) + D.V z)) ^ bp β) (cylinderMeasure d T) ∧
    (∫ z, (max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0) ^ bp β ∂cylinderMeasure d T) ≤
      ∫ z, (D.C * (m z ^ (β - 1) + D.V z)) ^ bp β ∂cylinderMeasure d T := by
  have hbp : 0 < bp β := by
    have : 0 < β - 1 := by linarith
    unfold bp
    positivity
  have hpow : MemLp (fun z => ‖m z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    memLp_pow_of_memLp hβ hm
  have hw : MemLp (fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z)) (ENNReal.ofReal (bp β))
      (cylinderMeasure d T) :=
    (hpow.add D.potential).const_mul D.C
  have hint := hw.integrable_norm_rpow (by simpa using hbp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hbp.le] at hint
  have hwm : ∀ᵐ z ∂cylinderMeasure d T, ‖m z‖ = m z := by
    filter_upwards [hm0] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
  have hnn : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ D.C * (m z ^ (β - 1) + D.V z) := by
    filter_upwards [hm0, D.potential_one] with z h1 h2
    have := D.hC
    have := Real.rpow_nonneg h1 (β - 1)
    positivity
  have hint' : Integrable (fun z => (D.C * (m z ^ (β - 1) + D.V z)) ^ bp β)
      (cylinderMeasure d T) := by
    refine hint.congr ?_
    filter_upwards [hwm, hnn] with z h1 h2
    rw [h1, Real.norm_eq_abs, abs_of_nonneg h2]
  refine ⟨hint', ?_⟩
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) hint' ?_
  · exact Real.rpow_nonneg (le_max_right _ _) _
  · filter_upwards [neg_rnDeriv_le D hm0 hle, hnn] with z h1 h2
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le h1 h2) hbp.le

end Bounds

end

end Papers.GomesUcer2026
