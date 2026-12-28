/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Final
import Papers.GomesUcer2026.StrongBVFinal
import Papers.GomesUcer2026.StrongFull

/-!
# The results that were conditional on Step 2, now unconditional

`upsilon_improved` (`StrongStep2Final.lean`) proves Lemma `lem:upsilon-improved`
(`main.tex` 2238-2585) from Assumption 5 (`HighestOrderFree`). Each theorem below is the
corresponding `_of_upsilonImproved` / `_of_step2` theorem with the hypothesis
`UpsilonImproved D m gr τ a` replaced by `HighestOrderFree D` (and the finite VI-solution `hvi` with
the bounds `h4`, from which `upsilon_improved` is obtained). Nothing else is assumed.

* `transport_tested`: Lemma `lem:transport-tested-upsilon.minus.u` (`main.tex` 2762-2808);
* `vi_gives_hjb`: Lemma `lem:vi-gives-hjb` (`main.tex` 2587-2706);
* `hj_Linfty`, `hj_Lbeta`: `weak-sol-upsilon-equals-u` (`main.tex` 2615-2640);
* `m_mul_upsilon_t_integrable`: Remark `rmk:m-upsilon-t-integrable` (`main.tex` 2250-2279);
* `full_test_functions`: Lemma `full-test-functions` (`main.tex` 2708-2760);

`weak_is_strong` (Theorem `weak.is.strong`) is already unconditional in `StrongStep2Final.lean`.

`mDu_shift` (the unconditional `mDu_shift_of_step2`) is in `StrongFinal2.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Final

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- **Lemma `lem:transport-tested-upsilon.minus.u`** (`main.tex` 2762-2808), unconditionally
(Assumption 5). -/
theorem transport_tested (hR : HighestOrderFree D)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ)
    {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
    {aυ bυ : UnitAddTorus (Fin d) → ℝ} (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Integrable (transportIntegrand (T := T) D m gr τ gυ τυ gr) (cylinderMeasure d T) ∧
      (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d) ≤
        ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂cylinderMeasure d T :=
  transport_tested_of_step2 D (upsilon_improved D hR hvi h4) hvi h4 h5 hυ

/-- **Lemma `lem:vi-gives-hjb`** (`main.tex` 2587-2706), unconditionally (Assumption 5). -/
theorem vi_gives_hjb (hR : HighestOrderFree D)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) :
    (∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0) ∧
    (∀ᵐ z ∂cylinderMeasure d T, 0 < m z →
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) = 0) :=
  vi_gives_hjb_of_upsilonImproved (upsilon_improved D hR hvi h4) hvi h4 h5

/-- **`weak-sol-upsilon-equals-u` for `μ ∈ L^∞`** (`main.tex` 2615-2617), unconditionally. -/
theorem hj_Linfty (hR : HighestOrderFree D)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) {μt : Q d → ℝ}
    (hμ : MemLp μt ⊤ (cylinderMeasure d T)) (hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z) :
    Integrable (hjIntegrand D m gr τ μt) (cylinderMeasure d T) ∧
      0 ≤ ∫ z, hjIntegrand D m gr τ μt z ∂cylinderMeasure d T :=
  hj_Linfty_of_upsilonImproved D (upsilon_improved D hR hvi h4) (admissible_of_weak hvi h4 h5)
    hμ hμ0

/-- **`weak-sol-upsilon-equals-u` for `μ ∈ L^β` with `ess sup (μ - m) < ∞`**
(`main.tex` 2619-2640), unconditionally. -/
theorem hj_Lbeta (hR : HighestOrderFree D)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) {μt : Q d → ℝ}
    (hμ : MemLp μt (ENNReal.ofReal β) (cylinderMeasure d T))
    (hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z)
    (hbd : ∃ M : ℝ, ∀ᵐ z ∂cylinderMeasure d T, μt z - m z ≤ M) :
    Integrable (hjIntegrand D m gr τ μt) (cylinderMeasure d T) ∧
      0 ≤ ∫ z, hjIntegrand D m gr τ μt z ∂cylinderMeasure d T :=
  hj_Lbeta_of_upsilonImproved D (upsilon_improved D hR hvi h4) (admissible_of_weak hvi h4 h5) h4
    hvi.2.1 hμ hμ0 hbd

/-- **Remark `rmk:m-upsilon-t-integrable`** (`main.tex` 2250-2279), unconditionally: a finite
VI-solution `m` with the bounds `h4` has `m |υ_t^ac| ∈ L¹` for every admissible `υ`. -/
theorem m_mul_upsilon_t_integrable (hR : HighestOrderFree D)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) {υ : Q d → ℝ} {gυ : Q d → E d}
    {τυ : SignedMeasure (Q d)} {aυ bυ : UnitAddTorus (Fin d) → ℝ}
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Integrable (fun z => m z * |τυ.rnDeriv (cylinderMeasure d T) z|) (cylinderMeasure d T) :=
  m_mul_upsilon_t_integrable_of_upsilonImproved D (upsilon_improved D hR hvi h4) h4.1 hvi.2.1 hυ

/-- **Lemma `full-test-functions`** (`main.tex` 2708-2760), unconditionally (Assumption 5). -/
theorem full_test_functions (hR : HighestOrderFree D)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) {μt : Q d → ℝ}
    (hμ : MemLp μt (ENNReal.ofReal β) (cylinderMeasure d T))
    (hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z)
    (hbd : ∃ M : ℝ, ∀ᵐ z ∂cylinderMeasure d T, μt z - m z ≤ M)
    {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
    {aυ bυ : UnitAddTorus (Fin d) → ℝ} (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Integrable (UpsilonIntegrand D m gr τ μt gυ τυ) (cylinderMeasure d T) ∧
      0 ≤ (∫ z, UpsilonIntegrand D m gr τ μt gυ τυ z ∂cylinderMeasure d T) -
        ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d :=
  full_test_functions_of_upsilonImproved D (upsilon_improved D hR hvi h4) hvi h4 h5 hμ hμ0 hbd hυ

end Final

end

end Papers.GomesUcer2026
