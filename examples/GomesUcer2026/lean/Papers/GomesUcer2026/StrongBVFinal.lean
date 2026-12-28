/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongBVAdmissible

/-!
# Theorem `weak.is.strong`, conditional on Step 2 only

`StrongTransport.lean` and `StrongAssembly.lean` prove Steps 5 and 6 of Theorem `weak.is.strong`
under the extra hypotheses `ConvexAdmissible` and `BVAlgebra`. `StrongBVAdmissible.lean` proves
both for the weak solution, from the admissibility of `u` (`admissible_of_weak`), `m ≥ 0` and
`m ∈ L¹` (`FiniteVI`). Here the two hypotheses are discharged:

* `transport_tested_of_step2`: Lemma `lem:transport-tested-upsilon.minus.u`
  (`main.tex` 2762-2808);
* `weak_is_strong_of_step2`: Theorem `weak.is.strong` (`main.tex` 2810-2860).

**Both are conditional on Step 2 only**: the hypothesis `hup : UpsilonImproved D m gr τ a`, the
conclusion of Lemma `lem:upsilon-improved` (`main.tex` 2238-2540), which is not proved in this
file. No other unproved fact is assumed.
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

/-- **Lemma `lem:transport-tested-upsilon.minus.u`** (`main.tex` 2762-2808), **conditional on
Step 2** (`UpsilonImproved`) only: the closure of the admissible class under convex combinations
with `u` is proved (`convexAdmissible_of_admissible`). -/
theorem transport_tested_of_step2 (hup : UpsilonImproved D m gr τ a)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ)
    {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
    {aυ bυ : UnitAddTorus (Fin d) → ℝ} (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Integrable (transportIntegrand (T := T) D m gr τ gυ τυ gr) (cylinderMeasure d T) ∧
      (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d) ≤
        ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂cylinderMeasure d T :=
  transport_tested_of_upsilonImproved D hup hvi h4 h5
    (convexAdmissible_of_admissible D hvi.2.1 hvi.1 (admissible_of_weak hvi h4 h5)) hυ

/-- **Theorem `weak.is.strong`** (`main.tex` 2810-2860), **conditional on Step 2**
(`UpsilonImproved`, the conclusion of Lemma `lem:upsilon-improved`) **only**: `BVAlgebra` is
proved (`bvAlgebra_of_admissible`). -/
theorem weak_is_strong_of_step2 (hup : UpsilonImproved D m gr τ a)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) :
    IsMFGSolutionCyl D m u gr τ a bT :=
  weak_is_strong_of_upsilonImproved D hup
    (bvAlgebra_of_admissible D hvi.2.1 hvi.1 (admissible_of_weak hvi h4 h5)) hvi h4 h5

end Final

end

end Papers.GomesUcer2026
