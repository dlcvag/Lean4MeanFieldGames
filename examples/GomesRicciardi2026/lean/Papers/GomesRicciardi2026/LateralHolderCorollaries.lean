/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LateralHolderMain
import Papers.GomesRicciardi2026.ExistenceMFGAssemble

/-!
# Existence without `BoundaryHolder` and `LateralHolder`

Record: `docs/proposals/GR-LATERAL-HOLDER.md`.

The two Hölder estimates up to the boundary are now theorems (`boundaryHolder`, `lateralHolder`),
so the existence statement no longer takes them as hypotheses:

* `exists_relaxed_minimizer_unconditional`: `pro:ex_relax` from `Hypothesis`, `HypothesisPositive`,
  `HypothesisEven`, `HypothesisHolder`;
* the existence statement of the rectangular theorem is assembled in `MainTheorems.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **Existence of a minimizer of the relaxed problem** (`pro:ex_relax`), with no open-point
hypothesis. -/
theorem exists_relaxed_minimizer_unconditional (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) :
    ∃ (V : ℝ) (d : RelaxedData N), d.IsAdmissible a b T H uT q r ∧
      relaxedK a b T f m0 j d = V ∧ relaxedValue a b T f H m0 j uT q r = (V : EReal) ∧
      primalValue a b T f H m0 j uT = (V : EReal) :=
  exists_relaxed_minimizer hp hpos hHe hHold (boundaryHolder hp hHe hHold)
    (lateralHolder hp hHe hHold)

end GomesRicciardiChallenge

end
