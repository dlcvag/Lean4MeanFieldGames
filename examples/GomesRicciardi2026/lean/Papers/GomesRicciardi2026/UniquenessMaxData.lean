/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedClass

/-!
# The order of the lateral traces (packet P16, paper 2300, `gap:BV-trace`)

Record: `docs/proposals/GR-UNIQUENESS.md`.

* `LateralTraceOrder`: a standard fact (a nonnegative function of the class has nonnegative
  lateral trace), proved in `UniquenessLateral` (`lateralTraceOrder`). It is the tacit step "since
  `z ≥ u` and `m₀, j ≥ 0`, `𝒦(z) ≤ 𝒦(u)`" (2300): the lateral part `∫∫ j z_Lat ≥ ∫∫ j u_Lat`.
  It is carried as a named hypothesis in the statements that use it; `lateralTraceOrder`
  discharges it.

The maximum of two admissible data is `exists_max_datum_paper` (`UniquenessMajorant`): it
replaces the former `exists_max_datum`, which used the library's maximum calculus for the
inequality instead of the paper's regularization with a common source majorant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.BoundedVariation

namespace GomesRicciardiChallenge

/-- **Order of the lateral traces**: a function of the class with a.e. nonnegative values has a.e.
nonnegative lateral witness (proved in `UniquenessLateral`). -/
def LateralTraceOrder (N : ℕ) (a b : Point N) (T : ℝ) : Prop :=
  ∀ {w : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
    {w0 wEnd : Point N → ℝ} {wLat : SpaceTime N → ℝ},
    IsAnisoBV a b T w g τ w0 wEnd wLat → (∀ᵐ z ∂(cylMeasure a b T), 0 ≤ w z) →
      ∀ᵐ z ∂(lateralMeasure a b T), 0 ≤ wLat z

end GomesRicciardiChallenge
end
