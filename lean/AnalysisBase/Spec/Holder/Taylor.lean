/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: Taylor polynomials on normed spaces

Definitions only. This file is part of the trusted specification layer. Its results are proved in
`AnalysisBase.Holder.TaylorJets`.

## Main definitions

* `AnalysisBase.Holder.taylorPoly`: the order-`k` Taylor polynomial of a function between real
  normed spaces, built from the diagonal values `Dʲu(x₀)[h]ʲ` of its iterated Fréchet derivatives.

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

open Finset
open scoped Nat

namespace AnalysisBase.Holder

/-- The order-`k` Taylor polynomial of `u` at `x₀`, evaluated at `x`:
`∑ j ≤ k, (j !)⁻¹ • Dʲu(x₀)[x - x₀]ʲ`. No smoothness is assumed: `iteratedFDeriv` is Mathlib's, so
a derivative that doesn't exist counts as `0`. -/
noncomputable def taylorPoly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (u : E → F) (x₀ x : E) : F :=
  ∑ j ∈ range (k + 1), (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j u x₀ (fun _ => x - x₀)

end AnalysisBase.Holder
