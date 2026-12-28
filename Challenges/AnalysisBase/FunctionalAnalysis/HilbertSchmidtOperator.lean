/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.HilbertSchmidtKernel

/-!
# Challenge: Hilbert–Schmidt integral operators: compactness and self-adjointness

Targets for `AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel` that use
`hilbertSchmidtOperator`: for a kernel `K ∈ L²(μ × ν)` the integral operator is compact, and on
`L²(μ)` it is self-adjoint exactly when `K` equals its conjugate transpose almost everywhere
(Friedman, *Foundations of Modern Analysis*, Problem 5.1.4 and §6.9).
-/

namespace AnalysisBase.FunctionalAnalysis

open scoped InnerProductSpace Topology ComplexConjugate ENNReal
open MeasureTheory Filter Set

/-- **Friedman Problem 5.1.4 (p. 188) and Section 6.9 (p. 238)**
(`Hilbert-Schmidt-Kernel-Compact`):
For `σ`-finite measure spaces `(X, μ)` and `(Y, ν)` and a square-integrable kernel
`K ∈ L²(μ × ν)`, the integral operator `hilbertSchmidtOperator μ ν K hK` from `L²(ν)` into
`L²(μ)` is a compact operator. -/
theorem hilbertSchmidtOperator_isCompactOperator
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) :
    IsCompactOperator (hilbertSchmidtOperator μ ν K hK) := by
  sorry

/-- **Friedman Section 6.9 (p. 238)** (`Hilbert-Schmidt-Kernel-Self-Adjoint`):
Let `(X, μ)` be a `σ`-finite measure space and let `K ∈ L²(μ × μ)` be a square-integrable kernel.
The integral operator `hilbertSchmidtOperator μ μ K hK` on `L²(μ)` is self-adjoint if and only if
`K` is Hermitian-symmetric almost everywhere, i.e., `K (x, y) = conj (K (y, x))` for
`(μ.prod μ)`-almost every `(x, y)`. -/
theorem hilbertSchmidtOperator_isSelfAdjoint_iff
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ]
    (K : X × X → 𝕜) (hK : MemLp K 2 (μ.prod μ)) :
    IsSelfAdjoint (hilbertSchmidtOperator μ μ K hK) ↔
      K =ᵐ[μ.prod μ] fun p => conj (K p.swap) := by
  sorry

end AnalysisBase.FunctionalAnalysis
