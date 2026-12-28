/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Specification: the multidimensional Itô integral

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Definition 3.3.1: for an `n`-dimensional Brownian
motion `B = (B_1, …, B_n)` and an `m × n` matrix `v = [v_ij(t, ω)]` of processes, each in the
class `V_H(S, T)` for a filtration `H` for which every `B_j` is a martingale, `∫_S^T v dB` is the
`m × 1` matrix (column vector) whose `i`-th component is the sum of 1-dimensional Itô integrals
`∑_{j=1}^n ∫_S^T v_ij(s, ω) dB_j(s, ω)`.

Here the components are elements of `L²(P)`, given by `itoIntegral` against the coordinate
processes `t ↦ B t ω j`, for a filtration `ℱ` that is a parameter, as for `itoIntegral`.

## Main definitions

* `AnalysisBase.Stochastic.itoIntegralMatrix`: the multidimensional Itô integral `∫_S^T v dB`.
-/

open MeasureTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Øksendal's **multidimensional Itô integral** (Definition 3.3.1): for an `n`-dimensional process
`B` and an `m × n` matrix `v` of processes, `∫_S^T v dB` is the vector of `L²(P)` whose `i`-th
component is `∑_j ∫_S^T v_ij dB_j`, a sum of 1-dimensional Itô integrals (`itoIntegral`) against
the coordinates `B_j` of `B`. -/
noncomputable def itoIntegralMatrix {m n : ℕ} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S T : ℝ≥0) (v : Fin m → Fin n → ℝ≥0 → Ω → ℝ) :
    Fin m → Lp ℝ 2 P :=
  fun i ↦ ∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v i j)

end AnalysisBase.Stochastic
