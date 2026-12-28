/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcess

/-! # Specification: continuous Itô processes

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, takes the integral in (4.1.3) to be a
`t`-continuous version (p. 33, after the proof of Theorem 3.2.5: "From now on we shall always
assume that `∫_0^t f(s, ω) dB_s(ω)` means a `t`-continuous version of the integral"), so the Itô
processes of its Chapter 4, and the solutions of the stochastic differential equations of its
Chapter 5, are adapted processes with continuous paths. `IsItoProcess` asks nothing of `X` beyond
(4.1.3), and Itô's formula (Theorem 4.1.2) takes the joint measurability, the adaptedness and the
almost surely continuous paths of `X` as hypotheses. `IsContinuousItoProcess X u v B ℱ P` names
these three properties together with `IsItoProcess`, which is unchanged.

## Main definitions

* `AnalysisBase.Stochastic.IsContinuousItoProcess`: `X` is the Itô process `dX_t = u dt + v dB_t`,
  jointly measurable, adapted to `ℱ`, and with almost every path continuous. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Continuous Itô process**: `X` is the Itô process `dX_t = u dt + v dB_t` for `B` and the
filtration `ℱ` (Øksendal, Definition 4.1.1, as `IsItoProcess`), `(t, ω) ↦ X_t(ω)` is jointly
measurable, `X` is adapted to `ℱ`, and almost every path `t ↦ X_t(ω)` is continuous. These are
the properties of the book's Itô processes, whose integrals are `t`-continuous versions, that
Itô's formula uses. -/
structure IsContinuousItoProcess (X u v B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop extends IsItoProcess X u v B ℱ P where
  /-- `(t, ω) ↦ X_t(ω)` is jointly measurable. -/
  measurable : Measurable (Function.uncurry X)
  /-- `X` is adapted to `ℱ`. -/
  adapted : Adapted ℱ X
  /-- Almost every path `t ↦ X_t(ω)` is continuous. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω

end AnalysisBase.Stochastic
