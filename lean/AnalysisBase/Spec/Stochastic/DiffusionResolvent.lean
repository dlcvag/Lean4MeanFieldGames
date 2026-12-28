/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-! # The resolvent of a diffusion

Øksendal, *Stochastic Differential Equations*, Definition 8.1.2: for `α > 0` and a bounded
continuous function `g` on `ℝⁿ`, `R_α g(x) = E^x[∫_0^∞ e^{-αt} g(X_t) dt]` (8.1.7). Here `X y` is
the process started at `y`, so that `E^x` is the expectation for `X x`. -/

open MeasureTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The resolvent operator of a diffusion** (Øksendal, Definition 8.1.2): for the processes `X y`
started at `y`, `α > 0` and a bounded continuous function `g`,
`R_α g(x) = E^x[∫_0^∞ e^{-αt} g(X_t) dt]` (8.1.7), where `E^x` is the expectation for `X x`. -/
noncomputable def diffusionResolvent {Ω E : Type*} {mΩ : MeasurableSpace Ω} (X : E → ℝ≥0 → Ω → E)
    (P : Measure Ω) (α : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  ∫ ω, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * g (X x t.toNNReal ω)) ∂P

end AnalysisBase.Stochastic
