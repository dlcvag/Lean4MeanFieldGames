/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Interface to TauCeti's global solution of a globally Lipschitz autonomous ODE

Thin interface layer restating `ODE.globalSolution` and its basic properties, from
`TauCeti/Analysis/ODE/GlobalSolution.lean`, in `AnalysisBase.ODE.Upstream`. Nothing is proved
here: library modules use the global solution without importing TauCeti directly.
-/

open scoped NNReal

namespace AnalysisBase.ODE.Upstream

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The global solution of a globally Lipschitz autonomous ODE**: the unique curve `γ : ℝ → E`
with `γ 0 = x` and `γ' t = v (γ t)` for every `t`. -/
noncomputable abbrev globalSolution (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    ℝ → E :=
  _root_.ODE.globalSolution v hv x

/-- The global solution starts at the prescribed initial point. -/
theorem globalSolution_zero (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    globalSolution v hv x 0 = x :=
  _root_.ODE.globalSolution_zero v hv x

/-- The global solution solves the differential equation at every time. -/
theorem hasDerivAt_globalSolution (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E)
    (t : ℝ) : HasDerivAt (globalSolution v hv x) (v (globalSolution v hv x t)) t :=
  _root_.ODE.hasDerivAt_globalSolution v hv x t

/-- **Uniqueness.** Any curve on the whole line solving `γ' = v ∘ γ` is the global solution
through its own initial value. -/
theorem eq_globalSolution (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (v (γ t)) t) : γ = globalSolution v hv (γ 0) :=
  _root_.ODE.eq_globalSolution v hv hγ

/-- **Joint continuity** of the global solution in time and initial condition. -/
theorem continuous_globalSolution (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) :
    Continuous fun p : ℝ × E => globalSolution v hv p.2 p.1 :=
  _root_.ODE.continuous_globalSolution v hv

end AnalysisBase.ODE.Upstream
