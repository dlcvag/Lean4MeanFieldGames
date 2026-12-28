/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcess
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim

/-!
# The multidimensional Itô process in one dimension

Øksendal, *Stochastic Differential Equations*, Section 4.2, forms the `n` Itô processes (4.2.1)
from processes `u_i` and `v_ij` that each satisfy the conditions of Definition 4.1.1. With
`n = m = 1`, the library's two definitions, `IsItoProcessMultidim` and `IsItoProcess`, ask the same
of the only coordinate: each field indexed by `Fin 1` is its value at `0`, and the sum over `Fin 1`
in (4.2.1) has one term.

## Main results

* `AnalysisBase.Stochastic.isItoProcessMultidim_iff_isItoProcess`: with `n = m = 1`, a process is
  an Itô process in the sense of (4.2.1) if and only if its coordinate is one in the sense of
  Definition 4.1.1.
-/

open MeasureTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The multidimensional Itô process in one dimension** (Øksendal, (4.2.1) with `n = m = 1`, and
Definition 4.1.1): a process `X` in `ℝ¹` with drift `u` and diffusion `v`, driven by `B` in `ℝ¹`,
is an Itô process in the sense of (4.2.1) if and only if its coordinate is a one-dimensional Itô
process with drift `u 0` and diffusion `v 0 0`, driven by the coordinate of `B`. -/
theorem isItoProcessMultidim_iff_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {u : Fin 1 → ℝ≥0 → Ω → ℝ}
    {v : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} :
    IsItoProcessMultidim X u v B ℱ P ↔
      IsItoProcess (fun t ω ↦ X t ω 0) (u 0) (v 0 0) (fun t ω ↦ B t ω 0) ℱ P := by
  constructor
  · intro h
    exact
      { mem_itoClassW := h.mem_itoClassW 0 0
        measurable_drift := h.measurable_drift 0
        adapted_drift := h.adapted_drift 0
        ae_lintegral_drift_lt_top := h.ae_lintegral_drift_lt_top 0
        ae_eq := fun t ↦ by simpa using h.ae_eq 0 t }
  · intro h
    exact
      { mem_itoClassW := Fin.forall_fin_one.2 (Fin.forall_fin_one.2 h.mem_itoClassW)
        measurable_drift := Fin.forall_fin_one.2 h.measurable_drift
        adapted_drift := Fin.forall_fin_one.2 h.adapted_drift
        ae_lintegral_drift_lt_top := Fin.forall_fin_one.2 h.ae_lintegral_drift_lt_top
        ae_eq := Fin.forall_fin_one.2 fun t ↦ by simpa using h.ae_eq t }

end AnalysisBase.Stochastic
