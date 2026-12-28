/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# The cylinder initial slice

The spatial `Lp` space of the torus, the scalar reconstruction of a cylinder function from its
weak time derivative, and the initial slice of a cylinder Sobolev class: the spatial `Lp` class
of the reconstructed representative at time zero.

The first five definitions are moved unchanged, under their names, from the production modules
`AnalysisBase.Sobolev.CylinderTrace` and `AnalysisBase.Sobolev.CylinderRepresentative`, by the
owner's ruling R14 of 4 December 2026. `initialSlice` is new. The production module
`AnalysisBase.Sobolev.CylinderTraceTheorem` proves that its guard always holds
(`memLp_canonicalRep_initial_slice`), and that for `0 < T` it is the value of the bounded linear
initial trace (`initialTrace_apply_eq_initialSlice`). Linearity and boundedness of the trace are
production theorems, not part of this specification.
-/

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.Sobolev.CylinderTrace

/-- Native spatial Lp classes, with the normalized Haar measure of the torus model. -/
noncomputable abbrev SpatialLp (d : ℕ) (p : ℝ≥0∞) :=
  Lp ℝ p (AnalysisBase.Domains.torusMeasure d)

end AnalysisBase.Sobolev.CylinderTrace

namespace AnalysisBase.Sobolev.CylinderRepresentative

noncomputable section

/-- The scalar terminal primitive `-∫ s in t..T, g (s, x)` of a cylinder function `g`, vanishing
at the terminal time `t = T`. -/
def scalarTerminalPrimitive {d : ℕ} (T : ℝ)
    (g : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  -∫ s in z.1..T, g (s, z.2)

/-- Spatial time mean `(1 / T) ∫ t in Ioo 0 T, f (t, x)` of a cylinder function. -/
def timeMean {d : ℕ} (T : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  T⁻¹ * ∫ t in Ioo 0 T, f (t, x)

/-- Candidate terminal trace representative at `t = T` reconstructed from `(f, g)`. -/
def terminalTraceFun {d : ℕ} (T : ℝ) (f g : ℝ × UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  timeMean T (fun z => f z - scalarTerminalPrimitive T g z) x

/-- Canonical representative of `f` reconstructed from its weak time derivative `g` and its
reconstructed terminal value `terminalTraceFun T f g`. -/
def canonicalRep {d : ℕ} (T : ℝ) (f g : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  terminalTraceFun T f g z.2 + scalarTerminalPrimitive T g z

end

end AnalysisBase.Sobolev.CylinderRepresentative

namespace AnalysisBase.Sobolev.CylinderTraceTheorem

open AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderRepresentative

open Classical in
/-- The initial slice of a cylinder Sobolev class `u`: the spatial `Lp` class of
`x ↦ canonicalRep T (u.1 none) (u.1 (some none)) (0, x)`, the representative reconstructed from
the value `u.1 none` and the weak time derivative `u.1 (some none)`, at time zero.

The guard is never taken for `0 ≤ T`: the production theorem
`AnalysisBase.Sobolev.CylinderTraceTheorem.memLp_canonicalRep_initial_slice` proves the slice is in
`Lp`. It is there only so that this definition needs no proof. -/
noncomputable def initialSlice {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) : SpatialLp d p :=
  if h : MemLp (fun x => canonicalRep T (u.1 none) (u.1 (some none)) (0, x)) p
      (torusMeasure d) then
    h.toLp _
  else 0

end AnalysisBase.Sobolev.CylinderTraceTheorem
