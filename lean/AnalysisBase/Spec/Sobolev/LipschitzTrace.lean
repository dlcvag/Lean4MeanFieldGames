/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# Surface measure and boundary traces: definitions

The definitions used to state the trace theorem on bounded Lipschitz domains, kept here so that
statements and challenges can use them.

* `surfaceHausdorff n`: the `n`-dimensional Hausdorff measure on `ℝ^(n+1)` with the normalization
  of Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed., §2.1,
  Definition 2.1: `H^n = (ω_n / 2^n) μH[n]`, where `ω_n` is the volume of the unit ball of `ℝ^n` and
  `μH[n]` is Mathlib's `MeasureTheory.Measure.hausdorffMeasure`, built from the gauge `diam^n`.
* `boundaryMeasure Ω`: the surface measure `H^n ⌞ ∂Ω` of `Ω ⊆ ℝ^(n+1)`, with `∂Ω = frontier Ω`.
* `IsBoundaryTrace Ω p T`: `T : W^{1,p}(Ω) → Lᵖ(∂Ω)` is a trace operator, that is, `T u = u` on
  `∂Ω` whenever `u` agrees almost everywhere in `Ω` with a function continuous on `closure Ω`
  (Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1(i); Evans and Gariepy, §4.3,
  Theorem 4.6(i)). A continuous linear operator with this property is unique, since such `u` are
  dense in `W^{1,p}(Ω)` for bounded Lipschitz `Ω` and `p < ∞`; the boundedness of Evans's
  Theorem 1(ii) is the continuity of `T`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

/-- The `n`-dimensional Hausdorff measure on `ℝ^(n+1)` normalized as in Evans and Gariepy:
`(ω_n / 2^n) μH[n]`, with `ω_n` the volume of the unit ball of `ℝ^n`. -/
noncomputable def surfaceHausdorff (n : ℕ) : Measure (Ambient (n + 1)) :=
  (volume (Metric.ball (0 : Ambient n) 1) / 2 ^ n) • μH[(n : ℝ)]

/-- The surface measure `H^n ⌞ ∂Ω` on the frontier of `Ω ⊆ ℝ^(n+1)`. -/
noncomputable def boundaryMeasure {n : ℕ} (Ω : Set (Ambient (n + 1))) :
    Measure (Ambient (n + 1)) :=
  (surfaceHausdorff n).restrict (frontier Ω)

/-- `T : W^{1,p}(Ω) →L Lᵖ(∂Ω)` is a boundary trace operator: `T u = u` almost everywhere on `∂Ω`
for every `u ∈ W^{1,p}(Ω)` that agrees almost everywhere in `Ω` with a function continuous on
`closure Ω` (Evans, §5.5, Theorem 1(i)). -/
def IsBoundaryTrace {n : ℕ} (Ω : Opens (Ambient (n + 1))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))) : Prop :=
  ∀ (u : W1p volume Ω p) (f : Ambient (n + 1) → ℝ),
    ContinuousOn f (closure (Ω : Set (Ambient (n + 1)))) →
    (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f →
    (T u : Ambient (n + 1) → ℝ) =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] f

end AnalysisBase.Sobolev
