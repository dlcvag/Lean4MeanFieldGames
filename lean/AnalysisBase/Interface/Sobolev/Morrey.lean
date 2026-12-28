/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey

/-!
# Interior Morrey estimate: interface to TauCeti

Thin interface layer restating TauCeti's local Morrey estimate for `W^{1,p}(Ω)` with
`n < p ≤ ∞`, where `n` is the dimension, in `AnalysisBase.Sobolev`. It complements Morrey's
embedding of `W^{1,p}(E)` for `n < p < ∞` (`AnalysisBase.Sobolev.morreyEmbedding`, in
`AnalysisBase.Interface.Sobolev.WholeSpace`), and covers the endpoint `p = ∞` (L. C. Evans,
*Partial Differential Equations*, 2nd ed., §5.6.2, Theorem 5, p. 283, and the remark after
Theorem 4 there). Nothing is proved here: the declaration restates one TauCeti result, from
`TauCeti/Analysis/Sobolev/W1p/InteriorMorrey.lean` at TauCeti revision
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2`.

## Main declarations

* `AnalysisBase.Sobolev.w1p_exists_dist_preciseRepresentative_le`: the local Morrey inequality
  (upstream `TauCeti.W1p.exists_dist_preciseRepresentative_le`). The precise representative's
  agreement with `u` and its continuity are restated in `AnalysisBase.Interface.Sobolev.Boundary`
  (`w1p_ae_eq_preciseRepresentative`, `w1p_continuousOn_preciseRepresentative`).
-/

open MeasureTheory TopologicalSpace Metric Module
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Local Morrey inequality** for `n < p ≤ ∞` (Evans, §5.6.2, p. 283; upstream
`TauCeti.W1p.exists_dist_preciseRepresentative_le`): with `α = 1 - n / p`,
`|u*(x) - u*(y)| ≤ C ‖∇u‖_{L^p(B(x, 2|x - y|))} |x - y|^α` whenever
`closedBall x (2 |x - y|) ⊆ Ω`, where `u*` is the precise representative and `C` depends only on
`n`, `p` and `μ`. -/
theorem w1p_exists_dist_preciseRepresentative_le (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens E} (u : W1p mu Omega p) {x y : E},
      closedBall x (2 * dist x y) ⊆ (Omega : Set E) →
        dist (TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u) x)
            (TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u) y) ≤
          C * (eLpNorm (TauCeti.W1p.gradient u) p (mu.restrict (ball x (2 * dist x y)))).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ) :=
  TauCeti.W1p.exists_dist_preciseRepresentative_le hp

end AnalysisBase.Sobolev
