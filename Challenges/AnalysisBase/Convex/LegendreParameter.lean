/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the momentum derivative of a superlinear strictly convex Hamiltonian

Target from `AnalysisBase.Convex.LegendreParameter`, under the pointwise hypotheses of
Assumption 1 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`). The statement is the proved one, with `sorry` for its
proof. The module's statements about `paramLegendre` need that definition in `Spec/` first.
-/

open Filter Topology Set

namespace AnalysisBase.Convex

/-- **Assumption 1 and Remark 2.1**: for a Hamiltonian `H x ·` that is differentiable,
superlinear and has `D_pp H > 0`, the momentum derivative `D_p H x ·` is strictly increasing,
continuous, tends to `±∞` at `±∞`, and is a bijection of `ℝ`. -/
theorem strictMono_continuous_bijective_of_superlinear {H DpH : ℝ → ℝ → ℝ} {x : ℝ}
    (hDpH : ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hsuper : Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ p : ℝ, 0 < deriv (DpH x) p) :
    StrictMono (DpH x) ∧
      Continuous (DpH x) ∧
      Tendsto (DpH x) atTop atTop ∧
      Tendsto (DpH x) atBot atBot ∧
      Function.Bijective (DpH x) := by
  sorry

end AnalysisBase.Convex
