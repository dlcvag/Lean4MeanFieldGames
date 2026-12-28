/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

/-!
# The chain rule and positive parts in torus Sobolev spaces

These are periodic analogues of Evans–Gariepy (revised edition, 2015), §4.2.2,
Theorem 4.4(ii)–(iv), p. 153, with proofs pp. 154–155, extended to `1 ≤ p ≤ ∞` on the
finite-measure torus. The chain rule assumes a smooth function with bounded derivative and, as in
the finite-measure remark there, no condition at zero. Compare Brezis, Proposition 9.5, p. 270.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Torus

namespace AnalysisBase.Sobolev.TorusLattice

/-- The weak chain rule for every smooth scalar function with globally bounded derivative.
No condition at zero is needed on the finite-measure torus. -/
theorem hasWeakDeriv_comp_smooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    HasWeakDeriv i (fun x => F (value u x))
      (fun x => deriv F (value u x) * Torus.gradient i u x) := by
  sorry

/-- Positive parts have the standard weak derivative, with zero on the nonpositive set. -/
theorem hasWeakDeriv_posPart {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) :
    HasWeakDeriv i (fun x => max (value u x) 0)
      (fun x => if 0 < value u x then Torus.gradient i u x else 0) := by
  sorry

/-- Coordinate weak derivatives vanish almost everywhere on the zero level set. -/
theorem gradient_eq_zero_on_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) :
    ∀ᵐ x ∂torusMeasure d, value u x = 0 → Torus.gradient i u x = 0 := by
  sorry

end AnalysisBase.Sobolev.TorusLattice
