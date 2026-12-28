/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Challenge: locality and the Lipschitz chain rule on the torus

Coordinate weak derivatives vanish on level sets and on preimages of Lebesgue-null sets
for `1 ≤ p ≤ ∞`. Lipschitz scalar composition satisfies the chain rule for `1 ≤ p ≤ ∞`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-- Coordinate weak derivatives vanish almost everywhere on every level set. -/
theorem torus_gradient_eq_zero_on_level_set {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (c : ℝ) (i : Fin d) :
    ∀ᵐ x ∂torusMeasure d, Torus.value u x = c → Torus.gradient i u x = 0 := by
  sorry

/-- Coordinate weak derivatives vanish almost everywhere on preimages of Lebesgue-null sets. -/
theorem torus_gradient_eq_zero_on_null_preimage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {N : Set ℝ} (hN : volume N = 0) (i : Fin d) :
    ∀ᵐ x ∂torusMeasure d, Torus.value u x ∈ N → Torus.gradient i u x = 0 := by
  sorry

/-- Lipschitz scalar composition belongs to the same torus Sobolev space and satisfies
the coordinate chain rule, using the totalized derivative of the scalar function. -/
theorem torus_lipschitz_chain_rule {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∃ v : Torus.W1p d p,
      (Torus.value v =ᵐ[torusMeasure d] fun x => G (Torus.value u x)) ∧
        ∀ i : Fin d,
          Torus.gradient i v =ᵐ[torusMeasure d]
            fun x => deriv G (Torus.value u x) * Torus.gradient i u x := by
  sorry

end AnalysisBase.Sobolev
