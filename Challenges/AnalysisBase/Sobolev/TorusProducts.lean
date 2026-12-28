/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Challenge: products and maxima in torus Sobolev spaces

Smooth multipliers, products of essentially bounded Sobolev elements, and maxima on the
normalized torus, for `1 ≤ p ≤ ∞`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open AnalysisBase.Domains AnalysisBase.Sobolev

namespace AnalysisBase.Sobolev

/-- Smooth periodic multiplication preserves the torus Sobolev space and obeys Leibniz's rule. -/
theorem torus_sobolev_smooth_multiplier {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (φ : SmoothPeriodic d) :
    ∃ w : Torus.W1p d p,
      (Torus.value w =ᵐ[torusMeasure d] fun x => φ.toTorus x * Torus.value u x) ∧
        ∀ i : Fin d,
          Torus.gradient i w =ᵐ[torusMeasure d]
            fun x => φ.toTorus x * Torus.gradient i u x +
              Torus.value u x * φ.derivToTorus i x := by
  sorry

/-- The product of two essentially bounded torus Sobolev elements is Sobolev and bounded. -/
theorem torus_sobolev_bounded_product {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p)
    (hu : MemLp (Torus.value u) ⊤ (torusMeasure d))
    (hv : MemLp (Torus.value v) ⊤ (torusMeasure d)) :
    ∃ w : Torus.W1p d p,
      MemLp (Torus.value w) ⊤ (torusMeasure d) ∧
        (Torus.value w =ᵐ[torusMeasure d] fun x => Torus.value u x * Torus.value v x) ∧
          ∀ i : Fin d,
            Torus.gradient i w =ᵐ[torusMeasure d]
              fun x => Torus.value u x * Torus.gradient i v x +
                Torus.value v x * Torus.gradient i u x := by
  sorry

/-- The maximum has the weak derivative of the larger input, choosing the first at ties. -/
theorem torus_sobolev_max {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Torus.W1p d p) :
    ∃ w : Torus.W1p d p,
      (Torus.value w =ᵐ[torusMeasure d] fun x => max (Torus.value u x) (Torus.value v x)) ∧
        ∀ i : Fin d,
          Torus.gradient i w =ᵐ[torusMeasure d]
            fun x => if Torus.value v x ≤ Torus.value u x then
              Torus.gradient i u x else Torus.gradient i v x := by
  sorry

end AnalysisBase.Sobolev
