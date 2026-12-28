/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Torus

/-!
# The embedding of `W^{1,p}(𝕋ᵈ)` into `W^{1,1}(𝕋ᵈ)`

The torus has finite measure, so for `1 ≤ p ≤ ∞` the value and every weak derivative of an element
of `W^{1,p}(𝕋ᵈ)` are integrable.  `Torus.toW11` is the resulting element of `W^{1,1}(𝕋ᵈ)`, with
the same value and gradient almost everywhere.
-/

open MeasureTheory
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.Torus

noncomputable section

/-- The same weak-gradient graph, viewed at exponent one: the finite torus measure gives
`W^{1,p}(𝕋ᵈ) ⊆ W^{1,1}(𝕋ᵈ)`. -/
def toW11 {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) : W1p d 1 :=
  ofWeakGradient (value u) (fun i => gradient i u)
    ((Lp.memLp (value u)).mono_exponent (Fact.out : 1 ≤ p))
    (fun i => (Lp.memLp (gradient i u)).mono_exponent (Fact.out : 1 ≤ p))
    (hasWeakDeriv u)

/-- Passing to exponent one preserves the value almost everywhere. -/
theorem value_toW11 {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    value (toW11 u) =ᵐ[torusMeasure d] value u :=
  MemLp.coeFn_toLp ((Lp.memLp (value u)).mono_exponent (Fact.out : 1 ≤ p))

/-- Passing to exponent one preserves every coordinate weak derivative almost everywhere. -/
theorem gradient_toW11 {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) (i : Fin d) :
    gradient i (toW11 u) =ᵐ[torusMeasure d] gradient i u :=
  MemLp.coeFn_toLp ((Lp.memLp (gradient i u)).mono_exponent (Fact.out : 1 ≤ p))

end

end AnalysisBase.Sobolev.Torus
