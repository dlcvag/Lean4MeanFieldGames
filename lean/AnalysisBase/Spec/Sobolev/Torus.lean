/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Interface.Domains

/-!
# First-order Sobolev space on the normalized torus

The weak-gradient graph uses native `Lp` classes and the product maximum norm. Boundedness
of the tests comes from the proved domain interface. The continuous functionals in
the graph construction are local; completeness and the identification with weak derivatives
are proved in `Sobolev/Torus`.
-/

open MeasureTheory
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.Torus

noncomputable section

/-- Function and coordinate-gradient classes, with the product maximum norm. -/
abbrev Ambient (d : ℕ) (p : ℝ≥0∞) :=
  Lp ℝ p (torusMeasure d) × (Fin d → Lp ℝ p (torusMeasure d))

/-- The graph of the weak gradient is the intersection of the kernels of all weak tests. -/
def weakGradientGraph (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (Ambient d p) :=
  let pairing {ψ : UnitAddTorus (Fin d) → ℝ} (hψ : MemLp ψ ⊤ (torusMeasure d)) :
      Lp ℝ p (torusMeasure d) →L[ℝ] ℝ :=
    let q := ENNReal.conjExponent p
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d) p q).flip
      ((hψ.mono_exponent le_top).toLp ψ)
  ⨅ (i : Fin d) (φ : SmoothPeriodic d),
    ((pairing φ.toTorus_memLp_top).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) +
      (pairing (φ.derivToTorus_memLp_top i)).comp (ContinuousLinearMap.fst ℝ _ _)).ker

/-- The first-order real Sobolev space on the normalized torus.
For `1 ≤ p < ∞` this is W¹,p, with an equivalent maximum graph norm. -/
abbrev W1p (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := weakGradientGraph d p

/-- Forget the weak gradient, as a continuous linear map into the native function space. -/
def value {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (weakGradientGraph d p).subtypeL

/-- Extract a coordinate weak derivative. -/
def gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d) :
    W1p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (weakGradientGraph d p).subtypeL)

end

end AnalysisBase.Sobolev.Torus
