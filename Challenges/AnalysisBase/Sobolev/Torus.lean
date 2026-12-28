/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

/-!
# The first-order Sobolev space on the torus

The graph formulation, completeness, reflexivity and separability are periodic analogues of
Brezis, §9.1, definition p. 263 and Proposition 9.1, p. 264. Weak sequential compactness is
Brezis, Theorem 3.18, p. 69, and dual separability uses Corollary 3.27, pp. 73–74. The
weak-derivative identities follow the definition in Evans, §5.2.1, p. 256, transported to
normalized Haar measure. The norm is the maximum of the function and coordinate-derivative
norms, not the textbook sum norm.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.Torus

/-- Membership in the graph is exactly the original, integrable weak-gradient relation. -/
theorem mem_weakGradientGraph_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Ambient d p) :
    u ∈ weakGradientGraph d p ↔ ∀ i, HasWeakDeriv i u.1 (u.2 i) := by
  sorry

/-- The weak-gradient graph is norm closed. -/
theorem weakGradientGraph_closed (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakGradientGraph d p : Set (Ambient d p)) := by
  sorry

/-- The torus Sobolev space is complete. The name is the one Lean generates for the anonymous
instance that proves it. -/
theorem instCompleteSpaceSubtypeAmbientMemSubmoduleRealW1p (d : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : CompleteSpace (W1p d p) := by
  sorry

/-- Sobolev elements satisfy the original test relation. -/
theorem hasWeakDeriv {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) (i : Fin d) :
    HasWeakDeriv i (value u) (gradient i u) := by
  sorry

/-- The function class uniquely determines its Sobolev element. -/
theorem value_injective {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (value : W1p d p → Lp ℝ p (torusMeasure d)) := by
  sorry

/-- The graph norm controls the Lp norm of the function. -/
theorem norm_value_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    ‖value u‖ ≤ ‖u‖ := by
  sorry

/-- The graph norm controls every coordinate derivative. -/
theorem norm_gradient_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) (i : Fin d) :
    ‖gradient i u‖ ≤ ‖u‖ := by
  sorry

/-- The graph norm is exactly the maximum product norm, including the zero-dimensional case. -/
theorem norm_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    ‖u‖ = max ‖value u‖ ‖fun i => gradient i u‖ := by
  sorry

/-- Every periodic weak derivative has zero mean. -/
theorem integral_gradient_eq_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) :
    (∫ x, gradient i u x ∂torusMeasure d) = 0 := by
  sorry

/-- W¹,p on the torus is reflexive for `1 < p < ∞`. -/
theorem reflexive {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p d p)) := by
  sorry

/-- Weak limits of function and gradient classes preserve the weak-gradient relation.
The filter can be any nontrivial filter; no boundedness or reflexivity is needed. -/
theorem hasWeakDeriv_of_weak_limit {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → Ambient d p} {v : Ambient d p}
    (hu : ∀ n i, HasWeakDeriv i (u n).1 ((u n).2 i))
    (hf : ∀ F : StrongDual ℝ (Lp ℝ p (torusMeasure d)),
      Tendsto (fun n => F (u n).1) l (𝓝 (F v.1)))
    (hg : ∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
      Tendsto (fun n => F ((u n).2 i)) l (𝓝 (F (v.2 i)))) :
    ∀ i, HasWeakDeriv i v.1 (v.2 i) := by
  sorry

/-- W¹,p on the torus is separable for every finite exponent, including p = 1. -/
theorem separableSpace {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (W1p d p) := by
  sorry

/-- The strong dual of W¹,p on the torus is separable for 1 < p < ∞. -/
theorem separableSpace_dual {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (W1p d p)) := by
  sorry

/-- Bounded Sobolev sequences have weakly convergent subsequences for 1 < p < ∞. -/
theorem exists_subseq_weakly_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → W1p d p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : W1p d p) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ F : StrongDual ℝ (W1p d p),
        Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  sorry

/-- An integrable native test equation implies the Euclidean-cell weak derivative relation. -/
theorem hasWeakDeriv_of_integral_eq {d : ℕ} {i : Fin d}
    {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d))
    (h : ∀ φ : SmoothPeriodic d,
      (∫ x, g x * φ.toTorus x ∂torusMeasure d) =
        -(∫ x, f x * φ.derivToTorus i x ∂torusMeasure d)) : HasWeakDeriv i f g := by
  sorry

/-- Translation preserves weak derivatives of integrable torus representatives. -/
theorem hasWeakDeriv_translate {d : ℕ} {i : Fin d}
    {f g : UnitAddTorus (Fin d) → ℝ} (h : HasWeakDeriv i f g)
    (a : UnitAddTorus (Fin d)) :
    HasWeakDeriv i (fun x => f (x + a)) (fun x => g (x + a)) := by
  sorry

end AnalysisBase.Sobolev.Torus
