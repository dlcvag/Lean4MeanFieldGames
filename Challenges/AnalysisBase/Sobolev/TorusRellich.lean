/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Rellich compactness on the torus

A translation estimate, compactness of the value map, and strong and strong–weak subsequence
extraction for the torus Sobolev space `Torus.W1p d p`, with normalized Haar measure. These are
periodic adaptations of Brezis, *Functional Analysis, Sobolev Spaces and PDE*, Theorem 9.16
(pp. 285–286), Proposition 9.1 (p. 264) and Theorem 3.18 (p. 69), and of Evans, *Partial
Differential Equations*, §5.7, Theorem 1 (pp. 286–289). The joint weak-gradient conclusion is
stated only for `1 < p < ∞`, since it fails at `p = 1`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-- Sobolev functions have an explicit Lp modulus under Euclidean torus translations. -/
theorem norm_torusTranslate_value_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) (h : EuclideanSpace ℝ (Fin d)) :
    ‖Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
        (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
        (Torus.value u) - Torus.value u‖ ≤
      (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  sorry

/-- Bounded sets in the torus Sobolev space have relatively compact images in Lp,
including the nonreflexive endpoint p = 1. -/
theorem torus_rellich_compact {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {s : Set (Torus.W1p d p)} (hs : Bornology.IsBounded s) :
    IsCompact (closure (Torus.value '' s)) := by
  sorry

/-- A bounded torus Sobolev sequence has a subsequence converging strongly in Lp.
At p = 1 the limit is only asserted to lie in Lp. -/
theorem torus_rellich_subsequence {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {u : ℕ → Torus.W1p d p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (f : Lp ℝ p (torusMeasure d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Torus.value (u (φ n))) atTop (𝓝 f) := by
  sorry

/-- At reflexive exponents a bounded torus Sobolev sequence has a Sobolev limit,
with strong Lp convergence of values and weak Lp convergence of every gradient coordinate. -/
theorem torus_rellich_subsequence_weak_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → Torus.W1p d p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : Torus.W1p d p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Torus.value (u (φ n))) atTop (𝓝 (Torus.value v)) ∧
      (∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
        Tendsto (fun n => F (Torus.gradient i (u (φ n)))) atTop
          (𝓝 (F (Torus.gradient i v)))) := by
  sorry

/-- Strong convergence of values and weak convergence of all derivatives preserve torus Sobolev
membership. This closure property does not require a reflexive exponent. -/
theorem torus_exists_of_strong_weak_limit {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → Torus.W1p d p} {f : Lp ℝ p (torusMeasure d)}
    {g : Fin d → Lp ℝ p (torusMeasure d)}
    (hf : Tendsto (fun n => Torus.value (u n)) atTop (𝓝 f))
    (hg : ∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
      Tendsto (fun n => F (Torus.gradient i (u n))) atTop (𝓝 (F (g i)))) :
    ∃ v : Torus.W1p d p, Torus.value v = f ∧ ∀ i, Torus.gradient i v = g i := by
  sorry

end AnalysisBase.Sobolev
