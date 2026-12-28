/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Interval

/-!
# Challenge: Dual representation of `W_0^{1,p}(I)` and `W^{1,p}(I)` on an open interval

Targets for `AnalysisBase.Sobolev.IntervalDual` (Brezis, Section 8.3, Proposition 8.14, pp. 219–220,
and Remark 21, p. 220): continuous linear functionals on `W_0^{1,p}(I)` and `W^{1,p}(I)` are
represented by pairs `(f₀, f₁)` in `L^{p'}(I)`, with the norm identity, the converse, and the
gradient-only representation on a bounded interval.
-/

namespace AnalysisBase.Sobolev

open MeasureTheory Set Filter Topology
open TopologicalSpace (Opens)
open scoped ENNReal

/-- **Proposition 8.14 (Brezis, pp. 219–220)**: for every open set `I ⊆ ℝ` (in particular, any
open interval, bounded or unbounded), `1 ≤ p < ∞`, and every continuous linear functional
`F ∈ W^{-1,p'}(I) = (W_0^{1,p}(I))^*`, there exist `f₀, f₁ ∈ L^{p'}(I)` representing `F` as
`v ↦ ∫_I f₀ v + ∫_I f₁ v'` with `‖F‖ = max ‖f₀‖ ‖f₁‖`. -/
theorem intervalSobolevZero_strongDual_representation {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (F : StrongDual ℝ (intervalSobolevZero I p)) :
    ∃ f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ)),
      (∀ v : intervalSobolevZero I p,
        Integrable (fun x => f₀ x * (v : IntervalJet I p).fst x) (volume.restrict (I : Set ℝ)) ∧
        Integrable (fun x => f₁ x * (v : IntervalJet I p).snd x) (volume.restrict (I : Set ℝ)) ∧
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
      ‖F‖ = max ‖f₀‖ ‖f₁‖ := by
  sorry

/-- Converse direction to **Proposition 8.14 (Brezis, p. 219)**: for any open set `I ⊆ ℝ` and
`1 ≤ p ≤ ∞`, any pair `f₀, f₁ ∈ L^{p'}(I)` defines a unique continuous linear functional on
`W_0^{1,p}(I)` via `v ↦ ∫_I f₀ v + ∫_I f₁ v'`, satisfying `‖F‖ ≤ max ‖f₀‖ ‖f₁‖`. -/
theorem existsUnique_intervalSobolevZero_functional {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ))) :
    (∃! F : StrongDual ℝ (intervalSobolevZero I p),
      ∀ v : intervalSobolevZero I p,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
    ∀ F : StrongDual ℝ (intervalSobolevZero I p),
      (∀ v : intervalSobolevZero I p,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) →
      ‖F‖ ≤ max ‖f₀‖ ‖f₁‖ := by
  sorry

/-- **Proposition 8.14, bounded-interval case (Brezis, p. 220)**: on a bounded open interval
`I = (a, b)` (`a < b`) and for `1 ≤ p < ∞`, one can take `f₀ = 0` in Proposition 8.14; that is,
every `F ∈ (W_0^{1,p}(a, b))^*` is represented as `v ↦ ∫_a^b f₁ v'` for some `f₁ ∈ L^{p'}(a, b)`,
and `‖f₁‖` is the operator norm of `F` with respect to the equivalent gradient norm
`‖v'‖_{L^p(a, b)}` (stated via `IsLeast`). -/
theorem intervalSobolevZero_strongDual_representation_bounded {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (F : StrongDual ℝ (intervalSobolevZero ⟨Set.Ioo a b, isOpen_Ioo⟩ p)) :
    ∃ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (Set.Ioo a b)),
      (∀ v : intervalSobolevZero ⟨Set.Ioo a b, isOpen_Ioo⟩ p,
        Integrable (fun x => f₁ x * (v : IntervalJet ⟨Set.Ioo a b, isOpen_Ioo⟩ p).snd x)
          (volume.restrict (Set.Ioo a b)) ∧
        F v = ∫ x in Set.Ioo a b, f₁ x * (v : IntervalJet ⟨Set.Ioo a b, isOpen_Ioo⟩ p).snd x) ∧
      IsLeast {M : ℝ | 0 ≤ M ∧ ∀ v : intervalSobolevZero ⟨Set.Ioo a b, isOpen_Ioo⟩ p,
        |F v| ≤ M * ‖(v : IntervalJet ⟨Set.Ioo a b, isOpen_Ioo⟩ p).snd‖} ‖f₁‖ := by
  sorry

/-- **Section 8.3, Remark 21 (Brezis, p. 220)**: for every open set `I ⊆ ℝ` (in particular, any
open interval, bounded or unbounded), `1 ≤ p < ∞`, and every continuous linear functional
`F ∈ (W^{1,p}(I))^*`, there exist `f₀, f₁ ∈ L^{p'}(I)` representing `F` as
`v ↦ ∫_I f₀ v + ∫_I f₁ v'` with `‖F‖ = max ‖f₀‖ ‖f₁‖`. -/
theorem intervalSobolevGraph_strongDual_representation {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (F : StrongDual ℝ (intervalSobolevGraph I p)) :
    ∃ f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ)),
      (∀ v : intervalSobolevGraph I p,
        Integrable (fun x => f₀ x * (v : IntervalJet I p).fst x) (volume.restrict (I : Set ℝ)) ∧
        Integrable (fun x => f₁ x * (v : IntervalJet I p).snd x) (volume.restrict (I : Set ℝ)) ∧
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
      ‖F‖ = max ‖f₀‖ ‖f₁‖ := by
  sorry

/-- Converse direction to **Section 8.3, Remark 21 (Brezis, p. 220)**: for any open set `I ⊆ ℝ`
and `1 ≤ p ≤ ∞`, any pair `f₀, f₁ ∈ L^{p'}(I)` defines a unique continuous linear functional on
`W^{1,p}(I)` via `v ↦ ∫_I f₀ v + ∫_I f₁ v'`, satisfying `‖F‖ ≤ max ‖f₀‖ ‖f₁‖`. -/
theorem existsUnique_intervalSobolevGraph_functional {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ))) :
    (∃! F : StrongDual ℝ (intervalSobolevGraph I p),
      ∀ v : intervalSobolevGraph I p,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
    ∀ F : StrongDual ℝ (intervalSobolevGraph I p),
      (∀ v : intervalSobolevGraph I p,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) →
      ‖F‖ ≤ max ‖f₀‖ ‖f₁‖ := by
  sorry

end AnalysisBase.Sobolev
