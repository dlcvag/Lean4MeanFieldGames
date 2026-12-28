/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.Reflexive
import AnalysisBase.Lp.Duality

/-!
# Reflexivity, dual separability, and weak sequential compactness of `Lᵖ`

This module proves that on a finite measure space, real `Lᵖ(μ)` for `1 < p < ∞` is reflexive, and
when `μ` is also separable, its strong dual is separable and every bounded sequence in `Lᵖ(μ)` has
a weakly convergent subsequence:

* `AnalysisBase.Lp.reflexive_lp`: reflexivity of `Lp ℝ p μ` on a finite measure space for
  `1 < p < ∞`, proved by two applications of `AnalysisBase.Lp.exists_representer_of_finiteMeasure`.
* `AnalysisBase.Lp.separableSpace_dual_lp`: separability of `StrongDual ℝ (Lp ℝ p μ)` on a
  separable finite measure space for `1 < p < ∞`, combining `Lp.SecondCountableTopology` on the
  conjugate space `Lp ℝ q μ` with surjectivity of the Hölder pairing.
* `AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp`: weak sequential compactness of bounded
  sequences in `Lp ℝ p μ` on a separable finite measure space for `1 < p < ∞`.

Source: `StationaryMFG/Periodic/{LpReflexive,Reflexive,Separability,WeakCompactness}.lean` (Diogo
Gomes, Apache 2.0) and `LpSpaces/LpSpaces/LpReflexive.lean` (Diogo Gomes, Apache 2.0). This file is
modified from it (refactored onto Mathlib). Source commit: `StationaryMFG` commit `e191c98`
(2026-05-10) for the four `Periodic` files, and `LpSpaces` commit `cc3b38a` (2026-04-26) for
`LpReflexive.lean`. See `NOTICE.md`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

private lemma lpPairing_surjective {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p) := by
  intro φ
  obtain ⟨g, -, hφ⟩ := exists_representer_of_finiteMeasure (q := q) hp hp_top φ
  refine ⟨g, ?_⟩
  ext f
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral g f).trans (hφ f).symm

/-- On a finite measure space, `Lᵖ` is reflexive for `1 < p < ∞`. -/
theorem reflexive_lp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p μ)) := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  intro Φ
  let toDual : Lp ℝ q μ →L[ℝ] StrongDual ℝ (Lp ℝ p μ) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p
  obtain ⟨f, -, hf_eq⟩ :=
    exists_representer_of_finiteMeasure (p := q) (q := p) hq hq_top (Φ.comp toDual)
  refine ⟨f, ?_⟩
  ext ψ
  obtain ⟨g, rfl⟩ := lpPairing_surjective (q := q) hp hp_top ψ
  change toDual g f = Φ (toDual g)
  rw [show Φ (toDual g) = (Φ.comp toDual) g from rfl, hf_eq g]
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p g f = ∫ x, f x * g x ∂μ
  rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral g f]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change g x * f x = f x * g x
  ring

/-- On a separable finite measure space, the dual of `Lᵖ` is separable for `1 < p < ∞`. -/
theorem separableSpace_dual_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [IsSeparable μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (Lp ℝ p μ)) := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have : Fact (q ≠ ⊤) := ⟨hq_top⟩
  have : SecondCountableTopology (Lp ℝ q μ) := Lp.SecondCountableTopology
  exact (lpPairing_surjective (q := q) hp hp_top).denseRange.separableSpace
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p).continuous

/-- On a separable finite measure space, for `1 < p < ∞`, every bounded sequence in `Lᵖ` has a
weakly convergent subsequence. -/
theorem exists_subseq_weakly_tendsto_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [IsSeparable μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {u : ℕ → Lp ℝ p μ} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (x : Lp ℝ p μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Lp ℝ p μ)) :=
    separableSpace_dual_lp hp hp_top
  exact AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto (reflexive_lp hp hp_top) hu

end AnalysisBase.Lp
