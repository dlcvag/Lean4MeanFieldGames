/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.RectangleZero
import AnalysisBase.Lp.Reflexive
import AnalysisBase.FunctionalAnalysis.Reflexive

/-!
# Completeness, reflexivity, and separability of `W^{1,q}_0` on an open rectangle

This module proves that the zero-boundary Sobolev space `RectW1p0` on a non-degenerate open
rectangle `Ω = Ioo a b ×ˢ Ioo c d ⊆ ℝ × ℝ` (`a < b`, `c < d`) is:

* a real Banach space (`CompleteSpace`) for every `1 ≤ q ≤ ∞`;
* reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ...)`) for every
  `1 < q < ∞`, matching the hypothesis of `AnalysisBase.Monotone.exists_strong_vi`;
* separable (`TopologicalSpace.SeparableSpace`) for every `1 ≤ q < ∞`, with separable strong dual
  and weak sequential compactness of bounded sequences for every `1 < q < ∞`.

These properties supply the reflexive Banach-space hypotheses for Corollary 3.17
(`approx_existence`, lines 1185–1193) of Almadeh, Bakaryan, Gomes, and Üçer,
*Ranking Mean-Field Planning Games* (`almadehRankingMeanFieldPlanning2026`,
`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisBase.Sobolev

noncomputable section

/-- The zero-boundary Sobolev submodule `rectW1p0Submodule hab hcd q` is closed in
`L^q(Ω) × L^q(Ω) × L^q(Ω)` (`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`,
lines 988–998). -/
theorem rectW1p0Submodule_isClosed {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] :
    IsClosed (rectW1p0Submodule hab hcd q : Set (RectJet a b c d q)) :=
  Submodule.isClosed_topologicalClosure _

/-- **Completeness of `W^{1,q}_0(Ω)`** (`almadehRankingMeanFieldPlanning2026`, Corollary 3.17,
`approx_existence`, lines 1185–1193). For every `1 ≤ q ≤ ∞`, `RectW1p0 hab hcd q` is a real Banach
space with the inherited product norm. -/
instance RectW1p0.instCompleteSpace {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] :
    CompleteSpace (RectW1p0 hab hcd q) :=
  (rectW1p0Submodule_isClosed hab hcd q).completeSpace_coe

/-- **Reflexivity of `W^{1,q}_0(Ω)`** (`almadehRankingMeanFieldPlanning2026`, Corollary 3.17,
`approx_existence`, lines 1185–1193). For every `1 < q < ∞`, `RectW1p0 hab hcd q` is reflexive,
stated as surjectivity of `NormedSpace.inclusionInDoubleDual ℝ (RectW1p0 hab hcd q)` for direct
application to `AnalysisBase.Monotone.exists_strong_vi`. -/
theorem RectW1p0.reflexive {a b c d : ℝ} (hab : a < b) (hcd : c < d) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (RectW1p0 hab hcd q)) := by
  have hLp : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (RectLp a b c d q)) :=
    AnalysisBase.Lp.reflexive_lp hq hq_top
  have hJet : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (RectJet a b c d q)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_prod hLp
      (AnalysisBase.FunctionalAnalysis.reflexive_prod hLp hLp)
  exact AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed hJet
    (rectW1p0Submodule hab hcd q) (rectW1p0Submodule_isClosed hab hcd q)

/-- **Separability of `W^{1,q}_0(Ω)`** (`almadehRankingMeanFieldPlanning2026`, Section 3.2,
`admissible_sets`, lines 988–998). For every `1 ≤ q < ∞`, `RectW1p0 hab hcd q` is separable. -/
theorem RectW1p0.separableSpace {a b c d : ℝ} (hab : a < b) (hcd : c < d) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq_top : q ≠ ⊤) :
    TopologicalSpace.SeparableSpace (RectW1p0 hab hcd q) := by
  have : Fact (q ≠ ⊤) := ⟨hq_top⟩
  have : SecondCountableTopology (RectLp a b c d q) := Lp.SecondCountableTopology
  infer_instance

private theorem separable_dual_prod {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ X)]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ Y)] :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (X × Y)) := by
  let L : StrongDual ℝ X × StrongDual ℝ Y →L[ℝ] StrongDual ℝ (X × Y) :=
    ((ContinuousLinearMap.fst ℝ X Y).precomp ℝ).comp
        (ContinuousLinearMap.fst ℝ (StrongDual ℝ X) (StrongDual ℝ Y)) +
      ((ContinuousLinearMap.snd ℝ X Y).precomp ℝ).comp
        (ContinuousLinearMap.snd ℝ (StrongDual ℝ X) (StrongDual ℝ Y))
  have hL : Function.Surjective L := by
    intro f
    refine ⟨(f.comp (ContinuousLinearMap.inl ℝ X Y), f.comp (ContinuousLinearMap.inr ℝ X Y)), ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    simpa [L] using ContinuousLinearMap.comp_inl_add_comp_inr f v
  exact hL.denseRange.separableSpace L.continuous

private theorem separable_dual_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)]
    (S : Submodule ℝ E) : TopologicalSpace.SeparableSpace (StrongDual ℝ S) := by
  let R : StrongDual ℝ E →L[ℝ] StrongDual ℝ S := S.subtypeL.precomp ℝ
  have hR : Function.Surjective R := by
    intro g
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq S g
    exact ⟨f, ContinuousLinearMap.ext hf⟩
  exact hR.denseRange.separableSpace R.continuous

/-- **Separability of the strong dual of `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`, lines 988–998). For every
`1 < q < ∞`, `StrongDual ℝ (RectW1p0 hab hcd q)` is separable. -/
theorem RectW1p0.separableSpace_dual {a b c d : ℝ} (hab : a < b) (hcd : c < d) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (RectW1p0 hab hcd q)) := by
  let : TopologicalSpace.SeparableSpace (StrongDual ℝ (RectLp a b c d q)) :=
    AnalysisBase.Lp.separableSpace_dual_lp hq hq_top
  let : TopologicalSpace.SeparableSpace (StrongDual ℝ (RectLp a b c d q × RectLp a b c d q)) :=
    separable_dual_prod
  let : TopologicalSpace.SeparableSpace (StrongDual ℝ (RectJet a b c d q)) :=
    separable_dual_prod
  exact separable_dual_submodule (rectW1p0Submodule hab hcd q)

/-- **Weak sequential compactness in `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Corollary 3.17, `approx_existence`, lines 1185–1193). For
every `1 < q < ∞`, every bounded sequence in `RectW1p0 hab hcd q` has a weakly convergent
subsequence. -/
theorem RectW1p0.exists_subseq_weakly_tendsto {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤)
    {u : ℕ → RectW1p0 hab hcd q} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (x : RectW1p0 hab hcd q) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ (RectW1p0 hab hcd q), Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) :=
  @AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto
    (RectW1p0 hab hcd q) _ _
    (RectW1p0.reflexive hab hcd hq hq_top)
    (RectW1p0.separableSpace_dual hab hcd hq hq_top) u hu

end
end AnalysisBase.Sobolev
