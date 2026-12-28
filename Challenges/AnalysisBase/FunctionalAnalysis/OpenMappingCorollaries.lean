/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Corollaries of Banach–Steinhaus and the Open Mapping Theorem

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Chapter 2: Corollaries 2.3, 2.4, 2.5, 2.8, and Theorem 2.12.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Corollary 2.3.** A pointwise limit of continuous linear operators on a real Banach
space is a continuous linear operator, the sequence is uniformly bounded, and the limit norm is
bounded by the `liminf` of the operator norms. -/
theorem exists_continuousLinearMap_of_tendsto_pointwise
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℕ → E →L[ℝ] F) (T₀ : E → F)
    (hT : ∀ x, Filter.Tendsto (fun n => T n x) Filter.atTop (nhds (T₀ x))) :
    Bornology.IsBounded (Set.range T) ∧
      ∃ T' : E →L[ℝ] F, (∀ x, T' x = T₀ x) ∧
        ‖T'‖ ≤ Filter.liminf (fun n => ‖T n‖) Filter.atTop := by
  sorry

/-- **Brezis, Corollaries 2.4 and 2.5.** Characterization of norm-bounded subsets of a real Banach
space `E` and its continuous dual `StrongDual ℝ E` via weak and weak-* boundedness. -/
theorem isBounded_iff_forall_isBounded_image_and_dual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : Set E) (B' : Set (StrongDual ℝ E)) :
    (Bornology.IsBounded B ↔
      ∀ f : StrongDual ℝ E, Bornology.IsBounded (f '' B)) ∧
    (Bornology.IsBounded B' ↔
      ∀ x : E, Bornology.IsBounded ((fun f : StrongDual ℝ E => f x) '' B')) := by
  sorry

/-- **Brezis, Corollary 2.8.** Two comparable complete norms on the same real vector space are
equivalent. -/
theorem comparable_complete_norms_equivalent
    {E : Type*} (n₁ n₂ : NormedAddCommGroup E)
    (hadd : n₁.toAddCommGroup = n₂.toAddCommGroup)
    (hns₁ : @NormedSpace ℝ E _ n₁.toSeminormedAddCommGroup)
    (hns₂ : @NormedSpace ℝ E _ n₂.toSeminormedAddCommGroup)
    (hsmul : hns₁.toSMul = hns₂.toSMul)
    (hc₁ : @CompleteSpace E n₁.toUniformSpace)
    (hc₂ : @CompleteSpace E n₂.toUniformSpace)
    {C : ℝ} (hC : ∀ x : E, n₂.norm x ≤ C * n₁.norm x) :
    ∃ c > 0, ∀ x : E, n₁.norm x ≤ c * n₂.norm x := by
  sorry

/-- **Brezis, Theorem 2.12 and pp. 38–39.** Closed complementation via continuous linear
projections and right inverses of surjective continuous linear operators. -/
theorem closedComplemented_iff_and_hasRightInverse_iff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : Submodule ℝ E) (hG : IsClosed (G : Set E))
    (T : E →L[ℝ] F) (hT : Function.Surjective T) :
    ((∃ L : Submodule ℝ E, IsClosed (L : Set E) ∧ IsCompl G L) ↔
      ∃ P : E →L[ℝ] E, P.comp P = P ∧ LinearMap.range P.toLinearMap = G) ∧
    ((∃ S : F →L[ℝ] E, T.comp S = ContinuousLinearMap.id ℝ F) ↔
      ∃ L : Submodule ℝ E, IsClosed (L : Set E) ∧ IsCompl (LinearMap.ker T.toLinearMap) L) := by
  sorry

end AnalysisBase.FunctionalAnalysis
