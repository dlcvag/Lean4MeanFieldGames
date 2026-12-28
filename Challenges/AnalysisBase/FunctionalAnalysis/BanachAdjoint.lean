/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.UnboundedAdjoint

/-!
# Challenge: The Banach-space adjoint of a densely defined operator

Targets for `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint` and
`AnalysisBase.FunctionalAnalysis.UnboundedAdjointReflexive` that use `banachAdjoint`: the graph of
`A*` as an annihilator, closedness of `A*`, and density of `D(A*)` and the identity `A** = A` on
reflexive spaces (Brezis, §2.6, Proposition 2.17 and Theorem 3.24).
-/

namespace AnalysisBase.FunctionalAnalysis

open Function Set

/-- **Brezis, Section 2.6, Pointwise graph orthogonality relation (printed p. 45).** Let
`A : E →ₗ.[ℝ] F` have dense domain in `E`. A pair `(v, f) ∈ F* × E*` lies in the graph of
`banachAdjoint A` if and only if `-f u + v (A u) = 0` for all `u ∈ D(A)`. -/
theorem mem_banachAdjoint_graph_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) (v : StrongDual ℝ F) (f : StrongDual ℝ E) :
    (v, f) ∈ (banachAdjoint A).graph ↔ ∀ u : A.domain, -f (u : E) + v (A u) = 0 := by
  sorry

/-- **Brezis, Section 2.6, Graph annihilator identity `I[G(A*)] = G(A)^⊥` (printed p. 45).** Let
`A : E →ₗ.[ℝ] F` have dense domain in `E`. Under the linear isomorphism
`F* × E* ≃ₗ[ℝ] E* × F* ≃ₗ[ℝ] (E × F)*` sending `(v, f)` to `(-f).coprod v` (i.e.
`(u, y) ↦ -f u + v y`, representing Brezis's `I([v, f]) = [-f, v]` under the canonical
identification `E* × F* ≃ (E × F)*`), the image of the graph `G(A*)` equals the annihilator
`G(A)^⊥` of `G(A)` in `StrongDual ℝ (E × F)`.

Brezis identifies `(E × F)*` implicitly with `E* × F*`; in Lean these are distinct types related by
`ContinuousLinearMap.coprodEquiv`, and `I` is `LinearEquiv.skewSwap`. Completeness of `E` and `F`
is not needed. -/
theorem banachAdjoint_graph_skewSwap_eq_orthogonalBilin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA : Dense (A.domain : Set E)) :
    (banachAdjoint A).graph.map
        (((LinearEquiv.skewSwap ℝ (StrongDual ℝ F) (StrongDual ℝ E)).trans
          ContinuousLinearMap.coprodEquiv).toLinearMap) =
      A.graph.orthogonalBilin (topDualPairing ℝ (E × F)).flip := by
  sorry

/-- **Brezis, Proposition 2.17 (printed p. 45).** If `A : E →ₗ.[ℝ] F` is densely defined, then its
Banach-space adjoint `banachAdjoint A` is a closed operator (`G(A*)` is closed in `F* × E*`).

Brezis states Proposition 2.17 for Banach spaces `E` and `F`; neither `banachAdjoint` nor its
closedness uses completeness of `E` or `F`. -/
theorem banachAdjoint_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) :
    (banachAdjoint A).IsClosed := by
  sorry

/-- **Brezis, Section 2.6, Remark 15 (printed p. 44) and Theorem 3.24, Part 1 (printed p. 72).**
Let `A : E →ₗ.[ℝ] F` be a densely defined closed linear operator between real normed spaces such
that the codomain `F` is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)`).
Then `(banachAdjoint A).domain` is norm-dense in `StrongDual ℝ F`.

Note that Part 1 of Theorem 3.24 uses reflexivity of `F` alone (matching Remark 15, p. 44), and
does not require reflexivity of `E` or explicit `CompleteSpace` instances. -/
theorem banachAdjoint_domain_dense_of_reflexive {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Dense ((banachAdjoint A).domain : Set (StrongDual ℝ F)) := by
  sorry

/-- **Brezis, Theorem 3.24, Part 2 graph form (printed p. 72).** If `E` and `F` are reflexive real
normed spaces and `A : E →ₗ.[ℝ] F` is densely defined and closed, then the graph of the double
Banach adjoint `banachAdjoint (banachAdjoint A)` is the image of `A.graph` under the product of the
canonical bidual embeddings `J_E × J_F`. -/
theorem banachAdjoint_bidual_graph_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    (banachAdjoint (banachAdjoint A)).graph =
      A.graph.map
        (((NormedSpace.inclusionInDoubleDual ℝ E).prodMap
          (NormedSpace.inclusionInDoubleDual ℝ F)).toLinearMap) := by
  sorry

/-- **Brezis, Theorem 3.24 (printed p. 72).** Let `E` and `F` be reflexive real Banach spaces and
let `A : E →ₗ.[ℝ] F` be a densely defined closed linear operator. Then:
1. `(banachAdjoint A).domain` is norm-dense in `StrongDual ℝ F` (so the bidual adjoint
   `banachAdjoint (banachAdjoint A)` is well-defined via extension by continuity),
2. for every `u : E`, `u ∈ A.domain` if and only if
   `NormedSpace.inclusionInDoubleDual ℝ E u ∈ (banachAdjoint (banachAdjoint A)).domain`, and
3. for every `u : A.domain` and `u'' : (banachAdjoint (banachAdjoint A)).domain` representing
   `NormedSpace.inclusionInDoubleDual ℝ E u`, we have
   `banachAdjoint (banachAdjoint A) u'' = NormedSpace.inclusionInDoubleDual ℝ F (A u)`.

Brezis states "viewed as an unbounded operator from `E` into `F`, we have `A** = A`"; because
`StrongDual ℝ (StrongDual ℝ E)` and `E` are distinct types in Lean, this equality of unbounded
operators is expressed explicitly through the canonical bidual isometries
`NormedSpace.inclusionInDoubleDual ℝ E` and `NormedSpace.inclusionInDoubleDual ℝ F`. -/
theorem banachAdjoint_bidual_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Dense ((banachAdjoint A).domain : Set (StrongDual ℝ F)) ∧
    (∀ u : E,
      u ∈ A.domain ↔
        NormedSpace.inclusionInDoubleDual ℝ E u ∈ (banachAdjoint (banachAdjoint A)).domain) ∧
    (∀ (u : A.domain) (u'' : (banachAdjoint (banachAdjoint A)).domain),
      (u'' : StrongDual ℝ (StrongDual ℝ E)) = NormedSpace.inclusionInDoubleDual ℝ E (u : E) →
        banachAdjoint (banachAdjoint A) u'' = NormedSpace.inclusionInDoubleDual ℝ F (A u)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
