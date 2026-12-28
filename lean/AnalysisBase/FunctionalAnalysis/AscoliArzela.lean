/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The Ascoli-Arzela theorem

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Theorem 4.25 (p. 111): if `K` is a compact metric space and `H` is a bounded and equicontinuous
subset of `C(K)`, then the closure of `H` in `C(K)` is compact.

Here `C(K)` is `C(K, ℝ)` with the sup norm, "bounded" means norm bounded and "equicontinuous"
is Brezis's uniform notion (the same `δ` works for all `f ∈ H` and all points). The proof applies
Mathlib's `BoundedContinuousFunction.arzela_ascoli₂` to the closure of `H`, transported along the
isometry `C(K, ℝ) ≃ᵢ (K →ᵇ ℝ)`.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- Brezis, Theorem 4.25 (p. 111), Ascoli-Arzela: let `K` be a compact metric space and `H` a
bounded subset of `C(K, ℝ)` (sup norm) that is equicontinuous, i.e. for every `ε > 0` there is
`δ > 0` with `|f x - f y| < ε` whenever `f ∈ H` and `dist x y < δ`. Then the closure of `H` is
compact. -/
theorem isCompact_closure_of_bounded_equicontinuous {K : Type*} [MetricSpace K] [CompactSpace K]
    (H : Set C(K, ℝ)) (hbd : ∃ M : ℝ, ∀ f ∈ H, ‖f‖ ≤ M)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ H, ∀ x y : K, dist x y < δ → |f x - f y| < ε) :
    IsCompact (closure H) := by
  obtain ⟨M, hM⟩ := hbd
  let e := ContinuousMap.isometryEquivBoundedOfCompact K ℝ
  have hH : Equicontinuous ((↑) : H → K → ℝ) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := heq ε hε
    exact ⟨δ, hδ, fun x y hxy i => by simpa [Real.dist_eq] using h i.1 i.2 x y hxy⟩
  have hcl : Equicontinuous ((fun f : C(K, ℝ) => (f : K → ℝ)) ∘ (↑) : closure H → K → ℝ) :=
    Equicontinuous.closure' (u := fun f : C(K, ℝ) => (f : K → ℝ)) hH
      continuous_coeFun
  have hMcl : ∀ f ∈ closure H, ‖f‖ ≤ M :=
    fun f hf => closure_minimal (fun g hg => hM g hg) (isClosed_le continuous_norm
      continuous_const) hf
  have hA : IsCompact (e '' closure H) := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall _ _) _ ?_ ?_ ?_
    · exact e.isometry.isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_closure
    · rintro g x ⟨f, hf, rfl⟩
      rw [mem_closedBall_zero_iff]
      calc ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
        _ ≤ M := hMcl f hf
    · have := hcl.comp (fun g : e '' closure H => (⟨e.symm g.1, by
        obtain ⟨_, hf, hg⟩ := g.2; rw [← hg]; simpa using hf⟩ : closure H))
      convert this using 1
      ext ⟨g, hg⟩ x
      rfl
  exact e.toHomeomorph.isCompact_image.mp hA

end AnalysisBase.FunctionalAnalysis
