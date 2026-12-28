/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Reflexivity, Sesquilinear Lax–Milgram, and Isomorphism to `L²(0, 1)`

Independent challenge statements for `AnalysisBase.FunctionalAnalysis.SeparableHilbert`.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Friedman, Corollary 6.2.6** (printed p. 207): every Hilbert space over `𝕜` (`ℝ` or `ℂ`) is
reflexive, weakly sequentially complete, and has the property that a subset is weakly sequentially
compact if and only if it is bounded and weakly sequentially closed. -/
theorem hilbert_reflexive_and_weakly_seqCompact_iff
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H) ∧
      (∀ u : ℕ → H, (∀ f : StrongDual 𝕜 H, CauchySeq (fun n => f (u n))) →
        ∃ x : H, ∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) ∧
      ∀ K : Set H,
        (∀ u : ℕ → H, (∀ n, u n ∈ K) →
          ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x))) ↔
          Bornology.IsBounded K ∧
            ∀ (u : ℕ → H) (x : H), (∀ n, u n ∈ K) →
              (∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) → x ∈ K := by
  sorry

/-- **Friedman, Theorem 6.2.7** (printed pp. 207–208, Lax–Milgram theorem): for a continuous
sesquilinear form `B : H →L[𝕜] H →L⋆[𝕜] 𝕜` with modulus coercivity `c * ‖x‖ ^ 2 ≤ ‖B x x‖`
(`c > 0`), every `f ∈ H*` is uniquely represented as `f x = B x z`. -/
theorem existsUnique_sesquilinear_lax_milgram
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (B : H →L[𝕜] H →L⋆[𝕜] 𝕜) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ ‖B x x‖) (f : StrongDual 𝕜 H) :
    ∃! z : H, ∀ x : H, f x = B x z := by
  sorry

/-- **Friedman, Corollary 6.4.9** (printed p. 216): every infinite-dimensional separable Hilbert
space over `𝕜` (`ℝ` or `ℂ`) is isometrically isomorphic to `L²((0, 1); 𝕜)`. -/
theorem nonempty_linearIsometryEquiv_L2_Ioo
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional 𝕜 H) :
    Nonempty
      (H ≃ₗᵢ[𝕜] MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  sorry

end AnalysisBase.FunctionalAnalysis
