/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.ProjectionInequality
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Hilbert Space Projections and the Symmetric Lax–Milgram Energy Principle

This module proves three results from Chapter 5 of Haim Brezis, *Functional Analysis, Sobolev
Spaces and Partial Differential Equations* (pp. 132–140):

* `AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive` (Proposition 5.1,
  `Hilbert-Uniformly-Convex-Reflexive`): every real Hilbert space is uniformly convex and hence
  reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H)`).
* `AnalysisBase.FunctionalAnalysis.projection_convex_nonexpansive` (Proposition 5.3,
  `Projection-Convex-Nonexpansive`): the metric projection onto a nonempty closed convex subset
  `K ⊆ H` of a real Hilbert space does not increase distances (`‖u₁ - u₂‖ ≤ ‖f₁ - f₂‖`).
* `AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer` (Corollary 5.8,
  `Lax-Milgram-Energy-Minimizer`): for a continuous coercive bilinear form `a` on a real Hilbert
  space `H` and any `φ : StrongDual ℝ H`, there exists a unique `u : H` satisfying
  `∀ v : H, a u v = φ v`; moreover, when `a` is symmetric, `u` is characterized as the unique
  minimizer of the quadratic energy functional `v ↦ (1 / 2 : ℝ) * a v v - φ v`.
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Proposition 5.1** (`Hilbert-Uniformly-Convex-Reflexive`). Every real Hilbert space is
uniformly convex and therefore reflexive. -/
theorem hilbert_uniformConvexSpace_and_reflexive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    UniformConvexSpace H ∧ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
  ⟨inferInstance, reflexive_of_uniformConvexSpace⟩

/-- **Brezis, Proposition 5.3** (`Projection-Convex-Nonexpansive`). Let `K ⊆ H` be a nonempty
closed convex subset of a real Hilbert space `H`. If `u₁, u₂ ∈ K` are the metric projections of
`f₁, f₂ ∈ H` onto `K` (characterized by minimizing the distance to `K`), then
`‖u₁ - u₂‖ ≤ ‖f₁ - f₂‖`. -/
theorem projection_convex_nonexpansive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (_hKne : K.Nonempty) (_hKc : IsClosed K) (hK : Convex ℝ K)
    {f₁ f₂ u₁ u₂ : H} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (hmin₁ : ‖f₁ - u₁‖ = ⨅ w : K, ‖f₁ - w‖)
    (hmin₂ : ‖f₂ - u₂‖ = ⨅ w : K, ‖f₂ - w‖) :
    ‖u₁ - u₂‖ ≤ ‖f₁ - f₂‖ := by
  have h1 : ⟪f₁ - u₁, u₂ - u₁⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK hu₁).mp hmin₁ u₂ hu₂
  have h2 : ⟪f₂ - u₂, u₁ - u₂⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK hu₂).mp hmin₂ u₁ hu₁
  exact norm_sub_le_of_inner_sub_add_nonpos (add_nonpos h1 h2)

/-- **Brezis, Corollary 5.8** (`Lax-Milgram-Energy-Minimizer`). Let `a` be a continuous coercive
symmetric bilinear form on a real Hilbert space `H`, and let `φ : StrongDual ℝ H`. Then there
exists a unique `u : H` such that `∀ v : H, a u v = φ v`, and an element `u : H` satisfies this
equation if and only if it minimizes the quadratic energy `v ↦ (1 / 2 : ℝ) * a v v - φ v` on `H`. -/
theorem lax_milgram_energy_minimizer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a) (hsym : ∀ u v : H, a u v = a v u)
    (φ : StrongDual ℝ H) :
    (∃! u : H, ∀ v : H, a u v = φ v) ∧
      ∀ u : H,
        (∀ v : H, a u v = φ v) ↔
          ∀ v : H, (1 / 2 : ℝ) * a u u - φ u ≤ (1 / 2 : ℝ) * a v v - φ v := by
  let f : H := (InnerProductSpace.toDual ℝ H).symm φ
  have hf : ∀ v : H, ⟪f, v⟫ = φ v := fun v => InnerProductSpace.toDual_symm_apply
  let e : H ≃L[ℝ] H := ha.continuousLinearEquivOfBilin
  let u₀ : H := e.symm f
  have hu₀_sol : ∀ v : H, a u₀ v = φ v := by
    intro v
    calc
      a u₀ v = ⟪e u₀, v⟫ := (ha.continuousLinearEquivOfBilin_apply u₀ v).symm
      _ = ⟪f, v⟫ := by simp [u₀]
      _ = φ v := hf v
  have hu₀_unique : ∀ u : H, (∀ v : H, a u v = φ v) → u = u₀ := by
    intro u hu
    have h_eq : f = e u :=
      ha.unique_continuousLinearEquivOfBilin fun w => by rw [hf w, hu w]
    exact e.injective (by simp [u₀, ← h_eq])
  have h_energy_diff : ∀ v : H,
      ((1 / 2 : ℝ) * a v v - φ v) - ((1 / 2 : ℝ) * a u₀ u₀ - φ u₀) =
        (1 / 2 : ℝ) * a (v - u₀) (v - u₀) := by
    intro v
    have h_sym_vu₀ : a v u₀ = a u₀ v := hsym v u₀
    have h_bilin :
        a v v - a u₀ u₀ - a (v - u₀) (v - u₀) = 2 * a u₀ (v - u₀) := by
      simp only [map_sub, sub_apply, h_sym_vu₀]
      ring
    have h_phi : φ v - φ u₀ = a u₀ (v - u₀) := by
      rw [← map_sub, hu₀_sol (v - u₀)]
    linarith
  obtain ⟨C, hC_pos, hC_coer⟩ := ha
  refine ⟨⟨u₀, hu₀_sol, hu₀_unique⟩, fun u => ⟨fun hu v => ?_, fun hmin => ?_⟩⟩
  · have hu_eq : u = u₀ := hu₀_unique u hu
    subst hu_eq
    have h_diff := h_energy_diff v
    have h_nonneg : 0 ≤ a (v - u₀) (v - u₀) :=
      le_trans (by positivity) (hC_coer (v - u₀))
    linarith
  · have hu_eq : u = u₀ := by
      have h_le : (1 / 2 : ℝ) * a u u - φ u ≤ (1 / 2 : ℝ) * a u₀ u₀ - φ u₀ := hmin u₀
      have h_diff := h_energy_diff u
      have h_a_le : a (u - u₀) (u - u₀) ≤ 0 := by linarith
      have h_coer : C * ‖u - u₀‖ * ‖u - u₀‖ ≤ a (u - u₀) (u - u₀) := hC_coer (u - u₀)
      have h_norm_nonneg : 0 ≤ C * ‖u - u₀‖ * ‖u - u₀‖ := by positivity
      have h_eq_zero : C * (‖u - u₀‖ * ‖u - u₀‖) = 0 := by linarith
      rcases mul_eq_zero.mp h_eq_zero with hC_z | h_norm_z
      · linarith
      · exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp h_norm_z))
    subst hu_eq
    exact hu₀_sol

end AnalysisBase.FunctionalAnalysis
