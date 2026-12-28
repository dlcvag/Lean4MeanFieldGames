/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.ForwardStep
import AnalysisBase.FunctionalAnalysis.ProjectionInequality

/-!
# Stampacchia's Theorem

This module proves Stampacchia's theorem (`AnalysisBase.Monotone.existsUnique_stampacchia`): for a
continuous coercive bilinear form `a : H →L[ℝ] H →L[ℝ] ℝ` on a complete real inner product space
`H`, a nonempty closed convex subset `K ⊆ H`, and a continuous linear functional
`φ : StrongDual ℝ H`, there exists a unique `u ∈ K` such that
`∀ v ∈ K, φ (v - u) ≤ a u (v - u)`.

## Main results

* `AnalysisBase.Monotone.existsUnique_stampacchia`: existence and uniqueness of solutions to the
  Stampacchia variational inequality on a closed convex subset of a real Hilbert space.
-/

open Filter Topology Set
open scoped RealInnerProductSpace NNReal

namespace AnalysisBase.Monotone

/-- Orthogonal projection of a point `w : H` onto a nonempty closed convex subset `K ⊆ H`. -/
private noncomputable def projK {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hK : Convex ℝ K) (hKc : IsClosed K) (hKne : K.Nonempty)
    (w : H) : K :=
  ⟨(exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hK w).choose,
    (exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hK w).choose_spec.1⟩

/-- Variational characterization of the orthogonal projection onto `K`. -/
private theorem inner_projK_le_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hK : Convex ℝ K) (hKc : IsClosed K) (hKne : K.Nonempty)
    (w : H) {v : H} (hv : v ∈ K) :
    ⟪w - (projK hK hKc hKne w : H), v - (projK hK hKc hKne w : H)⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hK (projK hK hKc hKne w).2).mp
    (exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hK w).choose_spec.2 v hv

/-- The orthogonal projection onto a nonempty closed convex subset `K` is non-expansive. -/
private theorem norm_projK_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hK : Convex ℝ K) (hKc : IsClosed K) (hKne : K.Nonempty)
    (w₁ w₂ : H) :
    ‖(projK hK hKc hKne w₁ : H) - (projK hK hKc hKne w₂ : H)‖ ≤ ‖w₁ - w₂‖ := by
  exact AnalysisBase.FunctionalAnalysis.norm_sub_le_of_inner_sub_add_nonpos
    (add_nonpos (inner_projK_le_zero hK hKc hKne w₁ (projK hK hKc hKne w₂).2)
      (inner_projK_le_zero hK hKc hKne w₂ (projK hK hKc hKne w₁).2))

/-- **Stampacchia.** For a continuous coercive bilinear form on a Hilbert space and a nonempty
closed convex set `K`, the variational inequality `a(u, v - u) ≥ φ(v - u)` for all `v ∈ K` has
exactly one solution `u ∈ K`. -/
theorem existsUnique_stampacchia {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a) {K : Set H} (hK : Convex ℝ K)
    (hKc : IsClosed K) (hKne : K.Nonempty) (φ : StrongDual ℝ H) :
    ∃! u, u ∈ K ∧ ∀ v ∈ K, φ (v - u) ≤ a u (v - u) := by
  obtain ⟨C, hC_pos, hC_coercive⟩ := ha
  let toDual := InnerProductSpace.toDual ℝ H
  let A : H → H := fun u => toDual.symm (a u)
  let f : H := toDual.symm φ
  have hA_inner : ∀ u w : H, ⟪A u, w⟫ = a u w := fun u w =>
    InnerProductSpace.toDual_symm_apply
  have hf_inner : ∀ w : H, ⟪f, w⟫ = φ w := fun w =>
    InnerProductSpace.toDual_symm_apply
  have hA_sub : ∀ u₁ u₂ : H, A u₁ - A u₂ = A (u₁ - u₂) := fun u₁ u₂ => by
    simp only [A, ← map_sub]
  have hA_norm : ∀ d : H, ‖A d‖ ≤ ‖a‖ * ‖d‖ := fun d => by
    simp only [A, LinearIsometryEquiv.norm_map]
    exact a.le_opNorm d
  let ρ : ℝ := C / (‖a‖ ^ 2 + C ^ 2)
  have hρ_pos : 0 < ρ := div_pos hC_pos (by positivity)
  let k : ℝ≥0 := ⟨Real.sqrt (‖a‖ ^ 2 / (‖a‖ ^ 2 + C ^ 2)), Real.sqrt_nonneg _⟩
  have hk_lt_one_nnreal : k < 1 := sqrt_div_lt_one hC_pos
  let T : K → K := fun u => projK hK hKc hKne ((u : H) - ρ • (A u - f))
  have hT_step : ∀ d : H, ‖d - ρ • A d‖ ≤ (k : ℝ) * ‖d‖ := fun d =>
    norm_sub_smul_le_sqrt hC_pos (norm_nonneg a)
      (by rw [real_inner_comm, hA_inner, sq, ← mul_assoc]; exact hC_coercive d) (hA_norm d)
  have hT_contract : ContractingWith k T := by
    refine ⟨hk_lt_one_nnreal, lipschitzWith_iff_dist_le_mul.mpr fun u₁ u₂ => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h_nonexp :=
      norm_projK_sub_le hK hKc hKne ((u₁ : H) - ρ • (A u₁ - f)) ((u₂ : H) - ρ • (A u₂ - f))
    have h_diff :
        ((u₁ : H) - ρ • (A u₁ - f)) - ((u₂ : H) - ρ • (A u₂ - f)) =
          ((u₁ : H) - (u₂ : H)) - ρ • A ((u₁ : H) - (u₂ : H)) := by
      rw [← hA_sub]
      module
    rw [h_diff] at h_nonexp
    exact h_nonexp.trans (hT_step ((u₁ : H) - (u₂ : H)))
  have : Nonempty K := hKne.to_subtype
  have : CompleteSpace K := hKc.completeSpace_coe
  let u₀ : K := hT_contract.fixedPoint T
  have hu₀_fixed : T u₀ = u₀ := hT_contract.fixedPoint_isFixedPt
  have hu₀_sol : (u₀ : H) ∈ K ∧ ∀ v ∈ K, φ (v - (u₀ : H)) ≤ a (u₀ : H) (v - (u₀ : H)) := by
    refine ⟨u₀.2, fun v hv => ?_⟩
    have h_proj := inner_projK_le_zero hK hKc hKne ((u₀ : H) - ρ • (A u₀ - f)) hv
    have hu₀_val : (projK hK hKc hKne ((u₀ : H) - ρ • (A u₀ - f)) : H) = (u₀ : H) :=
      congrArg Subtype.val hu₀_fixed
    rw [hu₀_val] at h_proj
    have h_sub_simp : (u₀ : H) - ρ • (A u₀ - f) - (u₀ : H) = -(ρ • (A u₀ - f)) := by abel
    rw [h_sub_simp, inner_neg_left, inner_smul_left, inner_sub_left, hA_inner, hf_inner]
      at h_proj
    simp only [conj_trivial] at h_proj
    have h_pos_prod : 0 ≤ ρ * (a (u₀ : H) (v - (u₀ : H)) - φ (v - (u₀ : H))) := by linarith
    have h_diff_nonneg : 0 ≤ a (u₀ : H) (v - (u₀ : H)) - φ (v - (u₀ : H)) :=
      nonneg_of_mul_nonneg_right h_pos_prod hρ_pos
    linarith
  refine ⟨(u₀ : H), hu₀_sol, fun u₁ hu₁ => ?_⟩
  have h1 : φ ((u₀ : H) - u₁) ≤ a u₁ ((u₀ : H) - u₁) := hu₁.2 (u₀ : H) u₀.2
  have h2 : φ (u₁ - (u₀ : H)) ≤ a (u₀ : H) (u₁ - (u₀ : H)) := hu₀_sol.2 u₁ hu₁.1
  have h_phi_sum : φ ((u₀ : H) - u₁) + φ (u₁ - (u₀ : H)) = 0 := by
    rw [← map_add, sub_add_sub_cancel, sub_self, map_zero]
  have h_a_sum :
      a u₁ ((u₀ : H) - u₁) + a (u₀ : H) (u₁ - (u₀ : H)) =
        -a (u₁ - (u₀ : H)) (u₁ - (u₀ : H)) := by
    simp only [map_sub, sub_apply]
    ring
  have h_coer_u : C * ‖u₁ - (u₀ : H)‖ * ‖u₁ - (u₀ : H)‖ ≤ a (u₁ - (u₀ : H)) (u₁ - (u₀ : H)) :=
    hC_coercive (u₁ - (u₀ : H))
  have h_le_zero : C * ‖u₁ - (u₀ : H)‖ * ‖u₁ - (u₀ : H)‖ ≤ 0 := by linarith
  have h_nonneg : 0 ≤ C * ‖u₁ - (u₀ : H)‖ * ‖u₁ - (u₀ : H)‖ := by positivity
  have h_eq_zero : C * (‖u₁ - (u₀ : H)‖ * ‖u₁ - (u₀ : H)‖) = 0 := by linarith
  rcases mul_eq_zero.mp h_eq_zero with hC_z | h_norm_z
  · linarith
  · have h_norm_zero : ‖u₁ - (u₀ : H)‖ = 0 := mul_self_eq_zero.mp h_norm_z
    exact sub_eq_zero.mp (norm_eq_zero.mp h_norm_zero)

end AnalysisBase.Monotone
