/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Banach space complements from Friedman

Complements on normed spaces over `ℝ` or `ℂ` (`RCLike 𝕜`), following Avner Friedman,
*Foundations of Modern Analysis* (Dover, 1982):

* `AnalysisBase.FunctionalAnalysis.exists_dual_apply_eq_one_norm_eq_inv_infDist`:
  Theorem 4.8.3 (printed p. 152) — quantitative Hahn–Banach separation of a point `x₀` from a
  linear subspace `Y` at positive distance `d = Metric.infDist x₀ (Y : Set E) > 0` by a continuous
  linear functional `f` with `f x₀ = 1`, `‖f‖ = 1 / d`, and `f y = 0` for all `y ∈ Y`.
* `AnalysisBase.FunctionalAnalysis.isBounded_of_forall_dual_isBounded`:
  Theorem 4.10.3 (printed p. 159) — in any normed linear space `E` (not necessarily complete), a
  subset `B ⊆ E` whose image under every continuous linear functional is bounded is norm-bounded.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Friedman, Theorem 4.8.3 (p. 152).** Let `Y` be a linear subspace of a normed linear space `E`
over `𝕜` (`ℝ` or `ℂ`), and let `x₀ ∈ E` have positive distance
`d = Metric.infDist x₀ (Y : Set E) > 0` to `Y`. Then there exists a continuous linear functional
`f : StrongDual 𝕜 E` such that `f x₀ = 1`, `‖f‖ = 1 / d`, and `f y = 0` for all `y ∈ Y`.

Friedman writes `inf_{y ∈ Y} ‖y - x₀‖ = d > 0`; because `(Y : Set E)` is nonempty (`0 ∈ Y`) and
`dist x₀ y = ‖y - x₀‖`, this infimum equals `Metric.infDist x₀ (Y : Set E)`, and writing `1 / d`
directly avoids introducing an auxiliary parameter `d`. Neither completeness of `E` nor closedness
of `Y` is needed. -/
theorem exists_dual_apply_eq_one_norm_eq_inv_infDist
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Y : Submodule 𝕜 E) {x₀ : E} (hd : 0 < Metric.infDist x₀ (Y : Set E)) :
    ∃ f : StrongDual 𝕜 E,
      f x₀ = 1 ∧ ‖f‖ = 1 / Metric.infDist x₀ (Y : Set E) ∧ ∀ y ∈ Y, f y = 0 := by
  set d : ℝ := Metric.infDist x₀ (Y : Set E)
  let q : E ⧸ Y := Submodule.Quotient.mk x₀
  have hq_norm : ‖q‖ = d := QuotientAddGroup.norm_mk (S := Y.toAddSubgroup) x₀
  have hq_ne : ‖q‖ ≠ 0 := by rw [hq_norm]; exact hd.ne'
  obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector 𝕜 q hq_ne
  have hd_ne_K : (d : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hd.ne'
  let f : StrongDual 𝕜 E := ((d : 𝕜)⁻¹ • g).comp Y.mkQL
  have hf_apply_x₀ : f x₀ = 1 := by
    change (d : 𝕜)⁻¹ * g q = 1
    rw [hg_apply, hq_norm, inv_mul_cancel₀ hd_ne_K]
  have hf_zero : ∀ y ∈ Y, f y = 0 := by
    intro y hy
    change (d : 𝕜)⁻¹ * g (Submodule.Quotient.mk y) = 0
    rw [(Submodule.Quotient.mk_eq_zero Y).mpr hy, map_zero, mul_zero]
  refine ⟨f, hf_apply_x₀, le_antisymm ?_ ?_, hf_zero⟩
  · refine f.opNorm_le_bound (by positivity) fun x => ?_
    calc
      ‖f x‖ = ‖(d : 𝕜)⁻¹ * g (Y.mkQL x)‖ := rfl
      _ = d⁻¹ * ‖g (Y.mkQL x)‖ := by
        rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hd]
      _ ≤ d⁻¹ * (‖g‖ * ‖Y.mkQL x‖) := by
        gcongr
        exact g.le_opNorm (Y.mkQL x)
      _ ≤ d⁻¹ * (1 * ‖x‖) := by
        rw [hg_norm]
        gcongr
        exact Submodule.Quotient.norm_mk_le Y x
      _ = 1 / d * ‖x‖ := by rw [one_div, one_mul]
  · rw [div_le_iff₀ hd]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hf0 : ‖f‖ = 0
    · have hx₀ : ‖f x₀‖ ≤ ‖f‖ * ‖x₀‖ := f.le_opNorm x₀
      rw [hf_apply_x₀, norm_one, hf0, zero_mul] at hx₀
      linarith
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      have hδ : 0 < ε / ‖f‖ := div_pos hε hf_pos
      have hlt : Metric.infDist x₀ (Y : Set E) < d + ε / ‖f‖ := lt_add_of_pos_right d hδ
      obtain ⟨y, hyY, hxy⟩ := (Metric.infDist_lt_iff ⟨0, Y.zero_mem⟩).mp hlt
      have hf_diff : f (x₀ - y) = 1 := by
        rw [map_sub, hf_apply_x₀, hf_zero y hyY, sub_zero]
      calc
        (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
        _ = ‖f (x₀ - y)‖ := by rw [hf_diff]
        _ ≤ ‖f‖ * ‖x₀ - y‖ := f.le_opNorm (x₀ - y)
        _ = ‖f‖ * dist x₀ y := by rw [dist_eq_norm]
        _ ≤ ‖f‖ * (d + ε / ‖f‖) := by gcongr
        _ = ‖f‖ * d + ε := by rw [mul_add, mul_div_cancel₀ ε hf_pos.ne']

/-- **Friedman, Theorem 4.10.3 (p. 159).** Let `B` be a subset of a normed linear space `E` over
`𝕜` (`ℝ` or `ℂ`). If for every continuous linear functional `f : StrongDual 𝕜 E` the scalar image
`f '' B` is bounded, then `B` is bounded in norm in `E`.

Friedman writes `sup_α |x*(x_α)| < ∞` for all `x* ∈ X*` implies `sup_α ‖x_α‖ < ∞` for a set of
elements `{x_α}` in `X`. Because `⨆` in `ℝ` defaults to `0` on unbounded sets, finiteness of the
supremum of norms over a set is stated with `Bornology.IsBounded` (`f '' B` and `B`), which is
equivalent via `isBounded_iff_forall_norm_le` to uniform upper bounds on `‖f x‖` and `‖x‖` over
`x ∈ B` (including `B = ∅`, where both sides hold). Unlike the Banach-space corollary in
`OpenMappingCorollaries`, completeness of `E` is not assumed: Banach–Steinhaus is applied on the
strong dual `StrongDual 𝕜 E`, which is complete because `𝕜` is complete, via the isometric
canonical evaluation embedding `NormedSpace.inclusionInDoubleDualLi`. -/
theorem isBounded_of_forall_dual_isBounded
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {B : Set E} (hB : ∀ f : StrongDual 𝕜 E, Bornology.IsBounded (f '' B)) :
    Bornology.IsBounded B := by
  let J : E →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := NormedSpace.inclusionInDoubleDualLi 𝕜
  have hpoint : ∀ f : StrongDual 𝕜 E, ∃ C : ℝ, ∀ x : B, ‖(J x.1) f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hB f)
    exact ⟨C, fun x => hC (f x.1) ⟨x.1, x.2, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpoint
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, fun x hx => ?_⟩
  rw [← J.norm_map x]
  exact hC ⟨x, hx⟩

end AnalysisBase.FunctionalAnalysis
