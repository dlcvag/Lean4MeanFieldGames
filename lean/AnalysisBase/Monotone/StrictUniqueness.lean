/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Modifications copyright (c) 2026 Diogo Gomes.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbdulRahman M. Alharbi, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Uniqueness under strict monotonicity, and three small criteria

* `AnalysisBase.Monotone.vi_unique_of_strictlyMonotone`: a strictly monotone operator has at most
  one solution of the strong variational inequality on `K`.
* `AnalysisBase.Monotone.vi_univ_iff_eq_zero`: on `K = X` the variational inequality says
  `A u = 0`.
* `AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn_finiteDim`: weak continuity on
  every finite-dimensional subspace gives hemicontinuity on a convex set.
* `AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound_at`: a superlinear power lower
  bound at any base point `φ ∈ K` gives coercivity.

Adapted from a private formalization; the owner's records hold the source file and commit. The
source's own predicates for strict monotonicity, finite-dimensional continuity and coercivity are
replaced by inline hypotheses and by `IsHemicontinuousOperator` and `IsCoerciveOperator`.
-/

open Filter Set

namespace AnalysisBase.Monotone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On the whole space, the variational inequality `⟨A u, v - u⟩ ≥ 0` for all `v` is equivalent
to `A u = 0`. -/
theorem vi_univ_iff_eq_zero {A : X → StrongDual ℝ X} {u : X} :
    (∀ v : X, 0 ≤ A u (v - u)) ↔ A u = 0 := by
  constructor
  · intro h
    ext z
    have h1 := h (u + z)
    have h2 := h (u - z)
    simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, neg_nonneg] at h1 h2
    exact le_antisymm h2 h1
  · intro h v
    simp [h]

/-- Uniqueness of solutions of the strong variational inequality on `K` for an operator that is
strictly monotone on `K`. -/
theorem vi_unique_of_strictlyMonotone {K : Set X} {A : X → StrongDual ℝ X}
    (hStrict : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → 0 < (A u - A v) (u - v))
    {u₁ u₂ : X} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (h₁ : ∀ v ∈ K, 0 ≤ A u₁ (v - u₁)) (h₂ : ∀ v ∈ K, 0 ≤ A u₂ (v - u₂)) :
    u₁ = u₂ := by
  have h12 := h₁ u₂ hu₂
  have h21 := h₂ u₁ hu₁
  have hdiff : (A u₁ - A u₂) (u₁ - u₂) ≤ 0 := by
    have hneg : u₁ - u₂ = -(u₂ - u₁) := by abel
    have hexp : (A u₁ - A u₂) (u₁ - u₂) = -(A u₁ (u₂ - u₁)) - A u₂ (u₁ - u₂) := by
      have h1 : A u₁ (u₁ - u₂) = -(A u₁ (u₂ - u₁)) := by rw [hneg, map_neg]
      rw [sub_apply, h1]
    linarith
  by_contra huv
  exact (hStrict u₁ hu₁ u₂ hu₂ huv).not_ge hdiff

/-- If `u ↦ ⟨A u, φ⟩` is continuous on `K ∩ M` for every finite-dimensional subspace `M` and every
`φ`, then `A` is hemicontinuous on the convex set `K`. -/
theorem isHemicontinuousOperator_of_continuousOn_finiteDim {K : Set X} (hK_conv : Convex ℝ K)
    {A : X → StrongDual ℝ X}
    (hFin : ∀ (M : Submodule ℝ X), FiniteDimensional ℝ M →
      ∀ φ : X, ContinuousOn (fun u : X ↦ A u φ) (K ∩ (M : Set X))) :
    IsHemicontinuousOperator K A := by
  intro u hu v hv φ
  let M : Submodule ℝ X := Submodule.span ℝ {u, v}
  have hM_fin : FiniteDimensional ℝ M :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite ({u, v} : Set X))
  have hCont := hFin M hM_fin φ
  let γ : ℝ → X := fun θ ↦ (1 - θ) • u + θ • v
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_maps : MapsTo γ (Icc 0 1) (K ∩ (M : Set X)) := by
    intro θ hθ
    refine ⟨hK_conv hu hv (sub_nonneg.mpr hθ.2) hθ.1 (by ring), ?_⟩
    exact M.add_mem
      (M.smul_mem _ (Submodule.subset_span (Set.mem_insert u {v})))
      (M.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))
  exact hCont.comp hγ_cont.continuousOn hγ_maps

/-- A linear lower bound `M ‖u - φ‖ ≤ ⟨A u - A φ, u - φ⟩` for large `‖u‖`, for every `M`, gives
coercivity in the sense of `IsCoerciveOperator`, which divides by `‖u‖`. -/
private theorem isCoerciveOperator_of_linear_lower_bound {K : Set X} {A : X → StrongDual ℝ X}
    {φ : X} (hφ : φ ∈ K)
    (h : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ K, R ≤ ‖u‖ → M * ‖u - φ‖ ≤ (A u - A φ) (u - φ)) :
    IsCoerciveOperator K A := by
  refine ⟨φ, hφ, ?_⟩
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨R, hR⟩ := h (2 * max M 0)
  have hcob : ∀ᶠ v in Bornology.cobounded X, max (max R (2 * ‖φ‖)) 1 ≤ ‖v‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop _
  filter_upwards [hcob.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self K)]
    with v hv hvK
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hv)
  have h1 := hR v hvK (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hv)
  have h2 : ‖v‖ / 2 ≤ ‖v - φ‖ := by
    have := norm_sub_norm_le v φ
    have : 2 * ‖φ‖ ≤ ‖v‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hv
    linarith
  rw [le_div_iff₀ hvpos]
  calc M * ‖v‖ ≤ max M 0 * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hvpos.le
    _ = 2 * max M 0 * (‖v‖ / 2) := by ring
    _ ≤ 2 * max M 0 * ‖v - φ‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h1

/-- The coercivity criterion with nonnegative error constants `C₁` and `C₀`. -/
private theorem isCoerciveOperator_of_rpow_lower_bound_at_of_nonneg {K : Set X}
    {A : X → StrongDual ℝ X} {φ : X}
    (hφ : φ ∈ K) {c ρ C₁ C₀ : ℝ} (hc : 0 < c) (hρ : 1 < ρ) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hlb : ∀ z ∈ K, c * ‖z - φ‖ ^ ρ - C₁ * ‖z - φ‖ - C₀ ≤ (A z - A φ) (z - φ)) :
    IsCoerciveOperator K A := by
  refine isCoerciveOperator_of_linear_lower_bound hφ fun M ↦ ?_
  set B : ℝ := max M 0 + C₁ + C₀ + 1
  have hB : 0 < B := by linarith [le_max_right M 0]
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  set t₀ : ℝ := max 1 ((B / c) ^ (1 / (ρ - 1)))
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left 1 _
  refine ⟨‖φ‖ + t₀ + 1, fun z hz hRz ↦ ?_⟩
  set t : ℝ := ‖z - φ‖
  have ht_ge_t₀ : t₀ ≤ t := by linarith [norm_sub_norm_le z φ]
  have ht_ge1 : 1 ≤ t := ht₀_ge1.trans ht_ge_t₀
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hpow_le : B / c ≤ t ^ (ρ - 1) := by
    have hbc_nn : 0 ≤ B / c := (div_pos hB hc).le
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbc_nn _) ((le_max_right 1 _).trans ht_ge_t₀)
      hρ1.le
    rwa [← Real.rpow_mul hbc_nn, one_div_mul_cancel hρ1.ne', Real.rpow_one] at h1
  have hBt_le : B * t ≤ c * t ^ ρ := by
    calc B * t ≤ (c * t ^ (ρ - 1)) * t :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hpow_le) ht_pos.le
      _ = c * (t ^ (ρ - 1) * t) := mul_assoc _ _ _
      _ = c * t ^ ρ := by
          conv_rhs => rw [show ρ = (ρ - 1) + 1 by ring]
          rw [Real.rpow_add ht_pos, Real.rpow_one]
  have hC₀t : C₀ ≤ C₀ * t := le_mul_of_one_le_right hC₀ ht_ge1
  have hM_le : M ≤ B - C₁ - C₀ := by dsimp [B]; linarith [le_max_left M 0]
  have hMt : M * t ≤ c * t ^ ρ - C₁ * t - C₀ := by
    have h1 : M * t ≤ (B - C₁ - C₀) * t := mul_le_mul_of_nonneg_right hM_le ht_pos.le
    linarith [hlb z hz]
  exact hMt.trans (hlb z hz)

/-- A superlinear power lower bound `c ‖z - φ‖^ρ - C₁ ‖z - φ‖ - C₀ ≤ ⟨A z - A φ, z - φ⟩` on `K`,
at any base point `φ ∈ K`, with `c > 0`, `ρ > 1` and real `C₁`, `C₀`, gives coercivity. -/
theorem isCoerciveOperator_of_rpow_lower_bound_at {K : Set X} {A : X → StrongDual ℝ X} {φ : X}
    (hφ : φ ∈ K) {c ρ C₁ C₀ : ℝ} (hc : 0 < c) (hρ : 1 < ρ)
    (hlb : ∀ z ∈ K, c * ‖z - φ‖ ^ ρ - C₁ * ‖z - φ‖ - C₀ ≤ (A z - A φ) (z - φ)) :
    IsCoerciveOperator K A := by
  refine isCoerciveOperator_of_rpow_lower_bound_at_of_nonneg hφ hc hρ
    (le_max_right C₁ 0) (le_max_right C₀ 0) fun z hz ↦ le_trans ?_ (hlb z hz)
  have h1 : C₁ * ‖z - φ‖ ≤ max C₁ 0 * ‖z - φ‖ :=
    mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (norm_nonneg _)
  linarith [le_max_left C₀ 0]

end AnalysisBase.Monotone
