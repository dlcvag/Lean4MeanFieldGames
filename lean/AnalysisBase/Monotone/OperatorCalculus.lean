/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.VariationalInequality

/-!
# Calculus of monotone, hemicontinuous and coercive operators

Restriction, addition and scalar multiplication preserve the appropriate operator properties.
In particular, a positive coercive perturbation of a monotone operator is coercive, giving
existence for the strong variational inequality associated with `A + ε • B`.

Coercivity uses the base-point difference from `AnalysisBase.Spec.Monotone.Basic`. On a bounded
nonempty domain it holds for every operator, since the defining filter is the bottom filter.
-/

open Filter Set

namespace AnalysisBase.Monotone

/-- Restricting the domain preserves monotonicity. -/
theorem IsMonotoneOperator.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D D' : Set X} {A : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator D A) (h : D' ⊆ D) : IsMonotoneOperator D' A :=
  fun _ hu _ hv => hA (h hu) (h hv)

/-- The sum of two monotone operators is monotone. -/
theorem IsMonotoneOperator.add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator D A) (hB : IsMonotoneOperator D B) :
    IsMonotoneOperator D (A + B) := by
  intro u hu v hv
  simpa only [Pi.add_apply, add_sub_add_comm, add_apply] using
    add_nonneg (hA hu hv) (hB hu hv)

/-- Multiplication by a nonnegative scalar preserves monotonicity. -/
theorem IsMonotoneOperator.smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X} {c : ℝ}
    (hc : 0 ≤ c) (hA : IsMonotoneOperator D A) : IsMonotoneOperator D (c • A) := by
  intro u hu v hv
  simpa only [Pi.smul_apply, ← smul_sub, smul_apply, smul_eq_mul] using
    mul_nonneg hc (hA hu hv)

/-- Restricting the endpoints of the tested segments preserves hemicontinuity. -/
theorem IsHemicontinuousOperator.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D D' : Set X} {A : X → StrongDual ℝ X}
    (hA : IsHemicontinuousOperator D A) (h : D' ⊆ D) : IsHemicontinuousOperator D' A :=
  fun _ hu _ hv w => hA (h hu) (h hv) w

/-- The sum of two hemicontinuous operators is hemicontinuous. -/
theorem IsHemicontinuousOperator.add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsHemicontinuousOperator D A) (hB : IsHemicontinuousOperator D B) :
    IsHemicontinuousOperator D (A + B) := by
  intro u hu v hv w
  exact (hA hu hv w).add (hB hu hv w)

/-- Multiplication by any real scalar preserves hemicontinuity. -/
theorem IsHemicontinuousOperator.smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X} (c : ℝ)
    (hA : IsHemicontinuousOperator D A) : IsHemicontinuousOperator D (c • A) := by
  intro u hu v hv w
  exact (hA hu hv w).const_smul c

/-- A norm-continuous operator on the convex hull of the domain is hemicontinuous. -/
theorem isHemicontinuousOperator_of_continuousOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X} (hA : ContinuousOn A (convexHull ℝ D)) :
    IsHemicontinuousOperator D A := by
  intro u hu v hv w
  have hseg : Continuous (fun t : ℝ => (1 - t) • u + t • v) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  apply (hA.comp hseg.continuousOn ?_).clm_apply continuousOn_const
  intro t ht
  exact (convex_convexHull ℝ D) (subset_convexHull ℝ D hu) (subset_convexHull ℝ D hv)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Adding a monotone operator preserves coercivity, using the same base point. -/
theorem IsCoerciveOperator.add_monotone
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X}
    (hA : IsCoerciveOperator D A) (hB : IsMonotoneOperator D B) :
    IsCoerciveOperator D (A + B) := by
  obtain ⟨v₀, hv₀, hlim⟩ := hA
  refine ⟨v₀, hv₀, tendsto_atTop_mono' _ ?_ hlim⟩
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self D)] with v hv
  simp only [Pi.add_apply, add_sub_add_comm, add_apply, add_div]
  exact le_add_of_nonneg_right (div_nonneg (hB hv hv₀) (norm_nonneg v))

/-- Multiplication by a positive scalar preserves coercivity. -/
theorem IsCoerciveOperator.smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X} {c : ℝ}
    (hc : 0 < c) (hA : IsCoerciveOperator D A) : IsCoerciveOperator D (c • A) := by
  obtain ⟨v₀, hv₀, hlim⟩ := hA
  refine ⟨v₀, hv₀, ?_⟩
  simpa only [Pi.smul_apply, ← smul_sub, smul_apply, smul_eq_mul,
    mul_div_assoc] using hlim.const_mul_atTop hc

/-- On a nonempty bounded set every operator is coercive. -/
theorem isCoerciveOperator_of_isBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A : X → StrongDual ℝ X}
    (hD : Bornology.IsBounded D) (hne : D.Nonempty) : IsCoerciveOperator D A := by
  obtain ⟨v₀, hv₀⟩ := hne
  refine ⟨v₀, hv₀, ?_⟩
  rw [Filter.inf_principal_eq_bot.mpr hD]
  exact tendsto_bot

/-- A monotone operator plus a positive multiple of a coercive operator is coercive. -/
theorem IsMonotoneOperator.add_smul_coercive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {A B : X → StrongDual ℝ X} {ε : ℝ}
    (hε : 0 < ε) (hA : IsMonotoneOperator D A) (hB : IsCoerciveOperator D B) :
    IsCoerciveOperator D (A + ε • B) := by
  simpa only [add_comm] using (hB.smul hε).add_monotone hA

/-- A positive monotone, hemicontinuous, coercive perturbation of a monotone hemicontinuous
operator admits a strong variational inequality solution on a closed convex set in a reflexive
space. -/
theorem exists_strong_vi_regularized
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
    {A B : X → StrongDual ℝ X} {ε : ℝ} (hε : 0 < ε)
    (hA_mono : IsMonotoneOperator K A) (hA_hemi : IsHemicontinuousOperator K A)
    (hB_mono : IsMonotoneOperator K B) (hB_coer : IsCoerciveOperator K B)
    (hB_hemi : IsHemicontinuousOperator K B) :
    ∃ u ∈ K, ∀ v ∈ K, 0 ≤ (A + ε • B) u (v - u) := by
  exact exists_strong_vi hX hK hK_closed (hA_mono.add (hB_mono.smul hε.le))
    (hA_mono.add_smul_coercive hε hB_coer) (hA_hemi.add (hB_hemi.smul ε))

end AnalysisBase.Monotone
