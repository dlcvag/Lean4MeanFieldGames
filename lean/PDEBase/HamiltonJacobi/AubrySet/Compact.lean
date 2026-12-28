/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Strict

/-!
# The projected Aubry set is compact

Theorem 7.35 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`, lines 1587–1590). The set is `ℤⁿ`-invariant, and closed because
`y ↦ S(·, y)` is Lipschitz for the uniform norm (by the triangle inequality), so the solution
property passes to the limit by stability. It is nonempty by Proposition 7.33.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `S(x, y + k) = S(x, y)` for `k ∈ ℤⁿ`: every periodic function takes the same value at both. -/
theorem periodicMetricSubsolution_add_lattice {n : ℕ} {H : Eu n → Eu n → ℝ} (c : ℝ)
    (x y : Eu n) (k : Fin n → ℤ) :
    periodicMetricSubsolution H c x (y + latticeVec k) = periodicMetricSubsolution H c x y := by
  dsimp only [periodicMetricSubsolution]
  congr 1
  ext r
  simp only [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by simp [hv.2.1 k y]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by simp [hv.2.1 k y]⟩

/-- The projected Aubry set is invariant under `ℤⁿ`. -/
theorem projectedAubrySet_add_lattice {n : ℕ} {H : Eu n → Eu n → ℝ} {c : ℝ} {y : Eu n}
    (hy : y ∈ projectedAubrySet H c) (k : Fin n → ℤ) :
    y + latticeVec k ∈ projectedAubrySet H c := by
  have : (fun x => periodicMetricSubsolution H c x (y + latticeVec k)) =
      fun x => periodicMetricSubsolution H c x y :=
    funext fun x => periodicMetricSubsolution_add_lattice c x y k
  change IsCellSolution H 0 c (fun x => periodicMetricSubsolution H c x (y + latticeVec k))
  rw [this]
  exact hy

/-- `S(x, ·)` is Lipschitz, with the same constant as `S(·, y)`. -/
theorem periodicMetricSubsolution_dist_le {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ}
    (hne : (periodicLipschitzSubsolutions H c).Nonempty) {L : ℝ≥0}
    (hL : ∀ v ∈ periodicLipschitzSubsolutions H c, LipschitzWith L v) (x y y' : Eu n) :
    |periodicMetricSubsolution H c x y - periodicMetricSubsolution H c x y'| ≤
      (L : ℝ) * dist y y' := by
  have key : ∀ a b : Eu n, periodicMetricSubsolution H c x a ≤
      periodicMetricSubsolution H c x b + (L : ℝ) * dist a b := by
    intro a b
    have h1 := periodicMetricSubsolution_triangle hH hne x b a
    have hlip := periodicMetricSubsolution_lipschitzWith hH hne hL a
    have h2 := lipschitzWith_iff_dist_le_mul.mp hlip b a
    rw [Real.dist_eq, periodicMetricSubsolution_self hne a, sub_zero] at h2
    have h3 := (abs_le.mp h2).2
    rw [dist_comm b a] at h3
    linarith
  rw [abs_le]
  have h1 := key y y'
  have h2 := key y' y
  rw [dist_comm y' y] at h2
  constructor <;> linarith

/-- The projected Aubry set is closed. -/
theorem isClosed_projectedAubrySet {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ} (hc : IsCellConstant H 0 c) :
    IsClosed (projectedAubrySet H c) := by
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  rw [← isSeqClosed_iff_isClosed]
  intro yk y hyk hy
  have hsub := periodicMetricSubsolution_isStaticViscositySubsolution hH hne hL y
  refine ⟨fun x hx p hp => by simpa using hsub x hx p hp, ?_⟩
  have htend : TendstoLocallyUniformly (fun k x => periodicMetricSubsolution H c x (yk k))
      (fun x => periodicMetricSubsolution H c x y) atTop := by
    refine TendstoUniformly.tendstoLocallyUniformly ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hpos : 0 < ε / ((L : ℝ) + 1) := by positivity
    filter_upwards [(tendsto_iff_dist_tendsto_zero.1 hy).eventually (gt_mem_nhds hpos)] with k hk
    intro x
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (periodicMetricSubsolution_dist_le hH hne hL x y (yk k)) ?_
    rw [dist_comm]
    calc (L : ℝ) * dist (yk k) y ≤ ((L : ℝ) + 1) * dist (yk k) y :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hk (by positivity)
      _ = ε := by field_simp
  have hF : ContinuousOn (fun q : Eu n × ℝ × Eu n => H q.1 q.2.2 - c)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun q : Eu n × ℝ × Eu n => H q.1 q.2.2) :=
      hH.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (h1.sub continuous_const).continuousOn
  have := isStaticViscositySupersolution_of_tendstoLocallyUniformly isOpen_univ
    (F := fun x _ p => H x p - c) hF (u := fun k x => periodicMetricSubsolution H c x (yk k))
    (v := fun x => periodicMetricSubsolution H c x y) (err := fun _ => 0)
    (fun k => (periodicMetricSubsolution_lipschitzWith hH hne hL (yk k)).continuous) htend
    tendsto_const_nhds (fun k x hx p hp => by simpa using (hyk k).2 x hx p hp)
  intro x hx p hp
  simpa using this x hx p hp

/-- The quotient map `ℝⁿ → 𝕋ⁿ` is continuous. -/
theorem continuous_torusQuotient (n : ℕ) : Continuous (torusQuotient n) :=
  continuous_pi fun i => continuous_quotient_mk'.comp (EuclideanSpace.proj i).continuous

/-- Two points have the same image in `𝕋ⁿ` exactly when they differ by an integer vector. -/
theorem torusQuotient_eq_iff {n : ℕ} (x y : Eu n) :
    torusQuotient n x = torusQuotient n y ↔ ∃ k : Fin n → ℤ, x = y + latticeVec k := by
  constructor
  · intro h
    have hi : ∀ i, ∃ m : ℤ, x i = y i + m := by
      intro i
      have := congrFun h i
      simp only [torusQuotient] at this
      rw [QuotientAddGroup.eq] at this
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 this
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hm
      push_cast
      linarith
    choose m hm using hi
    exact ⟨m, by ext i; simp [hm i]⟩
  · rintro ⟨k, rfl⟩
    funext i
    simp only [torusQuotient]
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨-(k i), ?_⟩
    simp [latticeVec]

/-- **Theorem 7.35** (Tran, `chapter-weakkam.tex`, lines 1587–1590): the projected Aubry set is
nonempty, invariant under `ℤⁿ`, and compact on the torus. -/
theorem projectedAubrySet_nonempty_compact_aux {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c : ℝ}
    (hc : IsCellConstant H 0 c) :
    (projectedAubrySet H c).Nonempty ∧
      torusQuotient n ⁻¹' (torusQuotient n '' projectedAubrySet H c) = projectedAubrySet H c ∧
      IsCompact (torusQuotient n '' projectedAubrySet H c) := by
  refine ⟨projectedAubrySet_nonempty_aux hH hconv hc, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨k, hk⟩ := (torusQuotient_eq_iff x y).1 hxy.symm
      rw [hk]
      exact projectedAubrySet_add_lattice hy k
    · intro hx
      exact ⟨x, hx, rfl⟩
  · have hclosed := isClosed_projectedAubrySet hH hc
    have himg : torusQuotient n '' projectedAubrySet H c =
        torusQuotient n '' (projectedAubrySet H c ∩ cellCube n) := by
      refine Subset.antisymm ?_ (image_mono inter_subset_left)
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := exists_cellCube_shift y
      refine ⟨y - latticeVec k, ⟨?_, hk⟩, ?_⟩
      · have := projectedAubrySet_add_lattice hy (-k)
        rwa [latticeVec_neg, ← sub_eq_add_neg] at this
      · rw [torusQuotient_eq_iff]
        exact ⟨-k, by rw [latticeVec_neg]; abel⟩
    rw [himg]
    exact ((isCompact_cellCube n).inter_left hclosed).image (continuous_torusQuotient n)

end PDEBase.HamiltonJacobi

end
