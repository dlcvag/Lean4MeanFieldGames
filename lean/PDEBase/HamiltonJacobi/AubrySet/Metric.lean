/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import PDEBase.HamiltonJacobi.AubrySet.Basic
import PDEBase.HamiltonJacobi.AubrySet.PeriodicBump

/-!
# The periodic metric `S(x, y)`: the solution property off the lattice

The two Perron-type parts of Theorem 7.31 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory
and Applications* (`chapter-weakkam.tex`, lines 1487–1505): `x ↦ S(x, y)` is a supersolution off
the lattice `y + ℤⁿ` (by the periodic Perron bump), and it is the largest periodic Lipschitz
subsolution off the lattice that vanishes at `y` (a Lipschitz function is a global subsolution
as soon as it is one off a countable set, by convexity).
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The complement of the lattice coset `y + ℤⁿ` is open. -/
theorem isOpen_offLattice {n : ℕ} (y : Eu n) :
    IsOpen {x : Eu n | ∀ k : Fin n → ℤ, x ≠ y + latticeVec k} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases h : ∃ k₀ : Fin n → ℤ, dist x (y + latticeVec k₀) < 1 / 2
  · obtain ⟨k₀, hk₀⟩ := h
    have hpos : 0 < dist x (y + latticeVec k₀) := dist_pos.mpr (hx k₀)
    set δ : ℝ := min (dist x (y + latticeVec k₀)) (1 / 4) with hδ
    have hδpos : 0 < δ := lt_min hpos (by norm_num)
    refine Filter.mem_of_superset (ball_mem_nhds x hδpos) fun z hz k => ?_
    rintro rfl
    have hz' := mem_ball.mp hz
    by_cases hk : k = k₀
    · subst hk
      have : dist x (y + latticeVec k) ≤ dist (y + latticeVec k) x := (dist_comm _ _).le
      have h2 : δ ≤ dist x (y + latticeVec k) := min_le_left _ _
      rw [dist_comm] at hz'
      linarith
    · have h1 := one_le_dist_lattice y (Ne.symm hk)
      have h2 := dist_triangle (y + latticeVec k₀) x (y + latticeVec k)
      have h3 : δ ≤ 1 / 4 := min_le_right _ _
      rw [dist_comm (y + latticeVec k₀) x] at h2
      rw [dist_comm] at hz'
      linarith
  · push Not at h
    refine Filter.mem_of_superset (ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4))
      fun z hz k => ?_
    rintro rfl
    have := h k
    have h2 := dist_triangle x (y + latticeVec k) (y + latticeVec k)
    have h3 := mem_ball.mp hz
    rw [dist_comm] at h3
    simp only [dist_self] at h2
    linarith

/-- **Theorem 2.32 for periodic `H`** (Barron–Jensen): a Lipschitz `v` is a viscosity subsolution
of `H(y, Dv) ≤ c` on `ℝⁿ` if and only if it is one almost everywhere, for `H` periodic, coercive
and convex in `p`. -/
theorem isStaticViscositySubsolution_iff_ae_periodic {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) (c : ℝ)
    {K : ℝ≥0} {v : Eu n → ℝ} (hv : LipschitzWith K v) :
    IsStaticViscositySubsolution Set.univ (fun y _ q => H y q - c) v ↔
      ∀ᵐ y ∂volume, H y (gradient v y) - c ≤ 0 := by
  have hbdd : ∀ R > 0, ∃ M, ∀ x (q : Eu n), ‖q‖ < R → |H x q - c| ≤ M := by
    intro R _
    obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
    refine ⟨B + |c|, fun x q hq => ?_⟩
    have h1 := hB x q hq.le
    have := abs_sub (H x q) c
    linarith
  have huc : ∀ R > 0, UniformContinuousOn (Function.uncurry fun (x : Eu n) (q : Eu n) =>
      H x q - c) (Set.univ ×ˢ Metric.ball (0 : Eu n) R) := fun R _ =>
    (uniformContinuous_id.sub uniformContinuous_const).comp_uniformContinuousOn
      (hH.uniformContinuousOn_ball R)
  have hcv : ∀ x, ConvexOn ℝ Set.univ (fun q => H x q - c) := by
    intro x
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have h := (hconv x).2 (mem_univ a) (mem_univ b) hs ht hst
    have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    simp only [smul_eq_mul] at h ⊢
    linarith
  have key := isStaticViscositySubsolution_iff_ae_of_convex (K := K) (lam := 0)
    (H := fun x q => H x q - c) (u := v) hbdd huc hcv hv
  simpa using key

/-- **Supersolution property off the lattice** (Tran, Theorem 7.31 (i), `chapter-weakkam.tex`,
lines 1487–1505): `x ↦ S(x, y)` is a viscosity supersolution of `H(x, Du) = c` on the complement of
the lattice `y + ℤⁿ`. The proof is the Perron method with the periodic bump. -/
theorem periodicMetricSubsolution_isStaticViscositySupersolution {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ}
    (hne : (periodicLipschitzSubsolutions H c).Nonempty) (y : Eu n) :
    IsStaticViscositySupersolution {x : Eu n | ∀ k : Fin n → ℤ, x ≠ y + latticeVec k}
      (fun x _ p => H x p - c) (fun x => periodicMetricSubsolution H c x y) := by
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  have hlip := periodicMetricSubsolution_lipschitzWith hH hne hL y
  have hu_cont : Continuous (fun x => periodicMetricSubsolution H c x y) := hlip.continuous
  have hu_per := periodicMetricSubsolution_isPeriodic (H := H) c y
  have hu_sub := periodicMetricSubsolution_isStaticViscositySubsolution hH hne hL y
  have hu_y := periodicMetricSubsolution_self hne y
  have hΩ := isOpen_offLattice y
  rw [isStaticViscositySupersolution_iff_contDiff_strictLocalMin hΩ hu_cont.continuousOn]
  intro φ₀ hφ₀ x₀ hx₀ hstrict
  by_contra hnot
  push Not at hnot
  have hlt : H x₀ (gradient φ₀ x₀) < c := by linarith
  -- a radius separating `y` from the lattice `x₀ + ℤⁿ`
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hsep : ∀ k : Fin n → ℤ, s ≤ dist y (x₀ + latticeVec k) := by
    intro k
    by_contra hk
    push Not at hk
    have hd : dist (y - latticeVec k) x₀ = dist y (x₀ + latticeVec k) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    have hmem : y - latticeVec k ∈ ball x₀ s := by rw [mem_ball, hd]; exact hk
    exact hsub hmem (-k) (by rw [latticeVec_neg, sub_eq_add_neg])
  obtain ⟨w, e, ρ, η, hw_cont, hw_per, hw_sub, hw_ge, hw_eq, he, -, -, hwx₀, -, -⟩ :=
    exists_periodic_perron_bump hH hu_cont hu_per hu_sub hφ₀ hlt hstrict hs
  obtain ⟨L', hL'⟩ := hH.exists_norm_le_of_le c
  have hw_lip : LipschitzWith L' w :=
    lipschitzWith_of_isStaticViscositySubsolution_sub hL' hw_cont hw_sub
  have hw_mem : w ∈ periodicLipschitzSubsolutions H c := ⟨⟨L', hw_lip⟩, hw_per, hw_sub⟩
  have hle := le_periodicMetricSubsolution hH hw_mem x₀ y
  have hwy : w y = 0 := by
    rw [hw_eq y hsep]
    exact hu_y
  rw [hwx₀, hwy] at hle
  linarith

/-- **Maximality** (Tran, Theorem 7.31 (i), `chapter-weakkam.tex`, lines 1487–1505): a Lipschitz
periodic function that is a subsolution of `H(x, Du) = c` off the lattice `y + ℤⁿ` and vanishes at
`y` lies below `S(·, y)`. A Lipschitz function is a global subsolution as soon as it is one off a
null set, because `H` is convex in `p`. -/
theorem le_periodicMetricSubsolution_of_offLattice {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c : ℝ}
    (hne : (periodicLipschitzSubsolutions H c).Nonempty) {y : Eu n} {w : Eu n → ℝ}
    (hw_lip : ∃ K : ℝ≥0, LipschitzWith K w) (hw_per : IsPeriodic w)
    (hw_sub : IsStaticViscositySubsolution {x : Eu n | ∀ k : Fin n → ℤ, x ≠ y + latticeVec k}
      (fun x _ p => H x p - c) w) (hwy : w y = 0) (x : Eu n) :
    w x ≤ periodicMetricSubsolution H c x y := by
  by_cases hn : n = 0
  · subst hn
    have hxy : x = y := Subsingleton.elim _ _
    subst hxy
    rw [hwy, periodicMetricSubsolution_self hne]
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    haveI : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
    obtain ⟨K, hK⟩ := hw_lip
    have hnull : volume (Set.range fun k : Fin n → ℤ => y + latticeVec k) = 0 :=
      (Set.countable_range _).measure_zero volume
    have hae_mem : ∀ᵐ x ∂volume, x ∈ {x : Eu n | ∀ k : Fin n → ℤ, x ≠ y + latticeVec k} := by
      rw [ae_iff]
      refine measure_mono_null ?_ hnull
      intro x hx
      simp only [mem_compl_iff, mem_setOf_eq, not_forall, not_not] at hx
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, hk.symm⟩
    have hglobal : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) w := by
      refine (isStaticViscositySubsolution_iff_ae_periodic hH hconv c hK).mpr ?_
      filter_upwards [hK.ae_differentiableAt, hae_mem] with z hd hz
      exact staticViscositySubsolution_le_zero_of_differentiableAt hw_sub hz hd
    have hmem : w ∈ periodicLipschitzSubsolutions H c := ⟨⟨K, hK⟩, hw_per, hglobal⟩
    have := le_periodicMetricSubsolution hH hmem x y
    rwa [hwy, sub_zero] at this

end PDEBase.HamiltonJacobi

end
