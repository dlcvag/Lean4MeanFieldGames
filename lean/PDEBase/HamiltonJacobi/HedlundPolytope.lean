/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HedlundPolytopeArith

/-!
# Theorem 8.7: effective Hamiltonians that are the support function of a polytope

This file proves Theorem 8.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-furtherconvex.tex`, lines 508–515, proof lines 517–639), the
generalization of the Hedlund example, following the book's proof:

1. (Step 1) a smooth periodic `a`, equal to `1/|q_i|` on closed orbits `y_i + ℝ q_i + ℤⁿ` that
   are pairwise disjoint because `n ≥ 3`, and a test function `φ_p` with `|p + Dφ_p| ≤ M(p) a`
   (`HedlundPolytopeTrig.lean`, `HedlundPolytopeBuild.lean`, `HedlundPolytopeArith.lean`);
2. (Step 2) `H̄(p) = max_i |p · q_i|`, the upper bound by the inf-max formula and the lower bound
   by integrating along an orbit (`HedlundPolytopeCore.lean`);
3. (Step 3) `max_i |p · q_i| = max_{q ∈ P} p · q`, here.

Where the book works with the vertices `±q_i` of `P`, we use all nonzero points of the finite
set `S` with `P = conv S`: the proof does not need the `q_i` to be vertices or non-parallel. The
test function is built from finite trigonometric sums rather than cut-offs of the distance to the
orbits, and the lower bound uses a smooth almost-optimal `φ` instead of a `C¹` corrector, so no
mollification is needed.

## Main declarations

* `PDEBase.HamiltonJacobi.exists_smooth_periodic_effectiveHamiltonian_polytope`
-/

set_option autoImplicit false

open Set
open scoped ContDiff RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

namespace HedlundPolytope

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- If `conv S` has nonempty interior, no nonzero `p` is orthogonal to all of `S`. -/
lemma exists_inner_ne_zero_of_interior {n : ℕ} {S : Set (E n)}
    (h : (interior (convexHull ℝ S)).Nonempty) {p : E n} (hp : p ≠ 0) :
    ∃ s ∈ S, ⟪p, s⟫ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : convexHull ℝ S ⊆ {z : E n | ⟪p, z⟫ = 0} := by
    refine convexHull_min (fun s hs => hcon s hs) ?_
    exact (Submodule.convex (LinearMap.ker (innerₛₗ ℝ p)))
  obtain ⟨x, hx⟩ := h
  have hxn : convexHull ℝ S ∈ nhds x := mem_interior_iff_mem_nhds.1 hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hxn
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hmem : x + (ε / (2 * ‖p‖)) • p ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp
    linarith
  have h1 := hsub (hball hmem)
  have h0 := hsub (interior_subset hx)
  simp only [mem_ofPred_eq] at h1 h0
  rw [inner_add_right, h0, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have : 0 < ε / (2 * ‖p‖) * ‖p‖ ^ 2 := by positivity
  linarith

/-- A uniform lower bound for the support function of a family spanning `ℝⁿ`. -/
lemma exists_supportFn_lower {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → E n) (hspan : ∀ p : E n, p ≠ 0 → ∃ i, ⟪p, q i⟫ ≠ 0) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ p : E n, θ * ‖p‖ ≤ supportFn q p := by
  set f : E n → ℝ := fun p => ∑ i, |⟪p, q i⟫| with hf
  have hfc : Continuous f :=
    continuous_finsetSum _ fun i _ => (continuous_id.inner continuous_const).abs
  have hsm : ∀ (c : ℝ) (p : E n), f (c • p) = |c| * f p := fun c p => by
    simp only [hf, inner_smul_left, abs_mul, Finset.mul_sum]
    simp
  have hne : (Metric.sphere (0 : E n) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  obtain ⟨p0, hp0, hmin⟩ := (isCompact_sphere (0 : E n) 1).exists_isMinOn hne hfc.continuousOn
  have hp0n : p0 ≠ 0 := by
    intro h; rw [h] at hp0; simp at hp0
  have hf0 : 0 < f p0 := by
    obtain ⟨i, hi⟩ := hspan p0 hp0n
    exact lt_of_lt_of_le (abs_pos.2 hi)
      (Finset.single_le_sum (f := fun i => |⟪p0, q i⟫|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨f p0 / Fintype.card ι, by positivity, fun p => ?_⟩
  have hfp : f p0 * ‖p‖ ≤ f p := by
    by_cases hp : p = 0
    · subst hp
      simp only [norm_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp
      have hsph : ‖p‖⁻¹ • p ∈ Metric.sphere (0 : E n) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hpn.ne']
      have := hmin hsph
      simp only [mem_ofPred_eq] at this
      have e : f p = ‖p‖ * f (‖p‖⁻¹ • p) := by
        have := hsm ‖p‖ (‖p‖⁻¹ • p)
        rw [smul_smul, mul_inv_cancel₀ hpn.ne', one_smul, abs_of_pos hpn] at this
        exact this
      rw [e]
      nlinarith
  have hsum : f p ≤ Fintype.card ι * supportFn q p := by
    have : ∀ i, |⟪p, q i⟫| ≤ supportFn q p := fun i => abs_inner_le_supportFn q p i
    calc f p ≤ ∑ _i : ι, supportFn q p := Finset.sum_le_sum fun i _ => this i
      _ = Fintype.card ι * supportFn q p := by simp
  rw [div_mul_eq_mul_div, div_le_iff₀ hcard]
  nlinarith

/-- Step 3 of the book's proof: `max_i |p · q_i| = max_{q ∈ P} p · q`. -/
lemma sSup_image_convexHull_eq {n : ℕ} {S : Set (E n)} {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → E n) (hqS : ∀ i, q i ∈ S) (hS : ∀ s ∈ S, s = 0 ∨ ∃ i, q i = s)
    (hsymm : ∀ z ∈ convexHull ℝ S, -z ∈ convexHull ℝ S)
    (hne : (convexHull ℝ S).Nonempty) (p : E n) :
    sSup ((fun z => ⟪p, z⟫) '' convexHull ℝ S) = supportFn q p := by
  have hM0 := supportFn_nonneg q p
  have hup : ∀ z ∈ convexHull ℝ S, ⟪p, z⟫ ≤ supportFn q p := by
    intro z hz
    have hconv : Convex ℝ {z : E n | ⟪p, z⟫ ≤ supportFn q p} :=
      convex_halfSpace_le ⟨fun x y => inner_add_right _ _ _, fun c x => inner_smul_right _ _ _⟩ _
    refine convexHull_min (fun s hs => ?_) hconv hz
    rcases hS s hs with h | ⟨i, hi⟩
    · simp [h, hM0]
    · simp only [mem_ofPred_eq, ← hi]
      exact (le_abs_self _).trans (abs_inner_le_supportFn q p i)
  have hbdd : BddAbove ((fun z => ⟪p, z⟫) '' convexHull ℝ S) :=
    ⟨supportFn q p, by rintro _ ⟨z, hz, rfl⟩; exact hup z hz⟩
  apply le_antisymm
  · exact csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hup z hz)
  · refine ciSup_le fun i => ?_
    have h1 : ⟪p, q i⟫ ≤ sSup ((fun z => ⟪p, z⟫) '' convexHull ℝ S) :=
      le_csSup hbdd ⟨q i, subset_convexHull ℝ S (hqS i), rfl⟩
    have h2 : -⟪p, q i⟫ ≤ sSup ((fun z => ⟪p, z⟫) '' convexHull ℝ S) := by
      have := le_csSup hbdd ⟨-q i, hsymm _ (subset_convexHull ℝ S (hqS i)), rfl⟩
      simpa [inner_neg_right] using this
    exact abs_le.2 ⟨by linarith, h1⟩

end HedlundPolytope

/-- **Theorem 8.7** (Tran, `thm:polytope`, `chapter-furtherconvex.tex`, lines 508–515): let
`n ≥ 3` and let `P ⊆ ℝⁿ` be a centrally symmetric polytope with rational vertices and nonempty
interior. Then there is a smooth `ℤⁿ`-periodic function `a : ℝⁿ → (0, ∞)` such that
`H(y, p) = |p| / a(y)` satisfies the standing assumptions of Chapter 4 and its effective
Hamiltonian is `H̄(p) = max_{q ∈ P} p · q` for all `p`.

A polytope with rational vertices is the convex hull of a finite set of rational vectors (its
vertices lie in any such set that has it as hull, and conversely the vertices of the hull of a
finite set `S` lie in `S`); `P = -P` is central symmetry about the origin. The maximum is written
`sSup`, a genuine maximum since `P` is compact and nonempty. The effective Hamiltonian is that of
`effectiveHamiltonian`, for which the assumptions of Chapter 4 are part of the conclusion. -/
theorem exists_smooth_periodic_effectiveHamiltonian_polytope {n : ℕ} (hn : 3 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_fin : S.Finite)
    (hS_rat : ∀ s ∈ S, ∀ i, ∃ r : ℚ, s i = r)
    (hP_symm : ∀ q ∈ convexHull ℝ S, -q ∈ convexHull ℝ S)
    (hP_int : (interior (convexHull ℝ S)).Nonempty) :
    ∃ a : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ a ∧ AnalysisBase.Domains.IsPeriodic a ∧
      (∀ y, 0 < a y) ∧
      ∃ hH : IsPeriodicCoerciveHamiltonian
          (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ / a y),
        ∀ p : EuclideanSpace ℝ (Fin n),
          effectiveHamiltonian hH p = sSup ((fun q => ⟪p, q⟫) '' convexHull ℝ S) := by
  classical
  let T : Finset (EuclideanSpace ℝ (Fin n)) := hS_fin.toFinset.filter (· ≠ 0)
  let q : T → EuclideanSpace ℝ (Fin n) := fun i => i.1
  have hqS : ∀ i, q i ∈ S := fun i => by
    have := (Finset.mem_filter.1 i.2).1
    simpa using this
  have hq0 : ∀ i, q i ≠ 0 := fun i => (Finset.mem_filter.1 i.2).2
  have hrat : ∀ i j, ∃ r : ℚ, q i j = r := fun i j => hS_rat _ (hqS i) j
  have hS : ∀ s ∈ S, s = 0 ∨ ∃ i, q i = s := fun s hs => by
    by_cases h0 : s = 0
    · exact Or.inl h0
    · exact Or.inr ⟨⟨s, Finset.mem_filter.2 ⟨by simpa using hs, h0⟩⟩, rfl⟩
  have hspan : ∀ p : EuclideanSpace ℝ (Fin n), p ≠ 0 → ∃ i, ⟪p, q i⟫ ≠ 0 := by
    intro p hp
    obtain ⟨s, hs, hne⟩ := HedlundPolytope.exists_inner_ne_zero_of_interior hP_int hp
    rcases hS s hs with h | ⟨i, hi⟩
    · simp [h] at hne
    · exact ⟨i, by rwa [hi]⟩
  have hn0 : 0 < n := by omega
  have hne : Nonempty T := by
    obtain ⟨i, -⟩ := hspan (EuclideanSpace.single ⟨0, hn0⟩ 1) (by simp)
    exact ⟨i⟩
  obtain ⟨θ, hθ0, hθ⟩ := HedlundPolytope.exists_supportFn_lower hn0 q hspan
  obtain ⟨D, hD⟩ := HedlundPolytope.exists_data hn q hq0 hrat
  have hθD : ∃ θ : ℝ, 0 < θ ∧ ∀ p : EuclideanSpace ℝ (Fin n), θ * ‖p‖ ≤
      HedlundPolytope.supportFn D.q p := by
    rw [hD]; exact ⟨θ, hθ0, hθ⟩
  obtain ⟨a, ha_smooth, ha_per, ha_pos, ⟨A, hA⟩, hline, hup⟩ := D.exists_build hθD
  have hqD : ∀ i, ∃ N : ℕ, 0 < N ∧ ∃ k : Fin n → ℤ,
      (N : ℝ) • D.q i = HedlundPolytope.latticePoint k := fun i => by
    rw [hD]; exact HedlundPolytope.exists_lattice_multiple (hrat i)
  obtain ⟨hH, hHeq⟩ := HedlundPolytope.effectiveHamiltonian_eq_of_hedlund D.q D.q_ne hqD
    ha_smooth.continuous ha_per ha_pos hA D.y₀ hline hup
  refine ⟨a, ha_smooth, ha_per, ha_pos, hH, fun p => ?_⟩
  rw [hHeq p, hD]
  exact (HedlundPolytope.sSup_image_convexHull_eq q hqS hS hP_symm
    (hP_int.mono interior_subset) p).symm

end PDEBase.HamiltonJacobi
