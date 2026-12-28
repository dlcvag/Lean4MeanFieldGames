/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.KuhnSimplex

/-!
# Faces and refinement of the Kuhn-Freudenthal simplices

For two Kuhn simplices `kuhnSimplex c σ` and `kuhnSimplex c' σ'` of the unit lattice:

* `kuhnSimplex_inter_eq_convexHull`: they meet in the convex hull of their common vertices.
  The proof uses the "level vertices" `kuhnLevel z t i = ⌊z_i - t⌋ + 1`, `t ∈ (0, 1]`, of a point
  `z`: a point of `kuhnSimplex c σ` is the convex combination of those vertices of the simplex that
  occur as a level vertex, and these level vertices do not depend on the simplex containing `z`.
* `frontier_kuhnSimplex_inter_frontier`: for distinct `(c, σ) ≠ (c', σ')` the intersection of the
  two frontiers is that same hull, which is the form of the `conforming` field of `Mesh`.
* `exists_kuhnChamber_double_subset`: every simplex of the grid of spacing `1 / 2` lies in a
  simplex of the grid of spacing `1` (the refinement step of nestedness).
-/

set_option autoImplicit false

namespace NumericsBase.FiniteElements

noncomputable section

variable {d : ℕ}

/-! ### Level vertices -/

/-- The level vertex of `z` at height `t`: `(⌊z_i - t⌋ + 1)_i`. -/
def kuhnLevel (z : Fin d → ℝ) (t : ℝ) : Fin d → ℤ := fun i => ⌊z i - t⌋ + 1

theorem kuhnSeq_antitone' {c : Fin d → ℤ} {σ : Equiv.Perm (Fin d)} {z : Fin d → ℝ}
    (hz : z ∈ kuhnChamber c σ) : Antitone (kuhnSeq (fun i => z i - c i) σ) :=
  antitone_nat_of_succ_le (kuhnSeq_antitone hz)

/-- A vertex of positive weight in the decomposition of `z` is a level vertex of `z`. -/
theorem exists_kuhnLevel_eq_vertex {c : Fin d → ℤ} {σ : Equiv.Perm (Fin d)} {z : Fin d → ℝ}
    (hz : z ∈ kuhnChamber c σ) (j : Fin (d + 1))
    (hj : 0 < kuhnSeq (fun i => z i - c i) σ j - kuhnSeq (fun i => z i - c i) σ ((j : ℕ) + 1)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ i, (kuhnLevel z t i : ℝ) = kuhnVertex c σ j i := by
  set g := kuhnSeq (fun i => z i - c i) σ with hg
  have hanti : Antitone g := kuhnSeq_antitone' hz
  have hb : ∀ m, 0 ≤ g m ∧ g m ≤ 1 := kuhnSeq_nonneg_le_one hz
  refine ⟨g j, by linarith [(hb ((j : ℕ) + 1)).1], (hb _).2, fun i => ?_⟩
  have hu : z i - c i = g (((σ.symm i : Fin d) : ℕ) + 1) := by
    rw [hg]; exact (kuhnSeq_succ_symm (u := fun i => z i - c i) σ i).symm
  have hu1 := hz.1 i
  simp only [kuhnLevel, kuhnVertex]
  by_cases hp : ((σ.symm i : Fin d) : ℕ) < (j : ℕ)
  · have h1 : g j ≤ z i - c i := by
      rw [hu]; exact hanti (by omega)
    have h2 : ⌊z i - g j⌋ = c i := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith [(hb j).1, hj, (hb ((j : ℕ) + 1)).1]
    simp [hp, h2]
  · have h1 : z i - c i ≤ g ((j : ℕ) + 1) := by
      rw [hu]; exact hanti (by omega)
    have h2 : ⌊z i - g j⌋ = c i - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [(hb j).2, hj, (hb ((j : ℕ) + 1)).1]
    simp [hp, h2]

/-- Every level vertex of a point of a Kuhn simplex is a vertex of that simplex. -/
theorem exists_kuhnVertex_eq_kuhnLevel {c : Fin d → ℤ} {σ : Equiv.Perm (Fin d)} {z : Fin d → ℝ}
    (hz : z ∈ kuhnChamber c σ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ j : Fin (d + 1), ∀ i, (kuhnLevel z t i : ℝ) = kuhnVertex c σ j i := by
  classical
  set D : Finset (Fin d) := Finset.univ.filter fun l => t ≤ z (σ l) - c (σ l) with hD
  have hcard : D.card < d + 1 := by
    have := Finset.card_le_univ D
    simp only [Fintype.card_fin] at this
    omega
  refine ⟨⟨D.card, hcard⟩, fun i => ?_⟩
  have key : t ≤ z i - c i ↔ ((σ.symm i : Fin d) : ℕ) < D.card := by
    set l := σ.symm i with hl
    have hi : i = σ l := by simp [hl]
    constructor
    · intro h
      have hsub : Finset.Iic l ⊆ D := by
        intro l'' hl''
        rw [Finset.mem_Iic] at hl''
        rw [hD, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := hz.2 (σ l'') (σ l) (by simpa using hl'')
        rw [hi] at h
        linarith
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro h
      by_contra hcon
      push Not at hcon
      have hsub : D ⊆ Finset.Iio l := by
        intro l'' hl''
        rw [hD, Finset.mem_filter] at hl''
        rw [Finset.mem_Iio]
        by_contra hge
        push Not at hge
        have := hz.2 (σ l) (σ l'') (by simpa using hge)
        rw [hi] at hcon
        linarith [hl''.2]
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  simp only [kuhnLevel, kuhnVertex]
  by_cases h : t ≤ z i - c i
  · have h2 : ⌊z i - t⌋ = c i := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith [(hz.1 i).2]
    simp [key.1 h, h2]
  · have hn : ¬ ((σ.symm i : Fin d) : ℕ) < D.card := fun h' => h (key.2 h')
    have h2 : ⌊z i - t⌋ = c i - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [(hz.1 i).1, not_le.1 h]
    simp [hn, h2]

/-! ### Intersections -/

theorem kuhnChamber_inter_subset (c c' : Fin d → ℤ) (σ σ' : Equiv.Perm (Fin d)) :
    kuhnChamber c σ ∩ kuhnChamber c' σ' ⊆
      convexHull ℝ (Set.range (kuhnVertex c σ) ∩ Set.range (kuhnVertex c' σ')) := by
  classical
  rintro z ⟨hz, hz'⟩
  obtain ⟨h0, h1, h2⟩ := kuhnChamber_decomp hz
  set w : Fin (d + 1) → ℝ := fun j => kuhnSeq (fun i => z i - c i) σ j -
    kuhnSeq (fun i => z i - c i) σ ((j : ℕ) + 1) with hw
  set s : Finset (Fin (d + 1)) := Finset.univ.filter fun j => 0 < w j with hs
  have hsw : ∑ j ∈ s, w j = 1 := by
    rw [hs, Finset.sum_filter_of_ne, h1]
    intro j _ hj
    exact lt_of_le_of_ne (h0 j) (Ne.symm hj)
  have hsv : ∑ j ∈ s, w j • kuhnVertex c σ j = z := by
    rw [hs, Finset.sum_filter_of_ne, h2]
    intro j _ hj
    have : w j ≠ 0 := fun e => hj (by rw [e, zero_smul])
    exact lt_of_le_of_ne (h0 j) (Ne.symm this)
  rw [← hsv]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => h0 j) hsw fun j hjs => ?_
  apply subset_convexHull
  refine ⟨⟨j, rfl⟩, ?_⟩
  have hpos : 0 < w j := (Finset.mem_filter.1 hjs).2
  obtain ⟨t, ht0, ht1, hv⟩ := exists_kuhnLevel_eq_vertex hz j hpos
  obtain ⟨j', hj'⟩ := exists_kuhnVertex_eq_kuhnLevel hz' ht0 ht1
  refine ⟨j', ?_⟩
  funext i
  rw [← hj' i, hv i]

/-- Two Kuhn simplices meet in the convex hull of their common vertices. -/
theorem kuhnSimplex_inter_eq_convexHull (c c' : Fin d → ℤ) (σ σ' : Equiv.Perm (Fin d)) :
    kuhnSimplex c σ ∩ kuhnSimplex c' σ' =
      convexHull ℝ (Set.range (kuhnVertex c σ) ∩ Set.range (kuhnVertex c' σ')) := by
  apply Set.Subset.antisymm
  · rw [kuhnSimplex_eq_chamber, kuhnSimplex_eq_chamber]
    exact kuhnChamber_inter_subset c c' σ σ'
  · exact Set.subset_inter
      ((convexHull_mono Set.inter_subset_left)) ((convexHull_mono Set.inter_subset_right))

theorem isClosed_kuhnSimplex (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    IsClosed (kuhnSimplex c σ) :=
  ((Set.finite_range _).isCompact_convexHull ℝ).isClosed

theorem convex_kuhnSimplex (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    Convex ℝ (kuhnSimplex c σ) := convex_convexHull ℝ _

theorem closure_interior_kuhnSimplex (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    closure (interior (kuhnSimplex c σ)) = kuhnSimplex c σ := by
  rw [(convex_kuhnSimplex c σ).closure_interior_eq_closure_of_nonempty_interior
    (interior_kuhnSimplex_nonempty c σ), (isClosed_kuhnSimplex c σ).closure_eq]

/-- A point of a Kuhn simplex that is an interior point of another one lies in the same one. -/
theorem eq_of_mem_kuhnSimplex_of_mem_interior {c c' : Fin d → ℤ} {σ σ' : Equiv.Perm (Fin d)}
    {x : Fin d → ℝ} (hx : x ∈ kuhnSimplex c σ) (hx' : x ∈ interior (kuhnSimplex c' σ')) :
    c = c' ∧ σ = σ' := by
  have hx1 : x ∈ closure (interior (kuhnSimplex c σ)) := by
    rw [closure_interior_kuhnSimplex]; exact hx
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx1 _ isOpen_interior hx'
  rw [kuhnSimplex_eq_chamber] at hy1 hy2
  exact kuhnOpen_unique (interior_kuhnChamber_subset c σ hy2)
    (interior_kuhnChamber_subset c' σ' hy1)

/-- **Conformity.** For distinct Kuhn simplices, the intersection of the frontiers is the convex
hull of the common vertices. -/
theorem frontier_kuhnSimplex_inter_frontier {c c' : Fin d → ℤ} {σ σ' : Equiv.Perm (Fin d)}
    (h : ¬ (c = c' ∧ σ = σ')) :
    frontier (kuhnSimplex c σ) ∩ frontier (kuhnSimplex c' σ') =
      convexHull ℝ (Set.range (kuhnVertex c σ) ∩ Set.range (kuhnVertex c' σ')) := by
  rw [← kuhnSimplex_inter_eq_convexHull]
  apply Set.Subset.antisymm
  · exact Set.inter_subset_inter
      (frontier_subset_closure.trans (isClosed_kuhnSimplex c σ).closure_eq.subset)
      (frontier_subset_closure.trans (isClosed_kuhnSimplex c' σ').closure_eq.subset)
  · rintro x ⟨hx, hx'⟩
    refine ⟨⟨(isClosed_kuhnSimplex c σ).closure_eq.symm ▸ subset_closure hx, fun hi => h ?_⟩,
      ⟨(isClosed_kuhnSimplex c' σ').closure_eq.symm ▸ subset_closure hx', fun hi => h ?_⟩⟩
    · have r := eq_of_mem_kuhnSimplex_of_mem_interior hx' hi
      exact ⟨r.1.symm, r.2.symm⟩
    · exact eq_of_mem_kuhnSimplex_of_mem_interior hx hi

/-! ### Refinement -/

/-- Every simplex of the grid of spacing `1 / 2` lies in a simplex of the grid of spacing `1`,
whose lattice point is `⌊c' / 2⌋`. -/
theorem exists_kuhnChamber_double_subset (c' : Fin d → ℤ) (σ' : Equiv.Perm (Fin d)) :
    ∃ σ : Equiv.Perm (Fin d), ∀ z : Fin d → ℝ, (2 : ℝ) • z ∈ kuhnChamber c' σ' →
      z ∈ kuhnChamber (fun i => c' i / 2) σ := by
  classical
  let key : Fin d → ℕ := fun i =>
    if c' i % 2 = 1 then (σ'.symm i : ℕ) else d + (σ'.symm i : ℕ)
  refine ⟨Tuple.sort key, fun z hz => ?_⟩
  have hb : ∀ i, ((c' i : ℝ) = 2 * ((c' i / 2 : ℤ) : ℝ) + ((c' i % 2 : ℤ) : ℝ)) := by
    intro i
    have : c' i = 2 * (c' i / 2) + c' i % 2 := by omega
    exact_mod_cast this
  have hb2 : ∀ i, c' i % 2 = 0 ∨ c' i % 2 = 1 := fun i => Int.emod_two_eq_zero_or_one _
  have hz1 : ∀ i, 0 ≤ 2 * z i - c' i ∧ 2 * z i - c' i ≤ 1 := fun i => by
    simpa using hz.1 i
  have hz2 : ∀ i i', σ'.symm i ≤ σ'.symm i' → 2 * z i' - c' i' ≤ 2 * z i - c' i := fun i i' h => by
    simpa using hz.2 i i' h
  refine ⟨fun i => ?_, fun i i' h => ?_⟩
  · rcases hb2 i with h0 | h0 <;> have := hb i <;> rw [h0] at this <;> push_cast at this <;>
      constructor <;> linarith [hz1 i]
  · have hk : key i ≤ key i' := by
      have := Tuple.monotone_sort key h
      simpa using this
    have hi := hb i
    have hi' := hb i'
    have hz1i := hz1 i
    have hz1i' := hz1 i'
    rcases hb2 i with h0 | h0 <;> rcases hb2 i' with h0' | h0'
    · have e0 : ¬ (c' i % 2 = 1) := by omega
      have e0' : ¬ (c' i' % 2 = 1) := by omega
      have hs : σ'.symm i ≤ σ'.symm i' := by
        simp only [key, if_neg e0, if_neg e0'] at hk
        omega
      have := hz2 i i' hs
      rw [h0] at hi; rw [h0'] at hi'
      push_cast at hi hi'
      linarith
    · exfalso
      have e0 : ¬ (c' i % 2 = 1) := by omega
      simp only [key, if_neg e0, if_pos h0'] at hk
      have := (σ'.symm i').2
      omega
    · rw [h0] at hi; rw [h0'] at hi'
      push_cast at hi hi'
      linarith
    · have hs : σ'.symm i ≤ σ'.symm i' := by
        simp only [key, if_pos h0, if_pos h0'] at hk
        omega
      have := hz2 i i' hs
      rw [h0] at hi; rw [h0'] at hi'
      push_cast at hi hi'
      linarith

end

end NumericsBase.FiniteElements
