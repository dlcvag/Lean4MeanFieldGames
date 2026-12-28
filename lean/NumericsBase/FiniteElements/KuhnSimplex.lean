/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The Kuhn-Freudenthal simplices of the unit lattice

For a lattice point `c : Fin d → ℤ` and a permutation `σ` of the coordinates, the Kuhn-Freudenthal
simplex `kuhnSimplex c σ` is the convex hull of the `d + 1` points
`v₀ = c`, `v_{j+1} = v_j + e_{σ j}` (`kuhnVertex`). Equivalently it is the set `kuhnChamber c σ`
of points `z` with `z - c ∈ [0, 1]^d` whose fractional coordinates are sorted along `σ`:
`z_{σ 0} - c_{σ 0} ≥ z_{σ 1} - c_{σ 1} ≥ ⋯` (`kuhnSimplex_eq_chamber`). These are the closed
chambers of the hyperplanes `x_i ∈ ℤ`, `x_i - x_j ∈ ℤ`.

This file proves, at unit lattice spacing: the vertices are affinely independent, the simplex has
nonempty interior, every point of `[0, N]^d` lies in a simplex whose lattice point `c` lies in
`[0, N)^d`, and the interiors of two distinct simplices are disjoint (`kuhnOpen_unique`). The common
face property is in `KuhnFace.lean` and the meshes of the dyadic grids are in `MeshSequence.lean`.
-/

set_option autoImplicit false

open Filter Topology

namespace NumericsBase.FiniteElements

noncomputable section

variable {d : ℕ}

/-! ### Definitions -/

/-- The vertices of the Kuhn simplex of `(c, σ)`: `v_j = c + ∑_{l < j} e_{σ l}`, written
coordinatewise as `(v_j)_i = c_i + 1` if the position `σ⁻¹ i` of `i` is `< j`, and `c_i`
otherwise. -/
def kuhnVertex (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (j : Fin (d + 1)) : Fin d → ℝ :=
  fun i => (c i : ℝ) + if ((σ.symm i : Fin d) : ℕ) < (j : ℕ) then 1 else 0

/-- The Kuhn-Freudenthal simplex of `(c, σ)`. -/
def kuhnSimplex (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range (kuhnVertex c σ))

/-- The sorted-fractional-parts description of `kuhnSimplex c σ`. -/
def kuhnChamber (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) : Set (Fin d → ℝ) :=
  {z | (∀ i, 0 ≤ z i - c i ∧ z i - c i ≤ 1) ∧
    ∀ i i', σ.symm i ≤ σ.symm i' → z i' - c i' ≤ z i - c i}

/-- The strict version of `kuhnChamber`, which contains the interior of the chamber. -/
def kuhnOpen (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) : Set (Fin d → ℝ) :=
  {z | (∀ i, 0 < z i - c i ∧ z i - c i < 1) ∧
    ∀ i i', σ.symm i < σ.symm i' → z i' - c i' < z i - c i}

theorem kuhnVertex_zero (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    kuhnVertex c σ 0 = fun i => (c i : ℝ) := by
  funext i; simp [kuhnVertex]

/-- Consecutive vertices differ by a unit vector: `v_{j+1} = v_j + e_{σ j}`. -/
theorem kuhnVertex_succ (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    kuhnVertex c σ j.succ = kuhnVertex c σ j.castSucc + Pi.single (σ j) 1 := by
  funext i
  simp only [kuhnVertex, Pi.add_apply, Fin.val_succ, Fin.val_castSucc]
  by_cases h : σ.symm i = j
  · have : i = σ j := by rw [← h]; simp
    subst this
    simp [Pi.single_eq_same]
  · have h' : i ≠ σ j := fun e => h (by rw [e]; simp)
    have h2 : ((σ.symm i : Fin d) : ℕ) ≠ j := fun e => h (Fin.ext e)
    rw [Pi.single_eq_of_ne h']
    by_cases h3 : ((σ.symm i : Fin d) : ℕ) < j
    · have : ((σ.symm i : Fin d) : ℕ) < j + 1 := by omega
      simp [h3, this]
    · have : ¬ ((σ.symm i : Fin d) : ℕ) < j + 1 := by omega
      simp [h3, this]

/-! ### The chamber description -/

theorem convex_kuhnChamber (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    Convex ℝ (kuhnChamber c σ) := by
  intro x hx y hy s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  refine ⟨fun i => ?_, fun i i' h => ?_⟩
  · have h1 := hx.1 i
    have h2 := hy.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.2 h1.1), mul_nonneg ht (sub_nonneg.2 h2.1),
      mul_nonneg hs (sub_nonneg.2 h1.2), mul_nonneg ht (sub_nonneg.2 h2.2)]
  · have h1 := hx.2 i i' h
    have h2 := hy.2 i i' h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg hs (sub_nonneg.2 h1), mul_nonneg ht (sub_nonneg.2 h2)]

theorem kuhnVertex_mem_chamber (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (j : Fin (d + 1)) :
    kuhnVertex c σ j ∈ kuhnChamber c σ := by
  refine ⟨fun i => ?_, fun i i' h => ?_⟩
  · simp only [kuhnVertex, add_sub_cancel_left]
    split_ifs <;> norm_num
  · simp only [kuhnVertex, add_sub_cancel_left]
    by_cases h1 : ((σ.symm i' : Fin d) : ℕ) < (j : ℕ)
    · have : ((σ.symm i : Fin d) : ℕ) < (j : ℕ) := lt_of_le_of_lt h h1
      simp [h1, this]
    · simp only [h1, if_false]
      split_ifs <;> norm_num

/-- The weight sequence of a point of the chamber: `g 0 = 1` and `g (m + 1) = u_{σ m}`, `0` beyond
`d`, where `u = z - c`. -/
def kuhnSeq (u : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) : ℕ → ℝ
  | 0 => 1
  | m + 1 => if h : m < d then u (σ ⟨m, h⟩) else 0

theorem kuhnSeq_succ_of_lt {u : Fin d → ℝ} (σ : Equiv.Perm (Fin d)) {m : ℕ} (h : m < d) :
    kuhnSeq u σ (m + 1) = u (σ ⟨m, h⟩) := by
  simp [kuhnSeq, h]

theorem kuhnSeq_succ_symm {u : Fin d → ℝ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    kuhnSeq u σ (((σ.symm i : Fin d) : ℕ) + 1) = u i := by
  rw [kuhnSeq_succ_of_lt σ (σ.symm i).2]
  simp

theorem kuhnSeq_of_ge {u : Fin d → ℝ} (σ : Equiv.Perm (Fin d)) {m : ℕ} (h : d < m) :
    kuhnSeq u σ m = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [kuhnSeq]; omega

theorem kuhnSeq_nonneg_le_one {c : Fin d → ℤ} {σ : Equiv.Perm (Fin d)} {z : Fin d → ℝ}
    (hz : z ∈ kuhnChamber c σ) (m : ℕ) : 0 ≤ kuhnSeq (fun i => z i - c i) σ m ∧
      kuhnSeq (fun i => z i - c i) σ m ≤ 1 := by
  cases m with
  | zero => simp [kuhnSeq]
  | succ m =>
    by_cases h : m < d
    · rw [kuhnSeq_succ_of_lt σ h]; exact hz.1 _
    · simp [kuhnSeq, h]

theorem kuhnSeq_antitone {c : Fin d → ℤ} {σ : Equiv.Perm (Fin d)} {z : Fin d → ℝ}
    (hz : z ∈ kuhnChamber c σ) (m : ℕ) :
    kuhnSeq (fun i => z i - c i) σ (m + 1) ≤ kuhnSeq (fun i => z i - c i) σ m := by
  cases m with
  | zero =>
    by_cases h : 0 < d
    · rw [kuhnSeq_succ_of_lt σ h]; simpa [kuhnSeq] using (hz.1 _).2
    · simp [kuhnSeq, h]
  | succ m =>
    by_cases h : m + 1 < d
    · rw [kuhnSeq_succ_of_lt σ h, kuhnSeq_succ_of_lt σ (by omega)]
      apply hz.2
      simp
    · rw [kuhnSeq_of_ge σ (by omega : d < m + 1 + 1)]
      exact (kuhnSeq_nonneg_le_one hz _).1

/-- Telescoping: `∑_{j < n, p < j} (g j - g (j+1)) = g (p+1) - g n` if `p < n`, and `0`
otherwise. -/
theorem sum_range_ite_sub (g : ℕ → ℝ) (p n : ℕ) :
    ∑ j ∈ Finset.range n, (if p < j then g j - g (j + 1) else 0) =
      if p < n then g (p + 1) - g n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : p < n
    · have h2 : p < n + 1 := by omega
      simp [h1, h2]
    · by_cases h3 : p = n
      · subst h3; simp
      · have h4 : ¬ p < n + 1 := by omega
        simp [h1, h4]

/-- Barycentric decomposition of a point of the chamber, with the explicit weights
`w_j = g j - g (j+1)`. -/
theorem kuhnChamber_decomp {c : Fin d → ℤ} {σ : Equiv.Perm (Fin d)} {z : Fin d → ℝ}
    (hz : z ∈ kuhnChamber c σ) :
    (∀ j : Fin (d + 1), 0 ≤ kuhnSeq (fun i => z i - c i) σ j -
        kuhnSeq (fun i => z i - c i) σ ((j : ℕ) + 1)) ∧
    ∑ j : Fin (d + 1), (kuhnSeq (fun i => z i - c i) σ j -
        kuhnSeq (fun i => z i - c i) σ ((j : ℕ) + 1)) = 1 ∧
    ∑ j : Fin (d + 1), (kuhnSeq (fun i => z i - c i) σ j -
        kuhnSeq (fun i => z i - c i) σ ((j : ℕ) + 1)) • kuhnVertex c σ j = z := by
  set g := kuhnSeq (fun i => z i - c i) σ with hg
  have hgd : g (d + 1) = 0 := kuhnSeq_of_ge σ (by omega)
  have hg0 : g 0 = 1 := by simp [hg, kuhnSeq]
  have hsum : ∑ j : Fin (d + 1), (g j - g ((j : ℕ) + 1)) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => g j - g (j + 1)) (d + 1),
      Finset.sum_range_sub', hg0, hgd]; ring
  refine ⟨fun j => sub_nonneg.2 (kuhnSeq_antitone hz j), hsum, ?_⟩
  funext i
  have hfin : g (((σ.symm i : Fin d) : ℕ) + 1) = z i - c i := by
    rw [hg]; exact kuhnSeq_succ_symm σ i
  simp only [Finset.sum_apply, Pi.smul_apply, kuhnVertex, smul_eq_mul]
  have h1 : ∀ j : Fin (d + 1), (g j - g ((j : ℕ) + 1)) *
      ((c i : ℝ) + if ((σ.symm i : Fin d) : ℕ) < (j : ℕ) then 1 else 0) =
      (g j - g ((j : ℕ) + 1)) * (c i : ℝ) +
        (if ((σ.symm i : Fin d) : ℕ) < (j : ℕ) then g j - g ((j : ℕ) + 1) else 0) := by
    intro j; split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
    Fin.sum_univ_eq_sum_range (fun j => if ((σ.symm i : Fin d) : ℕ) < j then g j - g (j + 1) else 0)
      (d + 1), sum_range_ite_sub, if_pos (by have := (σ.symm i).2; omega), hgd, hfin]
  ring

theorem kuhnSimplex_eq_chamber (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    kuhnSimplex c σ = kuhnChamber c σ := by
  apply Set.Subset.antisymm
  · exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact kuhnVertex_mem_chamber c σ j)
      (convex_kuhnChamber c σ)
  · intro z hz
    obtain ⟨h0, h1, h2⟩ := kuhnChamber_decomp hz
    rw [← h2]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => h0 j) (by simpa using h1)
      (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)

/-! ### Affine independence and interior -/

theorem kuhnVertex_vectorSpan (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    vectorSpan ℝ (Set.range (kuhnVertex c σ)) = ⊤ := by
  rw [eq_top_iff]
  have hsingle : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈
      vectorSpan ℝ (Set.range (kuhnVertex c σ)) := by
    intro i
    have h := vsub_mem_vectorSpan ℝ (s := Set.range (kuhnVertex c σ))
      (Set.mem_range_self (σ.symm i).succ) (Set.mem_range_self (σ.symm i).castSucc)
    rw [kuhnVertex_succ] at h
    simpa using h
  intro x _
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : (Pi.single i (x i) : Fin d → ℝ) = x i • Pi.single i (1 : ℝ) := by
    rw [← Pi.single_smul]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (hsingle i)

theorem kuhnVertex_affineIndependent (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    AffineIndependent ℝ (kuhnVertex c σ) := by
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ (n := d) (by simp), kuhnVertex_vectorSpan]
  simp

theorem interior_kuhnSimplex_nonempty (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    (interior (kuhnSimplex c σ)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.2
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    (Set.range_nonempty _)]
  exact kuhnVertex_vectorSpan c σ

/-! ### Interiors -/

theorem exists_sub_smul_mem_of_mem_interior {S : Set (Fin d → ℝ)} {z : Fin d → ℝ}
    (hz : z ∈ interior S) (w : Fin d → ℝ) : ∃ ε : ℝ, 0 < ε ∧ z - ε • w ∈ S := by
  have h1 : S ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz
  have hc : Continuous fun t : ℝ => z - t • w := by fun_prop
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), z - t • w ∈ S := by
    have := hc.tendsto 0
    simp only [zero_smul, sub_zero] at this
    exact this.eventually h1
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨δ / 2, by positivity, h3 ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

theorem interior_kuhnChamber_subset (c : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    interior (kuhnChamber c σ) ⊆ kuhnOpen c σ := by
  intro z hz
  refine ⟨fun i => ⟨?_, ?_⟩, fun i i' h => ?_⟩
  · obtain ⟨ε, hε, hm⟩ := exists_sub_smul_mem_of_mem_interior hz (Pi.single i 1)
    have := (hm.1 i).1
    simp at this
    linarith
  · obtain ⟨ε, hε, hm⟩ := exists_sub_smul_mem_of_mem_interior hz (-Pi.single i 1)
    have := (hm.1 i).2
    simp at this
    linarith
  · have hne : i ≠ i' := fun e => by rw [e] at h; exact lt_irrefl _ h
    obtain ⟨ε, hε, hm⟩ :=
      exists_sub_smul_mem_of_mem_interior hz (Pi.single i 1 - Pi.single i' 1)
    have := hm.2 i i' h.le
    simp [hne, hne.symm] at this
    linarith

theorem kuhnOpen_unique {c c' : Fin d → ℤ} {σ σ' : Equiv.Perm (Fin d)} {z : Fin d → ℝ}
    (h : z ∈ kuhnOpen c σ) (h' : z ∈ kuhnOpen c' σ') : c = c' ∧ σ = σ' := by
  have hc : c = c' := by
    funext i
    have e1 : c i = ⌊z i⌋ :=
      (Int.floor_eq_iff.2 ⟨by linarith [(h.1 i).1], by linarith [(h.1 i).2]⟩).symm
    have e2 : c' i = ⌊z i⌋ :=
      (Int.floor_eq_iff.2 ⟨by linarith [(h'.1 i).1], by linarith [(h'.1 i).2]⟩).symm
    rw [e1, e2]
  subst hc
  refine ⟨rfl, ?_⟩
  have key : ∀ i i', σ.symm i < σ.symm i' ↔ σ'.symm i < σ'.symm i' := by
    intro i i'
    constructor
    · intro hlt
      rcases lt_trichotomy (σ'.symm i) (σ'.symm i') with h1 | h1 | h1
      · exact h1
      · have : i = i' := σ'.symm.injective h1
        subst this; exact absurd hlt (lt_irrefl _)
      · have := h'.2 i' i h1
        have := h.2 i i' hlt
        linarith
    · intro hlt
      rcases lt_trichotomy (σ.symm i) (σ.symm i') with h1 | h1 | h1
      · exact h1
      · have : i = i' := σ.symm.injective h1
        subst this; exact absurd hlt (lt_irrefl _)
      · have := h.2 i' i h1
        have := h'.2 i i' hlt
        linarith
  have hmono : StrictMono (fun l : Fin d => σ'.symm (σ l)) := by
    intro a b hab
    have := (key (σ a) (σ b)).1 (by simpa using hab)
    exact this
  have hid := hmono.eq_id
  refine Equiv.ext fun l => ?_
  have h1 : σ'.symm (σ l) = l := congrFun hid l
  calc (σ l : Fin d) = σ' (σ'.symm (σ l)) := by simp
    _ = σ' l := by rw [h1]

end

end NumericsBase.FiniteElements
