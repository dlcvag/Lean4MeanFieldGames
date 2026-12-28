/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Countable Hilbert bases of separable Hilbert spaces

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Theorem 5.11 (p. 143): every separable Hilbert space has a (countable) orthonormal basis.

An orthonormal basis, in Brezis's sense, is a finite or infinite sequence `(eₙ)` with
`|eₙ| = 1`, `(eₘ, eₙ) = 0` for `m ≠ n`, whose linear span is dense. Here the sequence is indexed
by a subset `S ⊆ ℕ` (a finite sequence being the case `S = {0, …, n - 1}`).

Mathlib proves that every Hilbert space has a Hilbert basis indexed by a set of vectors
(`exists_hilbertBasis`); the content added here is that, when the space is separable, that index
set is countable.
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

/-- In a separable inner product space, a set of unit vectors that are pairwise orthogonal is
countable: distinct members are at distance `√2 > 1`, so each can be assigned a point of a
countable dense set within distance `1/2`, injectively. -/
theorem countable_of_orthonormal_set {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [TopologicalSpace.SeparableSpace H] {w : Set H}
    (hw : Orthonormal 𝕜 ((↑) : w → H)) : w.Countable := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hnear : ∀ x : H, ∃ d ∈ D, dist x d < 1 / 2 := fun x => by
    have := hDd.exists_dist_lt x (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨d, hd, hdist⟩ := this
    exact ⟨d, hd, hdist⟩
  choose f hfD hfd using hnear
  have hinj : Set.InjOn f w := by
    intro x hx y hy hxy
    by_contra hne
    have h2 : ‖x - y‖ ^ 2 = 2 := by
      have hxy0 : ⟪x, y⟫_𝕜 = 0 := hw.2 (i := ⟨x, hx⟩) (j := ⟨y, hy⟩)
        (fun h => hne (congrArg Subtype.val h))
      have hx1 : ‖x‖ = 1 := hw.1 ⟨x, hx⟩
      have hy1 : ‖y‖ = 1 := hw.1 ⟨y, hy⟩
      rw [norm_sub_sq (𝕜 := 𝕜), hxy0, hx1, hy1]
      norm_num
    have h3 : 1 < ‖x - y‖ := by
      by_contra h
      rw [not_lt] at h
      nlinarith [norm_nonneg (x - y)]
    have : dist x y < 1 := by
      calc dist x y ≤ dist x (f x) + dist (f x) y := dist_triangle _ _ _
        _ = dist x (f x) + dist y (f y) := by rw [hxy, dist_comm (f y) y]
        _ < 1 := by linarith [hfd x, hfd y]
    rw [dist_eq_norm] at this
    linarith
  exact Set.MapsTo.countable_of_injOn (fun x _ => hfD x) hinj hDc

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Brezis, Theorem 5.11 (p. 143): every separable Hilbert space `H` has an orthonormal basis,
that is, a finite or infinite sequence `(eₙ)` of unit vectors, pairwise orthogonal, whose linear
span is dense. The sequence is indexed by a subset `S ⊆ ℕ`.

The statement is for a Hilbert space over `𝕜 = ℝ` or `ℂ` (the book proves it for `ℝ`, and
Section 11.4 says the complex case is unchanged). Rests on Mathlib's `exists_hilbertBasis`;
countability of the index set is `countable_of_orthonormal_set`. -/
theorem exists_countable_orthonormal_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    ∃ (S : Set ℕ) (e : S → H), Orthonormal 𝕜 e ∧
      (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤ := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis 𝕜 H
  have hon : Orthonormal 𝕜 ((↑) : w → H) := hb ▸ b.orthonormal
  have hcount : w.Countable := countable_of_orthonormal_set hon
  have : Countable w := hcount.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat w
  let σ : w ≃ Set.range g := Equiv.ofInjective g hg
  refine ⟨Set.range g, fun s => (σ.symm s : H), ?_, ?_⟩
  · exact hon.comp σ.symm σ.symm.injective
  · have hrange : Set.range (fun s : Set.range g => (σ.symm s : H)) = Set.range ((↑) : w → H) := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨σ.symm s, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨σ a, by simp⟩
    rw [hrange, ← hb]
    exact b.dense_span

end AnalysisBase.FunctionalAnalysis
