/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate
import AnalysisBase.Convex.FenchelRockafellarCore

/-!
# Fenchel–Rockafellar Duality

This module proves Fenchel–Rockafellar duality with a continuous linear operator `A : E →L[ℝ] F`
and its supporting perturbation and qualification lemmas:

* `AnalysisBase.Convex.weak_duality`: weak duality for proper functions `f, g` and bounded linear
  operator `A`.
* `AnalysisBase.Convex.perturbation_conjugate`: the conjugate of the perturbation value function
  `V(z) = ⨅ x, f x + g (A x + z)` is `conjugate f (-(q.comp A)) + conjugate g q`.
* `AnalysisBase.Convex.perturbation_proper_convex_supported`: under the continuity qualification
  condition and finite primal lower bound, the perturbation function `V` is proper, convex on its
  effective domain, and subdifferentiable at `0`.
* `AnalysisBase.Convex.continuity_qualification_iff`: equivalence between continuity of `g` at a
  feasible point `A x` and `A x ∈ interior {y | g y < ⊤}` when `g` is proper, convex, and lower
  semicontinuous on a Banach space `F`.
* `AnalysisBase.Convex.fenchel_rockafellar`: Fenchel–Rockafellar strong duality and dual attainment.
-/

open Filter Topology Set
open scoped NNReal

namespace AnalysisBase.Convex

/-! ### Weak duality -/

/-- **Weak duality.** For proper `f, g` and bounded linear `A`, every dual objective is at most
every primal objective, and the dual supremum is at most the primal infimum. -/
theorem weak_duality {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) :
    (∀ x : E, ∀ q : StrongDual ℝ F,
      -conjugate f (-(q.comp A)) - conjugate g q ≤ f x + g (A x)) ∧
    (⨆ q : StrongDual ℝ F, -conjugate f (-(q.comp A)) - conjugate g q) ≤
      ⨅ x : E, f x + g (A x) :=
  fenchel_weak_duality f g hf hg A

/-! ### Conjugate of the perturbation function -/

/-- **Conjugate of the perturbation function.** For proper `f, g` and bounded linear `A`, the
conjugate of `V(z) = ⨅ x, f x + g (A x + z)` is `conjugate f (-(q.comp A)) + conjugate g q`. -/
theorem perturbation_conjugate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (q : StrongDual ℝ F) :
    conjugate (fun z : F => ⨅ x : E, f x + g (A x + z)) q =
      conjugate f (-(q.comp A)) + conjugate g q :=
  fenchel_perturbation_conjugate f g hf hg A q

/-! ### Perturbation properness, convexity, and subgradient at zero -/

/-- **Perturbation properness, convexity, and subgradient at zero.** Under the continuity
qualification condition and `⊥ < ⨅ x, f x + g (A x)`, the perturbation function
`V(z) = ⨅ x, f x + g (A x + z)` is proper, convex on `{z | V z < ⊤}`, and has a continuous
linear subgradient at `0`. -/
theorem perturbation_proper_convex_supported {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
    let V := fun z : F => ⨅ x : E, f x + g (A x + z)
    IsProper V ∧ ConvexOn ℝ {z | V z < ⊤} (fun z => (V z).toReal) ∧
      (subdifferential V 0).Nonempty :=
  fenchel_perturbation_proper_convex_supported f g hf hg hfc hgc A hCQ hP

/-! ### Continuity qualification equivalence -/

/-- **Qualification condition.** For proper `f` and proper, convex, lower semicontinuous `g` on a
Banach space `F`, the continuity qualification condition is equivalent to the existence of `x` in
the effective domain of `f` with `A x ∈ interior {y | g y < ⊤}`. -/
theorem continuity_qualification_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hgconv : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hgl : LowerSemicontinuous g) (A : E →L[ℝ] F) :
    (∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x)) ↔
      ∃ x, f x < ⊤ ∧ A x ∈ interior {y | g y < ⊤} := by
  have _ := hf
  constructor
  · rintro ⟨x, hfx, hgx, hcont⟩
    refine ⟨x, hfx, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact hcont.eventually (eventually_lt_nhds hgx)
  · rintro ⟨x, hfx, hAx⟩
    let U : Set F := interior {y | g y < ⊤}
    have hU_open : IsOpen U := isOpen_interior
    have hU_ne : U.Nonempty := ⟨A x, hAx⟩
    have : Nonempty U := hU_ne.to_subtype
    have hU_conv : Convex ℝ U := hgconv.1.interior
    have hgU : ConvexOn ℝ U (fun y => (g y).toReal) := hgconv.subset interior_subset hU_conv
    have : BaireSpace U := hU_open.baireSpace
    let D : ℕ → Set U := fun n => {y : U | g y.1 ≤ (n : EReal)}
    have hD_closed : ∀ n, IsClosed (D n) := fun n =>
      (hgl.comp continuous_subtype_val).isClosed_preimage (n : EReal)
    have hD_cover : (⋃ n, D n) = univ := by
      ext y
      simp only [mem_iUnion, mem_ofPred_eq, D, mem_univ, iff_true]
      have hy_top : g y.1 < ⊤ := interior_subset (s := {z | g z < ⊤}) y.2
      lift g y.1 to ℝ using ⟨hy_top.ne, hg.1 y.1⟩ with r hr
      refine ⟨⌈r⌉₊, ?_⟩
      exact EReal.coe_le_coe_iff.mpr (Nat.le_ceil r)
    have h_not_all_nd : ∃ n, ¬ IsNowhereDense (D n) := by
      by_contra! h_nd
      have h_empty := interior_iUnion_of_isClosed hD_closed h_nd
      rw [hD_cover, interior_univ] at h_empty
      exact univ_nonempty.ne_empty h_empty
    obtain ⟨n, hn⟩ := h_not_all_nd
    rw [IsNowhereDense, (hD_closed n).closure_eq] at hn
    obtain ⟨y₀, hy₀⟩ := nonempty_iff_ne_empty.mpr hn
    have h_nhds_sub : D n ∈ 𝓝 y₀ := mem_interior_iff_mem_nhds.mp hy₀
    rw [nhds_subtype_eq_comap, mem_comap] at h_nhds_sub
    obtain ⟨W, hW_nhds, hW_sub⟩ := h_nhds_sub
    have h_bdd : IsBoundedUnder (· ≤ ·) (𝓝 (y₀ : F)) (fun y => (g y).toReal) := by
      refine ⟨n, eventually_map.mpr ?_⟩
      filter_upwards [hW_nhds, hU_open.mem_nhds y₀.2] with z hzW hzU
      have hzD : (⟨z, hzU⟩ : U) ∈ D n := hW_sub hzW
      have hz_top : g z < ⊤ := interior_subset (s := {w | g w < ⊤}) hzU
      lift g z to ℝ using ⟨hz_top.ne, hg.1 z⟩ with r hr
      have h_le : (r : EReal) ≤ (n : EReal) := by simpa [D, ← hr] using hzD
      simpa using EReal.coe_le_coe_iff.mp h_le
    have h_tfae :
        (∃ y₀ ∈ U, IsBoundedUnder (· ≤ ·) (𝓝 y₀) (fun y => (g y).toReal)) ↔
          ContinuousOn (fun y => (g y).toReal) U :=
      (hgU.continuousOn_tfae hU_open hU_ne).out 4 2
    have h_contOn : ContinuousOn (fun y => (g y).toReal) U :=
      h_tfae.mp ⟨y₀.1, y₀.2, h_bdd⟩
    have h_contAt_real : ContinuousAt (fun y => (g y).toReal) (A x) :=
      h_contOn.continuousAt (hU_open.mem_nhds hAx)
    have h_contAt_coe : ContinuousAt (fun y : F => ((g y).toReal : EReal)) (A x) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.comp h_contAt_real
    have h_ev_eq : (fun y : F => ((g y).toReal : EReal)) =ᶠ[𝓝 (A x)] g := by
      filter_upwards [hU_open.mem_nhds hAx] with z hzU
      exact EReal.coe_toReal (interior_subset (s := {w | g w < ⊤}) hzU).ne (hg.1 z)
    exact ⟨x, hfx, interior_subset (s := {w | g w < ⊤}) hAx, h_contAt_coe.congr h_ev_eq⟩

/-! ### Fenchel–Rockafellar strong duality -/

/-- **Fenchel–Rockafellar duality.** Under the continuity qualification condition and
`⊥ < ⨅ x, f x + g (A x)`, the primal infimum is finite, equals the dual supremum, and the dual
problem admits a maximizer `q` with both conjugates finite. -/
theorem fenchel_rockafellar {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
    ∃ (r : ℝ) (q : StrongDual ℝ F),
      (⨅ x, f x + g (A x)) = (r : EReal) ∧
      conjugate f (-(q.comp A)) < ⊤ ∧ conjugate g q < ⊤ ∧
      -conjugate f (-(q.comp A)) - conjugate g q = (r : EReal) ∧
      (∀ q' : StrongDual ℝ F,
        -conjugate f (-(q'.comp A)) - conjugate g q' ≤ (r : EReal)) ∧
      (⨆ q' : StrongDual ℝ F,
        -conjugate f (-(q'.comp A)) - conjugate g q') = (r : EReal) :=
  fenchel_rockafellar_of_continuousAt f g hf hg hfc hgc A hCQ hP

end AnalysisBase.Convex
