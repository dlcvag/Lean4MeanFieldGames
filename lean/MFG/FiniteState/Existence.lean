/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.VariationalInequality
import MFG.FiniteState.Kolmogorov

/-!
# Existence of Finite-State Equilibria via Monotone Variational Inequalities and Contractions

This module proves Group 5 of the finite-state mean-field game library:

* `MFG.FiniteState.exists_probSimplex_variational_equilibrium`: existence of a strong variational
  inequality equilibrium on `ProbSimplex ι` for any continuous Lasry–Lions monotone operator, proved
  directly from `AnalysisBase.Monotone.exists_weak_vi_convexHull` and
  `AnalysisBase.Monotone.strong_vi_of_weak_vi` without requiring Brouwer's fixed-point theorem.
* `MFG.FiniteState.existsUnique_probSimplex_variational_equilibrium_of_strictMono`: existence and
  uniqueness of the simplex variational equilibrium under strict Lasry–Lions monotonicity.
* `MFG.FiniteState.existsUnique_probSimplex_fixedPoint_of_contractingWith`: existence and uniqueness
  of a fixed-point equilibrium on `ProbSimplex ι` for a contractive best-response / forward-backward
  map via Banach's contraction mapping theorem on the complete subspace `ProbSimplex ι`.

## References

* R. Ferreira, D. A. Gomes, and M. Üçer, *Existence of solutions to stationary mean-field games
  via monotone operators* (2025), §2.4, Theorem 2.16 and Remark 2.17, printed pp. 11–12.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  J. Math. Pures Appl. (9) **93**(2) (2010), §2.1, Theorem 1, pp. 312–313.
* D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016), Chapter 10, §10.1, printed pp. 91–94.
-/

open scoped BigOperators Topology
open Set MFG.FiniteState

namespace MFG.FiniteState

private lemma probSimplex_eq_convexHull_vertices (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ProbSimplex ι = convexHull ℝ ↑(Finset.univ.image fun i : ι => Pi.single i (1 : ℝ)) := by
  set V : Finset (ι → ℝ) := Finset.univ.image fun i : ι => Pi.single i (1 : ℝ)
  refine Subset.antisymm ?_ ?_
  · intro m hm
    have hm_eq : m = ∑ i : ι, m i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [hm_eq]
    exact (convex_convexHull ℝ (V : Set (ι → ℝ))).sum_mem (fun i _ => hm.1 i) hm.2 fun i _ =>
      subset_convexHull ℝ (V : Set (ι → ℝ))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · refine convexHull_min ?_ (isCompact_and_convex_probSimplex ι).2
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    exact ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩

/-- Existence of a variational equilibrium on `ProbSimplex ι` for a continuous Lasry–Lions monotone
operator `A : (ι → ℝ) → (ι → ℝ)`: there exists `m_star ∈ ProbSimplex ι` satisfying
`0 ≤ ∑ i, A m_star i * (ν i - m_star i)` for all `ν ∈ ProbSimplex ι`.

Proved by identifying `ProbSimplex ι` with the convex hull of the standard basis vectors and
applying `AnalysisBase.Monotone.exists_weak_vi_convexHull` followed by Minty's lemma
`AnalysisBase.Monotone.strong_vi_of_weak_vi` (requiring no Brouwer fixed-point theorem).

Source: finite-state simplex specialization of Ferreira, Gomes, and Üçer (2025), §2.4, Theorem 2.16
and Remark 2.17, printed pp. 11–12. -/
theorem exists_probSimplex_variational_equilibrium {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : (ι → ℝ) → (ι → ℝ)}
    (hCont : ContinuousOn A (ProbSimplex ι))
    (hMono : IsLasryLionsMonotoneOn (ProbSimplex ι) A) :
    ∃ m_star ∈ ProbSimplex ι,
      ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, A m_star i * (ν i - m_star i) := by
  classical
  set V : Finset (ι → ℝ) := Finset.univ.image fun i : ι => Pi.single i (1 : ℝ)
  have hV_ne : V.Nonempty := Finset.univ_nonempty.image _
  have hHull : ProbSimplex ι = convexHull ℝ (V : Set (ι → ℝ)) :=
    probSimplex_eq_convexHull_vertices ι
  let A_op : (ι → ℝ) → StrongDual ℝ (ι → ℝ) := fun m =>
    ∑ i : ι, A m i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have hA_apply : ∀ m w : ι → ℝ, A_op m w = ∑ i, A m i * w i := fun m w => by
    simp [A_op, smul_eq_mul]
  have hMono_op :
      AnalysisBase.Monotone.IsMonotoneOperator (convexHull ℝ (V : Set (ι → ℝ))) A_op := by
    intro v₁ hv₁ v₂ hv₂
    rw [← hHull] at hv₁ hv₂
    have hexp : (A_op v₁ - A_op v₂) (v₁ - v₂) = ∑ i, (A v₁ i - A v₂ i) * (v₁ i - v₂ i) := by
      simp [hA_apply, ← Finset.sum_sub_distrib, sub_mul]
    rw [hexp]
    exact hMono hv₁ hv₂
  obtain ⟨m_star, hm_hull, hweak⟩ := AnalysisBase.Monotone.exists_weak_vi_convexHull hV_ne hMono_op
  have hm_star : m_star ∈ ProbSimplex ι := hHull ▸ hm_hull
  have hweak_simplex : ∀ v ∈ ProbSimplex ι, 0 ≤ A_op v (v - m_star) := fun v hv =>
    hweak v (hHull ▸ hv)
  have hHemi : AnalysisBase.Monotone.IsHemicontinuousOperator (ProbSimplex ι) A_op := by
    intro u hu v hv w
    simp_rw [hA_apply]
    have hseg_maps : MapsTo (fun t : ℝ => (1 - t) • u + t • v) (Icc 0 1) (ProbSimplex ι) :=
      fun t ht => (isCompact_and_convex_probSimplex ι).2 hu hv (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t)
    have hseg_cont : ContinuousOn (fun t : ℝ => (1 - t) • u + t • v) (Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
        (continuousOn_id.smul continuousOn_const)
    have hA_seg : ContinuousOn (fun t : ℝ => A ((1 - t) • u + t • v)) (Icc 0 1) :=
      hCont.comp hseg_cont hseg_maps
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp_continuousOn hA_seg).mul continuousOn_const
  have hstrong := AnalysisBase.Monotone.strong_vi_of_weak_vi
    (isCompact_and_convex_probSimplex ι).2 hHemi hm_star hweak_simplex
  refine ⟨m_star, hm_star, fun ν hν => ?_⟩
  simpa [hA_apply] using hstrong ν hν

/-- Existence and uniqueness of a variational equilibrium on `ProbSimplex ι` for a continuous
strictly Lasry–Lions monotone operator `A : (ι → ℝ) → (ι → ℝ)`.

No printed source states this result (project lemma). Existence comes from
`exists_probSimplex_variational_equilibrium`, the finite-state case of Ferreira, Gomes, and Üçer
(2025), §2.4, Theorem 2.16 and Remark 2.17, which assert existence only; uniqueness under strict
monotonicity is the standard Lasry–Lions argument, added here. -/
theorem existsUnique_probSimplex_variational_equilibrium_of_strictMono
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : (ι → ℝ) → (ι → ℝ)}
    (hCont : ContinuousOn A (ProbSimplex ι))
    (hStrictMono : IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) A) :
    ∃! m_star, m_star ∈ ProbSimplex ι ∧
      ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, A m_star i * (ν i - m_star i) := by
  have hMono : IsLasryLionsMonotoneOn (ProbSimplex ι) A := by
    intro m₁ hm₁ m₂ hm₂
    by_cases hne : m₁ = m₂
    · simp [hne]
    · exact (hStrictMono hm₁ hm₂ hne).le
  obtain ⟨m_star, hm_star, hvi_star⟩ := exists_probSimplex_variational_equilibrium hCont hMono
  refine ⟨m_star, ⟨hm_star, hvi_star⟩, ?_⟩
  rintro m ⟨hm, hvi_m⟩
  by_contra hne
  have h1 : 0 ≤ ∑ i, A m i * (m_star i - m i) := hvi_m m_star hm_star
  have h2 : 0 ≤ ∑ i, A m_star i * (m i - m_star i) := hvi_star m hm
  have hsum : (∑ i, A m i * (m_star i - m i)) + ∑ i, A m_star i * (m i - m_star i) =
      -∑ i, (A m i - A m_star i) * (m i - m_star i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith [hStrictMono hm hm_star hne]

/-- Existence and uniqueness of a fixed-point equilibrium on `ProbSimplex ι` for a contractive
best-response / forward-backward map `Φ : (ι → ℝ) → (ι → ℝ)` with Lipschitz constant `K < 1`.

No printed source states this result (project lemma): it is Banach's fixed-point theorem
(`ContractingWith.fixedPoint`) applied to the probability simplex with the supremum metric. -/
theorem existsUnique_probSimplex_fixedPoint_of_contractingWith
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Φ : (ι → ℝ) → (ι → ℝ)} {K : NNReal}
    (hMap : MapsTo Φ (ProbSimplex ι) (ProbSimplex ι))
    (hK : K < 1)
    (hLip : ∀ m₁ ∈ ProbSimplex ι, ∀ m₂ ∈ ProbSimplex ι,
      dist (Φ m₁) (Φ m₂) ≤ K * dist m₁ m₂) :
    ∃! m_star, m_star ∈ ProbSimplex ι ∧ Φ m_star = m_star := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hne : Nonempty ↥(ProbSimplex ι) :=
    ⟨⟨Pi.single i₀ (1 : ℝ), ⟨fun j => by by_cases h : j = i₀ <;> simp [h], by simp⟩⟩⟩
  have hcomp : CompleteSpace ↥(ProbSimplex ι) :=
    (isCompact_and_convex_probSimplex ι).1.isComplete.completeSpace_coe
  let f : ↥(ProbSimplex ι) → ↥(ProbSimplex ι) := hMap.restrict Φ (ProbSimplex ι) (ProbSimplex ι)
  have hf : ContractingWith K f :=
    ⟨hK, LipschitzWith.of_dist_le_mul fun x y => hLip x.1 x.2 y.1 y.2⟩
  let x_star : ↥(ProbSimplex ι) := ContractingWith.fixedPoint f hf
  have hfix : Function.IsFixedPt f x_star := hf.fixedPoint_isFixedPt
  refine ⟨x_star.1, ⟨x_star.2, congrArg Subtype.val hfix⟩, ?_⟩
  rintro m ⟨hm, hm_fix⟩
  have hx_eq : (⟨m, hm⟩ : ↥(ProbSimplex ι)) = x_star :=
    hf.fixedPoint_unique (Subtype.ext hm_fix)
  exact congrArg Subtype.val hx_eq

end MFG.FiniteState
