/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Gauss–Green theorem and integration by parts on a box

This module proves the Gauss–Green theorem (divergence theorem) on a closed box `Set.Icc a b` in
`Fin (n + 1) → ℝ` (Theorem 1(ii) of Evans, *Partial Differential Equations*, second edition,
Appendix C.2, printed p. 712), the coordinate integration by parts formula on a box (Theorem 2 of
Evans, §C.2, printed p. 712), and its zero-boundary corollary.

The proofs specialize Mathlib's `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`
to `C¹` functions near `Icc a b` with an empty exceptional set.
-/

open MeasureTheory Set Filter Finset

namespace AnalysisBase.Domains

private theorem continuousOn_of_contDiffAt_one {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : Fin (n + 1) → ℝ}
    {f : (Fin (n + 1) → ℝ) → E} (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 f x) :
    ContinuousOn f (Icc a b) :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

private theorem continuousOn_partialDeriv_of_contDiffAt_one {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1)) :
    ContinuousOn (fun x => fderiv ℝ u x (Pi.single i 1)) (Icc a b) :=
  fun x hx =>
    (((hu x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt

private theorem insertNth_mem_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    {c : ℝ} (hc : c ∈ Icc (a i) (b i)) {x : Fin n → ℝ}
    (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth c x ∈ Icc a b := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · simpa using hc.1
    · simpa using hx.1 k
  · rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · simpa using hc.2
    · simpa using hx.2 k

private theorem insertNth_mem_frontier_Icc_upper {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hle : a ≤ b) (i : Fin (n + 1)) {x : Fin n → ℝ}
    (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth (b i) x ∈ frontier (Icc a b) := by
  rw [frontier, isClosed_Icc.closure_eq]
  refine ⟨insertNth_mem_Icc i ⟨hle i, le_rfl⟩ hx, ?_⟩
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  intro hint
  have hi := hint i (mem_univ i)
  dsimp only at hi
  rw [interior_Icc, Fin.insertNth_apply_same] at hi
  exact lt_irrefl (b i) hi.2

private theorem insertNth_mem_frontier_Icc_lower {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hle : a ≤ b) (i : Fin (n + 1)) {x : Fin n → ℝ}
    (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth (a i) x ∈ frontier (Icc a b) := by
  rw [frontier, isClosed_Icc.closure_eq]
  refine ⟨insertNth_mem_Icc i ⟨le_rfl, hle i⟩ hx, ?_⟩
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  intro hint
  have hi := hint i (mem_univ i)
  dsimp only at hi
  rw [interior_Icc, Fin.insertNth_apply_same] at hi
  exact lt_irrefl (a i) hi.1

/-- **Gauss–Green theorem (divergence theorem) on a box** (Evans, §C.2, Theorem 1(ii),
printed p. 712): for a `C¹` vector field `F` near the closed box `Icc a b`, the integral of
`div F` over the box equals the sum over coordinates `i` of the integral of `F i` over the upper
face `x i = b i` minus its integral over the lower face `x i = a i`. -/
theorem box_gauss_green {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x) :
    (∫ x in Icc a b, ∑ i : Fin (n + 1), fderiv ℝ F x (Pi.single i 1) i) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) x) i) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) x) i) := by
  have hcont_div : ContinuousOn (fun x => ∑ i : Fin (n + 1), fderiv ℝ F x (Pi.single i 1) i)
      (Icc a b) := by
    refine continuousOn_finsetSum univ fun i _ x hx => ?_
    have hdf : ContinuousAt (fun y => fderiv ℝ F y (Pi.single i 1)) x :=
      ((hF x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact ((continuous_apply i).continuousAt.comp hdf).continuousWithinAt
  refine integral_divergence_of_hasFDerivAt_off_countable a b hle F (fderiv ℝ F) ∅ countable_empty
    (continuousOn_of_contDiffAt_one hF) ?_ hcont_div.integrableOn_Icc
  intro x hx
  have hxIcc : x ∈ Icc a b :=
    ⟨fun j => (hx.1 j (mem_univ j)).1.le, fun j => (hx.1 j (mem_univ j)).2.le⟩
  exact ((hF x hxIcc).differentiableAt (by norm_num)).hasFDerivAt

/-- Single-coordinate Gauss–Green identity on a box (Evans, §C.2, Theorem 1(i), printed p. 711). -/
private theorem box_integral_partialDeriv {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {w : (Fin (n + 1) → ℝ) → ℝ} (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x) (i : Fin (n + 1)) :
    (∫ x in Icc a b, fderiv ℝ w x (Pi.single i 1)) =
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), w (i.insertNth (b i) x)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), w (i.insertNth (a i) x) := by
  let L : ℝ →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.single ℝ (fun _ => ℝ) i
  let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => L (w x)
  have hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x := fun x hx => L.contDiff.contDiffAt.comp x (hw x hx)
  have hdiv := box_gauss_green hle hF
  have hsum_lhs : EqOn (fun x => ∑ j : Fin (n + 1), fderiv ℝ F x (Pi.single j 1) j)
      (fun x => fderiv ℝ w x (Pi.single i 1)) (Icc a b) := by
    intro x hx
    dsimp only
    have hdw : DifferentiableAt ℝ w x := (hw x hx).differentiableAt (by norm_num)
    have hfderiv : fderiv ℝ F x = L.comp (fderiv ℝ w x) :=
      (L.hasFDerivAt.comp x hdw.hasFDerivAt).fderiv
    rw [hfderiv, Finset.sum_eq_single i]
    · simp [L]
    · intro j _ hj
      simp [L, Pi.single_eq_of_ne hj]
    · intro hi
      exact (hi (mem_univ i)).elim
  have hsum_rhs :
      (∑ j : Fin (n + 1),
        ((∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), F (j.insertNth (b j) x) j) -
          ∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), F (j.insertNth (a j) x) j)) =
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), w (i.insertNth (b i) x)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), w (i.insertNth (a i) x) := by
    rw [Finset.sum_eq_single i]
    · simp [F, L]
    · intro j _ hj
      simp [F, L, Pi.single_eq_of_ne hj]
    · intro hi
      exact (hi (mem_univ i)).elim
  rw [setIntegral_congr_fun measurableSet_Icc hsum_lhs, hsum_rhs] at hdiv
  exact hdiv

/-- **Integration by parts on a box** (Evans, §C.2, Theorem 2, printed p. 712):
for `C¹` functions `u, v` near the closed box `Icc a b`,
`∫ u ∂ᵢv = -∫ v ∂ᵢu + ∫_{xᵢ = bᵢ} u v - ∫_{xᵢ = aᵢ} u v`. -/
theorem box_integration_by_parts {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) (i : Fin (n + 1)) :
    (∫ x in Icc a b, u x * fderiv ℝ v x (Pi.single i 1)) =
      -(∫ x in Icc a b, v x * fderiv ℝ u x (Pi.single i 1)) +
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            u (i.insertNth (b i) x) * v (i.insertNth (b i) x)) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            u (i.insertNth (a i) x) * v (i.insertNth (a i) x)) := by
  have huv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun y => u y * v y) x :=
    fun x hx => (hu x hx).mul (hv x hx)
  have h1 := box_integral_partialDeriv hle huv i
  have hcongr : EqOn (fun x => fderiv ℝ (fun y => u y * v y) x (Pi.single i 1))
      (fun x => u x * fderiv ℝ v x (Pi.single i 1) + v x * fderiv ℝ u x (Pi.single i 1))
      (Icc a b) := by
    intro x hx
    dsimp only
    have hdu := (hu x hx).differentiableAt (by norm_num)
    have hdv := (hv x hx).differentiableAt (by norm_num)
    rw [fderiv_fun_mul hdu hdv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr] at h1
  have hint1 : IntegrableOn (fun x => u x * fderiv ℝ v x (Pi.single i 1)) (Icc a b) :=
    ((continuousOn_of_contDiffAt_one hu).mul
      (continuousOn_partialDeriv_of_contDiffAt_one hv i)).integrableOn_Icc
  have hint2 : IntegrableOn (fun x => v x * fderiv ℝ u x (Pi.single i 1)) (Icc a b) :=
    ((continuousOn_of_contDiffAt_one hv).mul
      (continuousOn_partialDeriv_of_contDiffAt_one hu i)).integrableOn_Icc
  rw [integral_add hint1 hint2] at h1
  linarith

/-- **Integration by parts on a box with zero boundary values** (corollary of Evans, §C.2,
Theorem 2, printed p. 712): if `u, v` are `C¹` near the closed box `Icc a b` and `u` vanishes on
the boundary `frontier (Icc a b)`, then `∫ u ∂ᵢv = -∫ v ∂ᵢu`. -/
theorem box_integration_by_parts_zero_boundary {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (hu_bdry : ∀ x ∈ frontier (Icc a b), u x = 0) (i : Fin (n + 1)) :
    (∫ x in Icc a b, u x * fderiv ℝ v x (Pi.single i 1)) =
      -(∫ x in Icc a b, v x * fderiv ℝ u x (Pi.single i 1)) := by
  have hibp := box_integration_by_parts hle hu hv i
  have hub : EqOn (fun x => u (i.insertNth (b i) x) * v (i.insertNth (b i) x))
      0 (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
    intro x hx
    simp [hu_bdry _ (insertNth_mem_frontier_Icc_upper hle i hx)]
  have hlb : EqOn (fun x => u (i.insertNth (a i) x) * v (i.insertNth (a i) x))
      0 (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
    intro x hx
    simp [hu_bdry _ (insertNth_mem_frontier_Icc_lower hle i hx)]
  rw [setIntegral_congr_fun measurableSet_Icc hub,
    setIntegral_congr_fun measurableSet_Icc hlb, Pi.zero_def, integral_zero, sub_self,
    add_zero] at hibp
  exact hibp

end AnalysisBase.Domains
