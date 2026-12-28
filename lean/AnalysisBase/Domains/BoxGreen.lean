/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Green's formulas and weak Poisson formulation on a box

This module proves Green's identities on a closed box `Set.Icc a b` in `Fin (n + 1) → ℝ`
(Theorem 3(i)–(iii) of Evans, *Partial Differential Equations*, second edition, Appendix C.2,
printed p. 712) and the classical-to-weak integration by parts step for Poisson's equation with
zero boundary data (Evans, §6.1.2, printed pp. 313–314).

Private copies of the box Gauss–Green theorem and single-coordinate integration by parts
(Theorems 1 and 2 of Evans, §C.2) are derived from Mathlib's
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`.
-/

open MeasureTheory Set Filter Finset

namespace AnalysisBase.Domains

private theorem contDiffAt_one_of_two {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    {x : Fin (n + 1) → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 u x :=
  hu.of_le (by norm_num)

private theorem contDiffAt_partialDeriv {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    {x : Fin (n + 1) → ℝ} (hu : ContDiffAt ℝ 2 u x) (i : Fin (n + 1)) :
    ContDiffAt ℝ 1 (fun y => fderiv ℝ u y (Pi.single i 1)) x :=
  (hu.fderiv_right (by norm_num)).clm_apply contDiffAt_const

private theorem continuousOn_of_contDiffAt_one {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    ContinuousOn u (Icc a b) :=
  fun x hx => (hu x hx).continuousAt.continuousWithinAt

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

/-- Private copy of Theorem 1(ii) of Evans, §C.2 (Gauss–Green on a box), derived from
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`. -/
private theorem box_gauss_green_aux {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hF : ∀ i, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (F i) x) :
    (∫ x in Icc a b, ∑ i : Fin (n + 1), fderiv ℝ (F i) x (Pi.single i 1)) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (b i) x)) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (a i) x)) := by
  have hcont : ContinuousOn (fun x => ∑ i : Fin (n + 1), fderiv ℝ (F i) x (Pi.single i 1))
      (Icc a b) :=
    continuousOn_finsetSum univ fun i _ => continuousOn_partialDeriv_of_contDiffAt_one (hF i) i
  refine integral_divergence_of_hasFDerivAt_off_countable' a b hle F
    (fun i x => fderiv ℝ (F i) x) ∅ countable_empty
    (fun i => continuousOn_of_contDiffAt_one (hF i)) ?_ hcont.integrableOn_Icc
  intro x hx i
  have hxIcc : x ∈ Icc a b :=
    ⟨fun j => (hx.1 j (mem_univ j)).1.le, fun j => (hx.1 j (mem_univ j)).2.le⟩
  exact ((hF i x hxIcc).differentiableAt (by norm_num)).hasFDerivAt

/-- Private copy of Theorem 1(i) of Evans, §C.2 (single-coordinate Gauss–Green on a box). -/
private theorem box_integral_partialDeriv_aux {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1)) :
    (∫ x in Icc a b, fderiv ℝ u x (Pi.single i 1)) =
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (b i) x)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) := by
  classical
  let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x => if j = i then u x else 0
  have hF : ∀ j, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (F j) x := by
    intro j x hx
    dsimp [F]
    split_ifs
    · exact hu x hx
    · exact contDiffAt_const
  have hdiv := box_gauss_green_aux hle hF
  have hsum_lhs : (fun x => ∑ j : Fin (n + 1), fderiv ℝ (F j) x (Pi.single j 1)) =
      fun x => fderiv ℝ u x (Pi.single i 1) := by
    ext x
    have hterm : ∀ j : Fin (n + 1),
        fderiv ℝ (F j) x (Pi.single j 1) = if j = i then fderiv ℝ u x (Pi.single i 1) else 0 := by
      intro j
      dsimp [F]
      split_ifs with hj
      · subst hj; rfl
      · simp
    simp [hterm]
  have hsum_rhs :
      (∑ j : Fin (n + 1),
        ((∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), F j (j.insertNth (b j) x)) -
          ∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), F j (j.insertNth (a j) x))) =
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (b i) x)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) := by
    rw [Finset.sum_eq_single i]
    · simp [F]
    · intro j _ hj
      simp [F, hj]
    · intro hi
      exact (hi (mem_univ i)).elim
  rw [hsum_lhs, hsum_rhs] at hdiv
  exact hdiv

/-- Private copy of Theorem 2 of Evans, §C.2 (integration by parts on a box). -/
private theorem box_integration_by_parts_aux {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) (i : Fin (n + 1)) :
    (∫ x in Icc a b, fderiv ℝ u x (Pi.single i 1) * v x) =
      -(∫ x in Icc a b, u x * fderiv ℝ v x (Pi.single i 1)) +
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            u (i.insertNth (b i) x) * v (i.insertNth (b i) x)) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            u (i.insertNth (a i) x) * v (i.insertNth (a i) x)) := by
  have huv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun y => u y * v y) x :=
    fun x hx => (hu x hx).mul (hv x hx)
  have h1 := box_integral_partialDeriv_aux hle huv i
  have hcongr : EqOn (fun x => fderiv ℝ (fun y => u y * v y) x (Pi.single i 1))
      (fun x => fderiv ℝ u x (Pi.single i 1) * v x + u x * fderiv ℝ v x (Pi.single i 1))
      (Icc a b) := by
    intro x hx
    dsimp only
    have hdu := (hu x hx).differentiableAt (by norm_num)
    have hdv := (hv x hx).differentiableAt (by norm_num)
    rw [fderiv_fun_mul hdu hdv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr] at h1
  have hint1 : IntegrableOn (fun x => fderiv ℝ u x (Pi.single i 1) * v x) (Icc a b) :=
    ((continuousOn_partialDeriv_of_contDiffAt_one hu i).mul
      (continuousOn_of_contDiffAt_one hv)).integrableOn_Icc
  have hint2 : IntegrableOn (fun x => u x * fderiv ℝ v x (Pi.single i 1)) (Icc a b) :=
    ((continuousOn_of_contDiffAt_one hu).mul
      (continuousOn_partialDeriv_of_contDiffAt_one hv i)).integrableOn_Icc
  rw [integral_add hint1 hint2] at h1
  linarith

/-- **Green's Laplacian flux identity on a box** (Evans, §C.2, Theorem 3(i), printed p. 712):
for `u` of class `C²` near the closed box `Icc a b`, the integral of `Δu` over the box equals
the outward flux of the gradient through its faces. -/
theorem box_green_laplacian_flux {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x) :
    (∫ x in Icc a b,
        ∑ i : Fin (n + 1),
          fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1)) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1)) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1)) :=
  box_gauss_green_aux hle (fun i x hx => contDiffAt_partialDeriv (hu x hx) i)

/-- **Green's first identity on a box** (Evans, §C.2, Theorem 3(ii), printed p. 712):
for `u` of class `C¹` and `v` of class `C²` near the closed box `Icc a b`,
`∫ Dv · Du = -∫ u Δv` plus the face integrals of `u ∂v/∂ν`. -/
theorem box_green_first_identity {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x) :
    (∫ x in Icc a b,
        ∑ i : Fin (n + 1),
          fderiv ℝ v x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) =
      -(∫ x in Icc a b,
          u x * ∑ i : Fin (n + 1),
            fderiv ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x (Pi.single i 1)) +
        ∑ i : Fin (n + 1),
          ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              u (i.insertNth (b i) x) *
                fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1)) -
            ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              u (i.insertNth (a i) x) *
                fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1)) := by
  have hibp : ∀ i : Fin (n + 1),
      (∫ x in Icc a b, fderiv ℝ v x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) =
        -(∫ x in Icc a b,
            u x * fderiv ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x (Pi.single i 1)) +
          ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              u (i.insertNth (b i) x) *
                fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1)) -
            ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              u (i.insertNth (a i) x) *
                fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1)) := by
    intro i
    have h := box_integration_by_parts_aux hle hu
      (fun x hx => contDiffAt_partialDeriv (hv x hx) i) i
    have hcomm : (fun x => fderiv ℝ u x (Pi.single i 1) * fderiv ℝ v x (Pi.single i 1)) =
        fun x => fderiv ℝ v x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1) := by
      ext x; ring
    rwa [← hcomm]
  have hint_grad : ∀ i ∈ (univ : Finset (Fin (n + 1))),
      IntegrableOn (fun x => fderiv ℝ v x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1))
        (Icc a b) := by
    intro i _
    exact ((continuousOn_partialDeriv_of_contDiffAt_one
      (fun x hx => contDiffAt_one_of_two (hv x hx)) i).mul
      (continuousOn_partialDeriv_of_contDiffAt_one hu i)).integrableOn_Icc
  have hint_lap : ∀ i ∈ (univ : Finset (Fin (n + 1))),
      IntegrableOn (fun x =>
          u x * fderiv ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x (Pi.single i 1))
        (Icc a b) := by
    intro i _
    exact ((continuousOn_of_contDiffAt_one hu).mul
      (continuousOn_partialDeriv_of_contDiffAt_one
        (fun x hx => contDiffAt_partialDeriv (hv x hx) i) i)).integrableOn_Icc
  rw [integral_finsetSum univ hint_grad]
  simp_rw [hibp, Finset.mul_sum]
  rw [integral_finsetSum univ hint_lap, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- **Green's second identity on a box** (Evans, §C.2, Theorem 3(iii), printed p. 712):
for `u, v` of class `C²` near the closed box `Icc a b`, `∫ (u Δv - v Δu)` equals the face
integrals of `u ∂v/∂ν - v ∂u/∂ν`. -/
theorem box_green_second_identity {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x) :
    (∫ x in Icc a b,
        (u x * (∑ i : Fin (n + 1),
            fderiv ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x (Pi.single i 1)) -
          v x * (∑ i : Fin (n + 1),
            fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1)))) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (u (i.insertNth (b i) x) *
                fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1) -
              v (i.insertNth (b i) x) *
                fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1))) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (u (i.insertNth (a i) x) *
                fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1) -
              v (i.insertNth (a i) x) *
                fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1))) := by
  have hu1 : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x := fun x hx => contDiffAt_one_of_two (hu x hx)
  have hv1 : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x := fun x hx => contDiffAt_one_of_two (hv x hx)
  have h1 := box_green_first_identity hle hu1 hv
  have h2 := box_green_first_identity hle hv1 hu
  have hgrad_eq :
      (∫ x in Icc a b,
          ∑ i : Fin (n + 1),
            fderiv ℝ v x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) =
        ∫ x in Icc a b,
          ∑ i : Fin (n + 1),
            fderiv ℝ u x (Pi.single i 1) * fderiv ℝ v x (Pi.single i 1) := by
    congr 1; ext x; congr 1; ext i; ring
  have hint_uΔv : IntegrableOn
      (fun x => u x * ∑ i : Fin (n + 1),
        fderiv ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x (Pi.single i 1)) (Icc a b) :=
    ((continuousOn_of_contDiffAt_one hu1).mul
      (continuousOn_finsetSum univ fun i _ =>
        continuousOn_partialDeriv_of_contDiffAt_one
          (fun x hx => contDiffAt_partialDeriv (hv x hx) i) i)).integrableOn_Icc
  have hint_vΔu : IntegrableOn
      (fun x => v x * ∑ i : Fin (n + 1),
        fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1)) (Icc a b) :=
    ((continuousOn_of_contDiffAt_one hv1).mul
      (continuousOn_finsetSum univ fun i _ =>
        continuousOn_partialDeriv_of_contDiffAt_one
          (fun x hx => contDiffAt_partialDeriv (hu x hx) i) i)).integrableOn_Icc
  have hface_sub : ∀ i : Fin (n + 1),
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          (u (i.insertNth (b i) x) *
              fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1) -
            v (i.insertNth (b i) x) *
              fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1))) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          (u (i.insertNth (a i) x) *
              fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1) -
            v (i.insertNth (a i) x) *
              fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1))) =
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          u (i.insertNth (b i) x) *
            fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          u (i.insertNth (a i) x) *
            fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1)) -
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          v (i.insertNth (b i) x) *
            fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          v (i.insertNth (a i) x) *
            fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1)) := by
    intro i
    have hcont_insert (c : ℝ) :
        Continuous (fun x : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) c x) :=
      Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id
    have hmaps_upper : MapsTo (i.insertNth (b i))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (Icc a b) :=
      fun x hx => insertNth_mem_Icc i ⟨hle i, le_rfl⟩ hx
    have hmaps_lower : MapsTo (i.insertNth (a i))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (Icc a b) :=
      fun x hx => insertNth_mem_Icc i ⟨le_rfl, hle i⟩ hx
    have hcudv : ContinuousOn (fun y => u y * fderiv ℝ v y (Pi.single i 1)) (Icc a b) :=
      (continuousOn_of_contDiffAt_one hu1).mul (continuousOn_partialDeriv_of_contDiffAt_one hv1 i)
    have hcvdu : ContinuousOn (fun y => v y * fderiv ℝ u y (Pi.single i 1)) (Icc a b) :=
      (continuousOn_of_contDiffAt_one hv1).mul (continuousOn_partialDeriv_of_contDiffAt_one hu1 i)
    have hi_ub_1 : IntegrableOn
        (fun x => u (i.insertNth (b i) x) * fderiv ℝ v (i.insertNth (b i) x) (Pi.single i 1))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      (hcudv.comp (hcont_insert (b i)).continuousOn hmaps_upper).integrableOn_Icc
    have hi_ub_2 : IntegrableOn
        (fun x => v (i.insertNth (b i) x) * fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      (hcvdu.comp (hcont_insert (b i)).continuousOn hmaps_upper).integrableOn_Icc
    have hi_lb_1 : IntegrableOn
        (fun x => u (i.insertNth (a i) x) * fderiv ℝ v (i.insertNth (a i) x) (Pi.single i 1))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      (hcudv.comp (hcont_insert (a i)).continuousOn hmaps_lower).integrableOn_Icc
    have hi_lb_2 : IntegrableOn
        (fun x => v (i.insertNth (a i) x) * fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      (hcvdu.comp (hcont_insert (a i)).continuousOn hmaps_lower).integrableOn_Icc
    rw [integral_sub hi_ub_1 hi_ub_2, integral_sub hi_lb_1 hi_lb_2]
    ring
  rw [integral_sub hint_uΔv hint_vΔu]
  simp_rw [hface_sub]
  rw [Finset.sum_sub_distrib]
  linarith [h1, h2, hgrad_eq]

/-- **Weak formulation of Poisson's equation on a box** (Evans, §6.1.2, printed pp. 313–314):
if `u` is of class `C²` near the closed box `Icc a b` and `-Δu = f` on `Icc a b`, then
`∫ Du · Dφ = ∫ f φ` for every `C¹` function `φ` near `Icc a b` vanishing on the boundary
`frontier (Icc a b)`. -/
theorem box_poisson_weak_formulation {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u f φ : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hf : ∀ x ∈ Icc a b,
      -∑ i : Fin (n + 1),
        fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1) = f x)
    (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 φ x)
    (hφ_bdry : ∀ x ∈ frontier (Icc a b), φ x = 0) :
    (∫ x in Icc a b,
        ∑ i : Fin (n + 1),
          fderiv ℝ u x (Pi.single i 1) * fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x in Icc a b, f x * φ x := by
  have h1 := box_green_first_identity hle hφ hu
  have hface_zero :
      (∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            φ (i.insertNth (b i) x) *
              fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1)) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            φ (i.insertNth (a i) x) *
              fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hub : EqOn (fun x =>
        φ (i.insertNth (b i) x) * fderiv ℝ u (i.insertNth (b i) x) (Pi.single i 1))
        0 (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
      intro x hx
      simp [hφ_bdry _ (insertNth_mem_frontier_Icc_upper hle i hx)]
    have hlb : EqOn (fun x =>
        φ (i.insertNth (a i) x) * fderiv ℝ u (i.insertNth (a i) x) (Pi.single i 1))
        0 (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
      intro x hx
      simp [hφ_bdry _ (insertNth_mem_frontier_Icc_lower hle i hx)]
    rw [setIntegral_congr_fun measurableSet_Icc hub,
      setIntegral_congr_fun measurableSet_Icc hlb, Pi.zero_def, integral_zero, sub_self]
  rw [h1, hface_zero, add_zero, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [← hf x hx]
  ring

end AnalysisBase.Domains
