/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Weighted `C^k` Banach spaces for the hypoelliptic closed graph argument

The Banach space `WeightedC D k` of `C^k` functions on an open set `U ⊆ ℝⁿ` (extended by zero)
with finite weighted `C^k` norm, together with its completeness. It is the ambient space for the
closed graph argument of Friedman, *Foundations of Modern Analysis*, §4.7, Theorem 4.7.4, used in
`AnalysisBase.FunctionalAnalysis.Hypoelliptic`. The material is split from that file; its
declarations live in the namespace `AnalysisBase.FunctionalAnalysis.Hypoelliptic`.
-/

open Set Filter Topology
open scoped BigOperators RealInnerProductSpace ContDiff

namespace AnalysisBase.FunctionalAnalysis.Hypoelliptic

noncomputable section

/-! ### Weighted `C^k` Banach space on an open set `U ⊆ ℝⁿ` -/

/-- Parameters for a weighted `C^k` space on an open subset of `ℝⁿ`. -/
structure WeightData (n : ℕ) where
  U : Set (EuclideanSpace ℝ (Fin n))
  isOpen : IsOpen U
  w : EuclideanSpace ℝ (Fin n) → ℝ
  w_cont : Continuous w
  w_pos : ∀ x, 0 < w x

/-- Pointwise weighted sum of norms of iterated derivatives up to order `k`. -/
def weightedJet {n : ℕ} (D : WeightData n) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  D.w x * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j u x‖

/-- The pointwise weighted jet `weightedJet D k u x` is nonnegative. -/
lemma weightedJet_nonneg {n : ℕ} (D : WeightData n) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedJet D k u x :=
  mul_nonneg (D.w_pos x).le (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- The Banach space of `C^k(D.U; ℂ)` functions (extended by `0` outside `D.U`) with finite
weighted `C^k` norm. -/
structure WeightedC {n : ℕ} (D : WeightData n) (k : ℕ) where
  toFun : EuclideanSpace ℝ (Fin n) → ℂ
  eq_zero_outside : ∀ x ∉ D.U, toFun x = 0
  contDiffOn : ContDiffOn ℝ k toFun D.U
  bdd : BddAbove (weightedJet D k toFun '' D.U)

namespace WeightedC

variable {n : ℕ} {D : WeightData n} {k : ℕ}

/-- Two elements of `WeightedC D k` that agree on `D.U` are equal, since both vanish outside `D.U`.
-/
@[ext]
lemma ext {u v : WeightedC D k} (h : ∀ x ∈ D.U, u.toFun x = v.toFun x) : u = v := by
  cases u with | mk uf u0 uc ub =>
  cases v with | mk vf v0 vc vb =>
  congr
  ext x
  by_cases hx : x ∈ D.U
  · exact h x hx
  · rw [u0 x hx, v0 x hx]

/-- On `D.U`, the order-`j ≤ k` iterated derivative of a sum of two elements of `WeightedC D k` is
the sum of the iterated derivatives. -/
lemma iteratedFDeriv_add_on {u v : WeightedC D k} {j : ℕ} (hj : j ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.U) :
    iteratedFDeriv ℝ j (u.toFun + v.toFun) x =
      iteratedFDeriv ℝ j u.toFun x + iteratedFDeriv ℝ j v.toFun x := by
  have hu : ContDiffAt ℝ j u.toFun x :=
    (u.contDiffOn.contDiffAt (D.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hv : ContDiffAt ℝ j v.toFun x :=
    (v.contDiffOn.contDiffAt (D.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hj)
  exact iteratedFDeriv_add_apply hu hv

/-- The iterated derivative of the negative `-u` is the negative of the iterated derivative of `u`.
-/
lemma iteratedFDeriv_neg_on (u : WeightedC D k) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ j (-u.toFun) x = -iteratedFDeriv ℝ j u.toFun x := by
  ext v
  simp [iteratedFDeriv_neg_apply]

/-- On `D.U`, the weighted jet is subadditive:
`weightedJet (u + v) x ≤ weightedJet u x + weightedJet v x`. -/
lemma weightedJet_add_le (u v : WeightedC D k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D.U) :
    weightedJet D k (u.toFun + v.toFun) x ≤
      weightedJet D k u.toFun x + weightedJet D k v.toFun x := by
  unfold weightedJet
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (D.w_pos x).le
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [iteratedFDeriv_add_on (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hx]
  exact norm_add_le _ _

/-- The weighted jet of the zero function vanishes at every point. -/
lemma weightedJet_zero (x : EuclideanSpace ℝ (Fin n)) :
    weightedJet D k (0 : EuclideanSpace ℝ (Fin n) → ℂ) x = 0 := by
  unfold weightedJet
  simp

/-- The weighted jet of `-u` equals the weighted jet of `u`. -/
lemma weightedJet_neg (u : WeightedC D k) (x : EuclideanSpace ℝ (Fin n)) :
    weightedJet D k (-u.toFun) x = weightedJet D k u.toFun x := by
  unfold weightedJet
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_neg_on, norm_neg]

/-- On `D.U`, the weighted jet is absolutely homogeneous:
`weightedJet (c • u) x = |c| * weightedJet u x`. -/
lemma weightedJet_smul (c : ℝ) (u : WeightedC D k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D.U) :
    weightedJet D k (c • u.toFun) x = |c| * weightedJet D k u.toFun x := by
  unfold weightedJet
  have hsmul : ∀ j ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ j (c • u.toFun) x‖ = |c| * ‖iteratedFDeriv ℝ j u.toFun x‖ := by
    intro j hj
    have hu : ContDiffAt ℝ j u.toFun x :=
      (u.contDiffOn.contDiffAt (D.isOpen.mem_nhds hx)).of_le
        (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [iteratedFDeriv_const_smul_apply hu, norm_smul, Real.norm_eq_abs]
  rw [Finset.sum_congr rfl hsmul, ← Finset.mul_sum]
  ring

instance : Zero (WeightedC D k) where
  zero :=
    { toFun := 0
      eq_zero_outside := fun _ _ => rfl
      contDiffOn := contDiffOn_const
      bdd := ⟨0, by rintro _ ⟨x, _, rfl⟩; rw [weightedJet_zero]⟩ }

instance : Add (WeightedC D k) where
  add u v :=
    { toFun := u.toFun + v.toFun
      eq_zero_outside := fun x hx => by simp [u.eq_zero_outside x hx, v.eq_zero_outside x hx]
      contDiffOn := u.contDiffOn.add v.contDiffOn
      bdd := by
        obtain ⟨Mu, hMu⟩ := u.bdd
        obtain ⟨Mv, hMv⟩ := v.bdd
        refine ⟨Mu + Mv, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (weightedJet_add_le u v hx).trans
          (add_le_add (hMu ⟨x, hx, rfl⟩) (hMv ⟨x, hx, rfl⟩)) }

instance : Neg (WeightedC D k) where
  neg u :=
    { toFun := -u.toFun
      eq_zero_outside := fun x hx => by simp [u.eq_zero_outside x hx]
      contDiffOn := u.contDiffOn.neg
      bdd := by
        obtain ⟨M, hM⟩ := u.bdd
        refine ⟨M, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rw [weightedJet_neg]
        exact hM ⟨x, hx, rfl⟩ }

instance : Sub (WeightedC D k) where
  sub u v := u + -v

instance : SMul ℝ (WeightedC D k) where
  smul c u :=
    { toFun := c • u.toFun
      eq_zero_outside := fun x hx => by simp [u.eq_zero_outside x hx]
      contDiffOn := u.contDiffOn.const_smul c
      bdd := by
        obtain ⟨M, hM⟩ := u.bdd
        refine ⟨|c| * max M 0, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rw [weightedJet_smul c u hx]
        exact mul_le_mul_of_nonneg_left ((hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (abs_nonneg c) }

instance : AddCommGroup (WeightedC D k) where
  add_assoc a b c := by ext x _; exact add_assoc _ _ _
  zero_add a := by ext x _; exact zero_add _
  add_zero a := by ext x _; exact add_zero _
  neg_add_cancel a := by ext x _; exact neg_add_cancel _
  add_comm a b := by ext x _; exact add_comm (a.toFun x) (b.toFun x)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (WeightedC D k) where
  one_smul a := by ext x _; exact one_smul ℝ _
  mul_smul c d a := by ext x _; exact mul_smul c d _
  smul_zero c := by ext x _; exact smul_zero c
  smul_add c a b := by ext x _; exact smul_add c _ _
  add_smul c d a := by ext x _; exact add_smul c d _
  zero_smul a := by ext x _; exact zero_smul ℝ _

instance : Norm (WeightedC D k) where
  norm u := sSup (weightedJet D k u.toFun '' D.U)

/-- The norm on `WeightedC D k` is the supremum over `D.U` of the weighted jet. -/
lemma norm_def (u : WeightedC D k) :
    ‖u‖ = sSup (weightedJet D k u.toFun '' D.U) :=
  rfl

/-- The weighted `C^k` norm is nonnegative (including when `D.U` is empty). -/
lemma norm_nonneg' (u : WeightedC D k) : 0 ≤ ‖u‖ := by
  by_cases hne : D.U.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact (weightedJet_nonneg D k u.toFun x).trans (le_csSup u.bdd ⟨x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [norm_def, hne]

/-- The weighted jet of `u` at any point of `D.U` is bounded by the norm `‖u‖`. -/
lemma weightedJet_le_norm (u : WeightedC D k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D.U) :
    weightedJet D k u.toFun x ≤ ‖u‖ :=
  le_csSup u.bdd ⟨x, hx, rfl⟩

/-- If the weighted jet of `u` is at most `C ≥ 0` at every point of `D.U`, then `‖u‖ ≤ C`. -/
lemma norm_le_of_forall {u : WeightedC D k} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ D.U, weightedJet D k u.toFun x ≤ C) :
    ‖u‖ ≤ C := by
  by_cases hne : D.U.Nonempty
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simpa [norm_def, hne] using hC

/-- For `j ≤ k` and `x ∈ D.U`, `‖D^j u (x)‖ ≤ (D.w x)⁻¹ * ‖u‖`. -/
lemma norm_iteratedFDeriv_le (u : WeightedC D k) {j : ℕ} (hj : j ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.U) :
    ‖iteratedFDeriv ℝ j u.toFun x‖ ≤ (D.w x)⁻¹ * ‖u‖ := by
  have h1 : D.w x * ‖iteratedFDeriv ℝ j u.toFun x‖ ≤ weightedJet D k u.toFun x := by
    unfold weightedJet
    refine mul_le_mul_of_nonneg_left ?_ (D.w_pos x).le
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i u.toFun x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h2 : D.w x * ‖iteratedFDeriv ℝ j u.toFun x‖ ≤ ‖u‖ := h1.trans (weightedJet_le_norm u hx)
  rwa [inv_mul_eq_div, le_div_iff₀' (D.w_pos x)]

/-- For `x ∈ D.U`, `‖u x‖ ≤ (D.w x)⁻¹ * ‖u‖`: the weighted norm controls pointwise values. -/
lemma norm_apply_le (u : WeightedC D k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.U) :
    ‖u.toFun x‖ ≤ (D.w x)⁻¹ * ‖u‖ := by
  have h := norm_iteratedFDeriv_le u (Nat.zero_le k) hx
  rwa [norm_iteratedFDeriv_zero] at h

/-- The weighted `C^k` norm satisfies the triangle inequality `‖u + v‖ ≤ ‖u‖ + ‖v‖`. -/
lemma norm_add_le' (u v : WeightedC D k) : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  refine norm_le_of_forall (add_nonneg (norm_nonneg' u) (norm_nonneg' v)) fun x hx => ?_
  exact (weightedJet_add_le u v hx).trans
    (add_le_add (weightedJet_le_norm u hx) (weightedJet_le_norm v hx))

/-- The weighted `C^k` norm is absolutely homogeneous: `‖c • u‖ = ‖c‖ * ‖u‖` for real `c`. -/
lemma norm_smul_eq' (c : ℝ) (u : WeightedC D k) : ‖c • u‖ = ‖c‖ * ‖u‖ := by
  rw [Real.norm_eq_abs]
  apply le_antisymm
  · refine norm_le_of_forall (mul_nonneg (abs_nonneg c) (norm_nonneg' u)) fun x hx => ?_
    change weightedJet D k (c • u.toFun) x ≤ |c| * ‖u‖
    rw [weightedJet_smul c u hx]
    exact mul_le_mul_of_nonneg_left (weightedJet_le_norm u hx) (abs_nonneg c)
  · by_cases hc : c = 0
    · rw [hc, abs_zero, zero_mul]
      exact norm_nonneg' _
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine norm_le_of_forall (div_nonneg (norm_nonneg' (c • u)) hcpos.le) fun x hx => ?_
      rw [le_div_iff₀' hcpos, ← weightedJet_smul c u hx]
      exact weightedJet_le_norm (c • u) hx

/-- The weighted `C^k` norm makes the real vector space `WeightedC D k` a normed space
(`NormedSpace.Core`). -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WeightedC D k) where
  norm_nonneg := norm_nonneg'
  norm_eq_zero_iff := fun u => by
    constructor
    · intro h0
      ext x hx
      have hle := norm_apply_le u hx
      rw [h0, mul_zero] at hle
      exact norm_le_zero_iff.mp hle
    · rintro rfl
      apply le_antisymm
      · exact norm_le_of_forall le_rfl fun x _ => by
          change weightedJet D k 0 x ≤ 0
          rw [weightedJet_zero]
      · exact norm_nonneg' 0
  norm_smul := norm_smul_eq'
  norm_triangle := norm_add_le'

instance : NormedAddCommGroup (WeightedC D k) :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance : NormedSpace ℝ (WeightedC D k) :=
  NormedSpace.ofCore normedSpaceCore

/-! ### Completeness of `WeightedC D k` -/

/-- If iterated derivatives of `C^k` functions `u m` converge locally uniformly on an open set to
`g j` for every `j ≤ k`, then the limit `g 0` is `C^k` on `U` and its iterated derivatives are the
`g j`. -/
lemma contDiffOn_of_iteratedFDeriv_tendsto {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {u : ℕ → EuclideanSpace ℝ (Fin n) → ℂ} {k : ℕ}
    (g : ∀ j : ℕ, j ≤ k → EuclideanSpace ℝ (Fin n) →
      ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin n)) ℂ)
    (hu : ∀ m, ContDiffOn ℝ k (u m) U)
    (htend : ∀ (j : ℕ) (hj : j ≤ k),
      TendstoLocallyUniformlyOn (fun m x => iteratedFDeriv ℝ j (u m) x) (g j hj) atTop U) :
    ContDiffOn ℝ k (fun x => g 0 (Nat.zero_le k) x Fin.elim0) U ∧
      ∀ (j : ℕ) (hj : j ≤ k) (x : EuclideanSpace ℝ (Fin n)), x ∈ U →
        iteratedFDeriv ℝ j (fun y => g 0 (Nat.zero_le k) y Fin.elim0) x = g j hj x := by
  set v : EuclideanSpace ℝ (Fin n) → ℂ := fun x => g 0 (Nat.zero_le k) x Fin.elim0
  -- Continuity of each `g j hj` on `U`
  have hg_cont : ∀ (j : ℕ) (hj : j ≤ k), ContinuousOn (g j hj) U := by
    intro j hj
    refine (htend j hj).continuousOn (Eventually.of_forall fun m => ?_).frequently
    have hcd := (hu m).continuousOn_iteratedFDerivWithin
      (show (j : WithTop ℕ∞) ≤ (k : ℕ) by exact_mod_cast hj) hU.uniqueDiffOn
    exact hcd.congr fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm
  -- Induction on `j ≤ k`: `iteratedFDeriv ℝ j v x = g j hj x` on `U`
  have hderiv_eq : ∀ (j : ℕ) (hj : j ≤ k) (x : EuclideanSpace ℝ (Fin n)), x ∈ U →
      iteratedFDeriv ℝ j v x = g j hj x := by
    intro j
    induction j with
    | zero =>
      intro hj x _
      ext m
      simp [v, iteratedFDeriv_zero_apply, Subsingleton.elim m Fin.elim0]
    | succ j ih =>
      intro hj x hx
      have hj' : j ≤ k := Nat.le_of_succ_le hj
      set e := continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => EuclideanSpace ℝ (Fin n)) ℂ
      have hf'_tend : TendstoLocallyUniformlyOn
          (fun m y => e (iteratedFDeriv ℝ (j + 1) (u m) y))
          (fun y => e (g (j + 1) hj y)) atTop U :=
        e.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (htend (j + 1) hj)
      have hf_diff : ∀ m, ∀ y ∈ U,
          HasFDerivAt (iteratedFDeriv ℝ j (u m)) (e (iteratedFDeriv ℝ (j + 1) (u m) y)) y := by
        intro m y hy
        have hcd : ContDiffAt ℝ (j + 1 : ℕ) (u m) y :=
          ((hu m).contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast hj)
        have hdiff_j : DifferentiableAt ℝ (iteratedFDeriv ℝ j (u m)) y :=
          hcd.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
        have hfd_eq : fderiv ℝ (iteratedFDeriv ℝ j (u m)) y =
            e (iteratedFDeriv ℝ (j + 1) (u m) y) := rfl
        rw [← hfd_eq]
        exact hdiff_j.hasFDerivAt
      have hf_pt : ∀ y ∈ U,
          Tendsto (fun m => iteratedFDeriv ℝ j (u m) y) atTop (𝓝 (iteratedFDeriv ℝ j v y)) := by
        intro y hy
        rw [ih hj' y hy]
        exact (htend j hj').tendsto_at hy
      have hfd : HasFDerivAt (iteratedFDeriv ℝ j v) (e (g (j + 1) hj x)) x :=
        hasFDerivAt_of_tendstoLocallyUniformlyOn hU hf'_tend hf_diff hf_pt hx
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd.fderiv,
        LinearIsometryEquiv.symm_apply_apply]
  refine ⟨?_, hderiv_eq⟩
  refine contDiffOn_of_continuousOn_differentiableOn ?_ ?_
  · intro j hj
    have hjk : j ≤ k := by exact_mod_cast hj
    refine (hg_cont j hjk).congr fun x hx => ?_
    rw [iteratedFDerivWithin_of_isOpen j hU hx, hderiv_eq j hjk x hx]
  · intro j hj
    have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hj)
    have hjk' : j ≤ k := Nat.le_of_succ_le hjk
    intro x hx
    set e := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) => EuclideanSpace ℝ (Fin n)) ℂ
    have hf'_tend : TendstoLocallyUniformlyOn
        (fun m y => e (iteratedFDeriv ℝ (j + 1) (u m) y))
        (fun y => e (g (j + 1) hjk y)) atTop U :=
      e.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (htend (j + 1) hjk)
    have hf_diff : ∀ m, ∀ y ∈ U,
        HasFDerivAt (iteratedFDeriv ℝ j (u m)) (e (iteratedFDeriv ℝ (j + 1) (u m) y)) y := by
      intro m y hy
      have hcd : ContDiffAt ℝ (j + 1 : ℕ) (u m) y :=
        ((hu m).contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast hjk)
      have hdiff_j : DifferentiableAt ℝ (iteratedFDeriv ℝ j (u m)) y :=
        hcd.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
      have hfd_eq : fderiv ℝ (iteratedFDeriv ℝ j (u m)) y =
          e (iteratedFDeriv ℝ (j + 1) (u m) y) := rfl
      rw [← hfd_eq]
      exact hdiff_j.hasFDerivAt
    have hf_pt : ∀ y ∈ U,
        Tendsto (fun m => iteratedFDeriv ℝ j (u m) y) atTop (𝓝 (iteratedFDeriv ℝ j v y)) := by
      intro y hy
      rw [hderiv_eq j hjk' y hy]
      exact (htend j hjk').tendsto_at hy
    have hfd : HasFDerivAt (iteratedFDeriv ℝ j v) (e (g (j + 1) hjk x)) x :=
      hasFDerivAt_of_tendstoLocallyUniformlyOn hU hf'_tend hf_diff hf_pt hx
    have heq : (fun y => iteratedFDerivWithin ℝ j v U y) =ᶠ[𝓝 x] (iteratedFDeriv ℝ j v) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact iteratedFDerivWithin_of_isOpen j hU hy
    exact (hfd.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt

instance : CompleteSpace (WeightedC D k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- On compact subsets of `D.U`, `D.w` has a positive lower bound, so `iteratedFDeriv ℝ j (u m)`
  -- is uniformly Cauchy on compact subsets and hence converges locally uniformly on `D.U`.
  have hpointwise_cauchy : ∀ (j : ℕ) (hj : j ≤ k) (x : EuclideanSpace ℝ (Fin n)), x ∈ D.U →
      CauchySeq (fun m => iteratedFDeriv ℝ j (u m).toFun x) := by
    intro j hj x hx
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (D.w x * ε) (mul_pos (D.w_pos x) hε)
    refine ⟨N, fun m hm l hl => ?_⟩
    rw [dist_eq_norm]
    have hsub : iteratedFDeriv ℝ j (u m).toFun x - iteratedFDeriv ℝ j (u l).toFun x =
        iteratedFDeriv ℝ j (u m - u l).toFun x := by
      have h1 : (u m - u l).toFun = (u m).toFun + (-u l).toFun := rfl
      rw [h1, iteratedFDeriv_add_on (u := u m) (v := -u l) hj hx,
        show (-u l).toFun = -(u l).toFun from rfl, iteratedFDeriv_neg_on, sub_eq_add_neg]
    rw [hsub]
    have hle := norm_iteratedFDeriv_le (u m - u l) hj hx
    have hdist : ‖u m - u l‖ < D.w x * ε := by
      simpa [dist_eq_norm] using hN m hm l hl
    calc ‖iteratedFDeriv ℝ j (u m - u l).toFun x‖
        ≤ (D.w x)⁻¹ * ‖u m - u l‖ := hle
      _ < (D.w x)⁻¹ * (D.w x * ε) := by
          exact mul_lt_mul_of_pos_left hdist (inv_pos.mpr (D.w_pos x))
      _ = ε := by field_simp [(D.w_pos x).ne']
  -- Choose pointwise limits `g j hj x` for each `j ≤ k` and `x ∈ D.U`
  have hex_lim : ∀ (j : ℕ) (hj : j ≤ k) (x : EuclideanSpace ℝ (Fin n)),
      ∃ L : ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin n)) ℂ,
        x ∈ D.U → Tendsto (fun m => iteratedFDeriv ℝ j (u m).toFun x) atTop (𝓝 L) := by
    intro j hj x
    by_cases hx : x ∈ D.U
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hpointwise_cauchy j hj x hx)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using hex_lim
  -- Local uniform convergence of `iteratedFDeriv ℝ j (u m)` to `g j hj` on `D.U`
  have hloc_unif : ∀ (j : ℕ) (hj : j ≤ k),
      TendstoLocallyUniformlyOn (fun m x => iteratedFDeriv ℝ j (u m).toFun x)
        (g j hj) atTop D.U := by
    intro j hj
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x₀ hx₀
    -- Choose a neighborhood `t ⊆ D.U` of `x₀` on which `D.w x ≥ D.w x₀ / 2`
    have hw_nhds : {x | D.w x₀ / 2 < D.w x} ∈ 𝓝 x₀ :=
      D.w_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self (D.w_pos x₀)))
    set t : Set (EuclideanSpace ℝ (Fin n)) := D.U ∩ {x | D.w x₀ / 2 < D.w x}
    have ht_nhds : t ∈ 𝓝[D.U] x₀ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hw_nhds)
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ((D.w x₀ / 2) * (ε / 2))
      (mul_pos (half_pos (D.w_pos x₀)) (half_pos hε))
    refine ⟨t, ht_nhds, Filter.eventually_atTop.mpr ⟨N, fun m hm x hx => ?_⟩⟩
    have hxU : x ∈ D.U := hx.1
    have hwx : D.w x₀ / 2 < D.w x := hx.2
    -- Bound `‖g j hj x - iteratedFDeriv ℝ j (u m).toFun x‖ ≤ ε / 2 < ε`
    have hbound : ‖g j hj x - iteratedFDeriv ℝ j (u m).toFun x‖ ≤ ε / 2 := by
      have htend_norm : Tendsto
          (fun l => ‖iteratedFDeriv ℝ j (u l).toFun x - iteratedFDeriv ℝ j (u m).toFun x‖)
          atTop (𝓝 ‖g j hj x - iteratedFDeriv ℝ j (u m).toFun x‖) :=
        ((hg j hj x hxU).sub tendsto_const_nhds).norm
      refine le_of_tendsto htend_norm (Filter.eventually_atTop.mpr ⟨N, fun l hl => ?_⟩)
      have hsub : iteratedFDeriv ℝ j (u l).toFun x - iteratedFDeriv ℝ j (u m).toFun x =
          iteratedFDeriv ℝ j (u l - u m).toFun x := by
        have h1 : (u l - u m).toFun = (u l).toFun + (-u m).toFun := rfl
        rw [h1, iteratedFDeriv_add_on (u := u l) (v := -u m) hj hxU,
          show (-u m).toFun = -(u m).toFun from rfl, iteratedFDeriv_neg_on, sub_eq_add_neg]
      rw [hsub]
      have hle := norm_iteratedFDeriv_le (u l - u m) hj hxU
      have hdist : ‖u l - u m‖ < (D.w x₀ / 2) * (ε / 2) := by
        simpa [dist_eq_norm] using hN l hl m hm
      have hinv : (D.w x)⁻¹ ≤ (D.w x₀ / 2)⁻¹ :=
        inv_anti₀ (half_pos (D.w_pos x₀)) hwx.le
      calc ‖iteratedFDeriv ℝ j (u l - u m).toFun x‖
          ≤ (D.w x)⁻¹ * ‖u l - u m‖ := hle
        _ ≤ (D.w x₀ / 2)⁻¹ * ((D.w x₀ / 2) * (ε / 2)) :=
            mul_le_mul hinv hdist.le (norm_nonneg _) (inv_nonneg.mpr (half_pos (D.w_pos x₀)).le)
        _ = ε / 2 := inv_mul_cancel_left₀ (half_pos (D.w_pos x₀)).ne' (ε / 2)
    rw [dist_eq_norm]
    linarith
  -- Deduce `ContDiffOn ℝ k v D.U` and derivative identification
  obtain ⟨hv_cd, hv_deriv⟩ :=
    contDiffOn_of_iteratedFDeriv_tendsto D.isOpen g (fun m => (u m).contDiffOn) hloc_unif
  set v₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun x => g 0 (Nat.zero_le k) x Fin.elim0
  classical
  set vfun : EuclideanSpace ℝ (Fin n) → ℂ := fun x => if x ∈ D.U then v₀ x else 0
  have hvfun_eq : ∀ x ∈ D.U, vfun x = v₀ x := fun x hx =>
    ite_eq_left_iff.mpr fun hm => absurd hx hm
  have hvfun_cd : ContDiffOn ℝ k vfun D.U := hv_cd.congr hvfun_eq
  have hvfun_deriv : ∀ (j : ℕ) (hj : j ≤ k) (x : EuclideanSpace ℝ (Fin n)), x ∈ D.U →
      iteratedFDeriv ℝ j vfun x = g j hj x := by
    intro j hj x hx
    have heq : vfun =ᶠ[𝓝 x] v₀ := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      exact hvfun_eq y hy
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds, hv_deriv j hj x hx]
  -- Pointwise convergence of weighted jets of `u m - v`
  have hjet_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ D.U,
      D.w x * ∑ j ∈ Finset.range (k + 1),
        ‖iteratedFDeriv ℝ j (u m).toFun x - iteratedFDeriv ℝ j vfun x‖ ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm x hx => ?_⟩
    have htend_jet : Tendsto
        (fun l => D.w x * ∑ j ∈ Finset.range (k + 1),
          ‖iteratedFDeriv ℝ j (u m).toFun x - iteratedFDeriv ℝ j (u l).toFun x‖)
        atTop
        (𝓝 (D.w x * ∑ j ∈ Finset.range (k + 1),
          ‖iteratedFDeriv ℝ j (u m).toFun x - iteratedFDeriv ℝ j vfun x‖)) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j hj => ?_)
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hvfun_deriv j hjk x hx]
      exact (tendsto_const_nhds.sub (hg j hjk x hx)).norm
    refine le_of_tendsto htend_jet (Filter.eventually_atTop.mpr ⟨N, fun l hl => ?_⟩)
    have hsum_eq : ∑ j ∈ Finset.range (k + 1),
        ‖iteratedFDeriv ℝ j (u m).toFun x - iteratedFDeriv ℝ j (u l).toFun x‖ =
        ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (u m - u l).toFun x‖ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : (u m - u l).toFun = (u m).toFun + (-u l).toFun := rfl
      rw [h1, iteratedFDeriv_add_on (u := u m) (v := -u l) hjk hx,
        show (-u l).toFun = -(u l).toFun from rfl, iteratedFDeriv_neg_on, sub_eq_add_neg]
    rw [hsum_eq]
    have hle : weightedJet D k (u m - u l).toFun x ≤ ‖u m - u l‖ :=
      weightedJet_le_norm (u m - u l) hx
    have hlt : ‖u m - u l‖ < ε := by simpa [dist_eq_norm] using hN m hm l hl
    exact hle.trans hlt.le
  -- Boundedness of `weightedJet D k vfun` on `D.U`
  have hv_bdd : BddAbove (weightedJet D k vfun '' D.U) := by
    obtain ⟨N, hN⟩ := hjet_cauchy 1 one_pos
    refine ⟨‖u N‖ + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    unfold weightedJet
    have htri : ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j vfun x‖ ≤
        ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (u N).toFun x‖ +
        ∑ j ∈ Finset.range (k + 1),
          ‖iteratedFDeriv ℝ j (u N).toFun x - iteratedFDeriv ℝ j vfun x‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ‖iteratedFDeriv ℝ j vfun x‖
          = ‖iteratedFDeriv ℝ j (u N).toFun x -
              (iteratedFDeriv ℝ j (u N).toFun x - iteratedFDeriv ℝ j vfun x)‖ := by simp
        _ ≤ ‖iteratedFDeriv ℝ j (u N).toFun x‖ +
              ‖iteratedFDeriv ℝ j (u N).toFun x - iteratedFDeriv ℝ j vfun x‖ := norm_sub_le _ _
    calc D.w x * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j vfun x‖
        ≤ D.w x * (∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (u N).toFun x‖ +
            ∑ j ∈ Finset.range (k + 1),
              ‖iteratedFDeriv ℝ j (u N).toFun x - iteratedFDeriv ℝ j vfun x‖) :=
          mul_le_mul_of_nonneg_left htri (D.w_pos x).le
      _ = weightedJet D k (u N).toFun x +
            D.w x * ∑ j ∈ Finset.range (k + 1),
              ‖iteratedFDeriv ℝ j (u N).toFun x - iteratedFDeriv ℝ j vfun x‖ := by
          unfold weightedJet; ring
      _ ≤ ‖u N‖ + 1 := add_le_add (weightedJet_le_norm (u N) hx) (hN N le_rfl x hx)
  let v : WeightedC D k :=
    { toFun := vfun
      eq_zero_outside := fun x hx => ite_eq_right_iff.mpr fun hm => absurd hm hx
      contDiffOn := hvfun_cd
      bdd := hv_bdd }
  refine ⟨v, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hjet_cauchy (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u m - v‖ ≤ ε / 2 := by
    refine norm_le_of_forall (half_pos hε).le fun x hx => ?_
    unfold weightedJet
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (u m - v).toFun x‖ =
        ∑ j ∈ Finset.range (k + 1),
          ‖iteratedFDeriv ℝ j (u m).toFun x - iteratedFDeriv ℝ j vfun x‖ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : (u m - v).toFun = (u m).toFun + (-v).toFun := rfl
      rw [h1, iteratedFDeriv_add_on (u := u m) (v := -v) hjk hx,
        show (-v).toFun = -v.toFun from rfl, iteratedFDeriv_neg_on, sub_eq_add_neg]
    rw [hsum_eq]
    exact hN m hm x hx
  linarith

end WeightedC

end

end AnalysisBase.FunctionalAnalysis.Hypoelliptic
