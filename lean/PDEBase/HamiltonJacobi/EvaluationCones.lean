/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import PDEBase.HamiltonJacobi.StaticLipschitz
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import PDEBase.Spec.HamiltonJacobi.EvaluationCones

/-!
# Evaluation Cones for Discounted and Cell Hamilton–Jacobi Duality

This file formalizes the convex sets `F_λ`, `F_0` and evaluation cones `G_{z,λ}`, `G_0` from
Sections 6.1 and 6.2 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-convextorus.tex`, lines 19–24, 105–143, 161–192, 318–328, 408–424).

## Main declarations

* `PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall`,
  `PDEBase.HamiltonJacobi.PeriodicContinuousBall`: continuous `ℤⁿ`-periodic functions on
  `ℝⁿ × closedBall 0 h` and their `ℝ`-submodule.
* `PDEBase.HamiltonJacobi.evalHamiltonian`: `H_φ(y, p) = sup_{|v| ≤ h} (p · v - φ(y, v))`.
* `PDEBase.HamiltonJacobi.evalHamiltonian_attained`,
  `PDEBase.HamiltonJacobi.evalHamiltonian_properties`: attainment, continuity, periodicity,
  convexity in `p`, and uniform coercivity (`\eqref{condition H convex in torus}`).
* `PDEBase.HamiltonJacobi.staticViscositySubsolution_lipschitz_of_coercive_periodic`:
  continuous periodic subsolutions of `λ u + H(y, Du) ≤ 0` with coercive `H` are Lipschitz.
* `PDEBase.HamiltonJacobi.evalSet`, `PDEBase.HamiltonJacobi.convex_evalSet`: Lemma 6.1.
* `PDEBase.HamiltonJacobi.evalCone`, `PDEBase.HamiltonJacobi.evalCone_isConvexCone`: Lemma 6.2.
* `PDEBase.HamiltonJacobi.evalSetZero`, `PDEBase.HamiltonJacobi.evalConeZero`,
  `PDEBase.HamiltonJacobi.evalSetZero_convex_and_evalConeZero_isConvexCone`: Lemma 6.5.
* `PDEBase.HamiltonJacobi.grad_inner_mem_evalConeZero`,
  `PDEBase.HamiltonJacobi.linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero`:
  Proposition 6.7.
* `PDEBase.HamiltonJacobi.pair_zero_mem_evalSet_of_nonneg`,
  `PDEBase.HamiltonJacobi.linearMap_nonneg_of_nonneg_on_evalCone`: nonnegativity remark
  (`chapter-convextorus.tex`, lines 140–143, 334).
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Periodic compactness helpers -/

private def intVec {n : ℕ} (k : Fin n → ℤ) : E n :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

private def unitCube (n : ℕ) : Set (E n) :=
  {x : E n | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

private def expandedCube (n : ℕ) : Set (E n) :=
  {x : E n | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 2}

private lemma isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → E n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
  have himg : (WithLp.toLp 2 : (Fin n → ℝ) → E n) ''
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) = unitCube n := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩ i; exact hy i (Set.mem_univ i)
    · intro hx; exact ⟨x.ofLp, fun i _ => hx i, rfl⟩
  rw [← himg]
  exact hpi.image hcont

private lemma isCompact_expandedCube (n : ℕ) : IsCompact (expandedCube n) := by
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → E n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
  have himg : (WithLp.toLp 2 : (Fin n → ℝ) → E n) ''
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 2) = expandedCube n := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩ i; exact hy i (Set.mem_univ i)
    · intro hx; exact ⟨x.ofLp, fun i _ => hx i, rfl⟩
  rw [← himg]
  exact hpi.image hcont

private lemma exists_unitCube_shift {n : ℕ} (x : E n) :
    ∃ k : Fin n → ℤ, x + intVec k ∈ unitCube n := by
  refine ⟨fun i => -⌊x i⌋, fun i => ?_⟩
  have h1 : (x + intVec (fun j => -⌊x j⌋)) i = Int.fract (x i) := by
    simp [intVec, Int.fract, sub_eq_add_neg]
  rw [h1]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private lemma isPeriodic_add_intVec {n : ℕ} {α : Type*} {f : E n → α}
    (hf : IsPeriodic f) (k : Fin n → ℤ) (x : E n) :
    f (x + intVec k) = f x :=
  hf k x

private lemma isPeriodic_const {n : ℕ} {α : Type*} (c : α) :
    IsPeriodic (fun _ : E n => c) := fun _ _ => rfl

private lemma isPeriodic_add {n : ℕ} {f g : E n → ℝ}
    (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (f + g) := fun k x => by
  simp only [Pi.add_apply, hf k x, hg k x]

private lemma isPeriodic_smul {n : ℕ} (c : ℝ) {f : E n → ℝ} (hf : IsPeriodic f) :
    IsPeriodic (c • f) := fun k x => by
  simp only [Pi.smul_apply, hf k x]

private lemma isPeriodic_neg {n : ℕ} {f : E n → ℝ} (hf : IsPeriodic f) :
    IsPeriodic (-f) := fun k x => by
  simp only [Pi.neg_apply, hf k x]

private lemma isPeriodic_gradient {n : ℕ} {ψ : E n → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψ_per : IsPeriodic ψ) :
    IsPeriodic (gradient ψ) := by
  intro k x
  have htr : HasFDerivAt (fun y : E n => y + intVec k) (ContinuousLinearMap.id ℝ (E n)) x :=
    (hasFDerivAt_id x).add_const (intVec k)
  have hψ_diff : DifferentiableAt ℝ ψ (x + intVec k) :=
    (hψ.differentiable one_ne_zero) (x + intVec k)
  have hcomp : HasFDerivAt (fun y : E n => ψ (y + intVec k))
      (fderiv ℝ ψ (x + intVec k)) x :=
    (hψ_diff.hasFDerivAt.comp x htr).congr_fderiv (ContinuousLinearMap.comp_id _)
  have hfun : (fun y : E n => ψ (y + intVec k)) = ψ := funext fun y => hψ_per k y
  rw [hfun] at hcomp
  unfold gradient
  rw [hcomp.fderiv]
  rfl

private lemma continuous_isPeriodic_bounded {n : ℕ} {u : E n → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E n, |u x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_unitCube n).exists_bound_of_continuousOn hu_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_unitCube_shift x
  have hx : u (x + intVec k) = u x := isPeriodic_add_intVec hu_per k x
  rw [← hx]
  exact ((by simpa [Real.norm_eq_abs] using hM (x + intVec k) hk) : |u (x + intVec k)| ≤ M).trans
    (le_max_left _ _)

/-! ### Space of continuous periodic functions on `ℝⁿ × closedBall 0 h` -/

/-! `IsPeriodicContinuousOnBall` and `PeriodicContinuousBall` are in
`PDEBase.Spec.HamiltonJacobi.EvaluationCones`. -/

private lemma isPeriodicContinuousOnBall_bounded {n : ℕ} {h : ℝ}
    {φ : E n × E n → ℝ} (hφ : IsPeriodicContinuousOnBall h φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E n, ∀ v ∈ Metric.closedBall (0 : E n) h, |φ (y, v)| ≤ M := by
  have hcomp : IsCompact (unitCube n ×ˢ Metric.closedBall (0 : E n) h) :=
    (isCompact_unitCube n).prod (isCompact_closedBall 0 h)
  have hsub : unitCube n ×ˢ Metric.closedBall (0 : E n) h ⊆
      Set.univ ×ˢ Metric.closedBall (0 : E n) h :=
    Set.prod_mono (Set.subset_univ _) subset_rfl
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hφ.1.mono hsub)
  refine ⟨max M 0, le_max_right _ _, fun y v hv => ?_⟩
  obtain ⟨k, hk⟩ := exists_unitCube_shift y
  have hy : φ (y + intVec k, v) = φ (y, v) := isPeriodic_add_intVec (hφ.2 v hv) k y
  rw [← hy]
  exact ((by simpa [Real.norm_eq_abs] using hM (y + intVec k, v) ⟨hk, hv⟩) :
    |φ (y + intVec k, v)| ≤ M).trans (le_max_left _ _)

private lemma isPeriodicContinuousOnBall_uniformContinuousOn {n : ℕ} {h : ℝ}
    {φ : E n × E n → ℝ} (hφ : IsPeriodicContinuousOnBall h φ) :
    UniformContinuousOn φ (Set.univ ×ˢ Metric.closedBall 0 h) := by
  have hcomp : IsCompact (expandedCube n ×ˢ Metric.closedBall (0 : E n) h) :=
    (isCompact_expandedCube n).prod (isCompact_closedBall 0 h)
  have hsub : expandedCube n ×ˢ Metric.closedBall (0 : E n) h ⊆
      Set.univ ×ˢ Metric.closedBall (0 : E n) h :=
    Set.prod_mono (Set.subset_univ _) subset_rfl
  have huc := hcomp.uniformContinuousOn_of_continuous (hφ.1.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at huc ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, ?_⟩
  rintro ⟨y₁, v₁⟩ ⟨_, hv₁⟩ ⟨y₂, v₂⟩ ⟨_, hv₂⟩ hdist
  obtain ⟨k, hk⟩ := exists_unitCube_shift y₁
  have h1_mem : (y₁ + intVec k, v₁) ∈ expandedCube n ×ˢ Metric.closedBall (0 : E n) h := by
    refine ⟨fun i => ?_, hv₁⟩
    have hi := hk i
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have h2_mem : (y₂ + intVec k, v₂) ∈ expandedCube n ×ˢ Metric.closedBall (0 : E n) h := by
    refine ⟨fun i => ?_, hv₂⟩
    have hi := hk i
    have hdy : dist y₁ y₂ < 1 := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have hci : |(y₁ - y₂) i| ≤ ‖y₁ - y₂‖ := PiLp.norm_apply_le (y₁ - y₂) i
    rw [dist_eq_norm] at hdy
    have hdiff : |y₁ i - y₂ i| < 1 := hci.trans_lt hdy
    have h2i : (y₂ + intVec k) i = (y₁ + intVec k) i - (y₁ i - y₂ i) := by
      simp [PiLp.add_apply]; ring
    rw [h2i]
    rcases abs_lt.mp hdiff with ⟨hl, hr⟩
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hdist' : dist (y₁ + intVec k, v₁) (y₂ + intVec k, v₂) < δ := by
    have heq : dist (y₁ + intVec k, v₁) (y₂ + intVec k, v₂) = dist (y₁, v₁) (y₂, v₂) := by
      simp [Prod.dist_eq, dist_add_right]
    rw [heq]
    exact hdist.trans_le (min_le_left _ _)
  have hres := hδ (y₁ + intVec k, v₁) h1_mem (y₂ + intVec k, v₂) h2_mem hdist'
  rw [isPeriodic_add_intVec (hφ.2 v₁ hv₁) k y₁, isPeriodic_add_intVec (hφ.2 v₂ hv₂) k y₂] at hres
  exact hres

/-! ### Item 1: `H_φ` and its structural properties -/

/-! `evalHamiltonian` is in `PDEBase.Spec.HamiltonJacobi.EvaluationCones`. -/

/-- The supremum defining `evalHamiltonian h φ y p` is attained on `closedBall 0 h`
(Tran, `chapter-convextorus.tex`, lines 105–109). -/
theorem evalHamiltonian_attained {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsPeriodicContinuousOnBall h φ)
    (y p : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h,
      evalHamiltonian h φ y p = inner ℝ p v - φ (y, v) := by
  have hne : (Metric.closedBall (0 : E n) h).Nonempty := ⟨0, mem_closedBall_self hh.le⟩
  have hcont : ContinuousOn (fun v : E n => inner ℝ p v - φ (y, v)) (Metric.closedBall 0 h) := by
    refine (continuous_const.inner continuous_id).continuousOn.sub ?_
    exact hφ.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨trivial, hv⟩)
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := (isCompact_closedBall (0 : E n) h).exists_isMaxOn hne hcont
  refine ⟨v₀, hv₀_mem, ?_⟩
  have hgr : IsGreatest ((fun v => inner ℝ p v - φ (y, v)) '' Metric.closedBall 0 h)
      (inner ℝ p v₀ - φ (y, v₀)) :=
    ⟨⟨v₀, hv₀_mem, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hv₀_max hv⟩
  exact hgr.csSup_eq

private lemma le_evalHamiltonian {n : ℕ} {h : ℝ}
    {φ : E n × E n → ℝ} (hφ : IsPeriodicContinuousOnBall h φ)
    (y p : E n) {v : E n} (hv : v ∈ Metric.closedBall (0 : E n) h) :
    inner ℝ p v - φ (y, v) ≤ evalHamiltonian h φ y p := by
  have hcont : ContinuousOn (fun w : E n => inner ℝ p w - φ (y, w)) (Metric.closedBall 0 h) :=
    (continuous_const.inner continuous_id).continuousOn.sub
      (hφ.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨trivial, hw⟩))
  have hbdd : BddAbove ((fun w => inner ℝ p w - φ (y, w)) '' Metric.closedBall 0 h) :=
    ((isCompact_closedBall (0 : E n) h).image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd ⟨v, hv, rfl⟩

private lemma evalHamiltonian_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : E n × E n → ℝ} {y p : E n} {c : ℝ}
    (hc : ∀ v ∈ Metric.closedBall (0 : E n) h, inner ℝ p v - φ (y, v) ≤ c) :
    evalHamiltonian h φ y p ≤ c := by
  refine csSup_le ⟨inner ℝ p 0 - φ (y, 0), 0, mem_closedBall_self hh.le, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hc v hv

private lemma evalHamiltonian_linear_bounds {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : E n × E n → ℝ} (hφ : IsPeriodicContinuousOnBall h φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y p : E n,
      h * ‖p‖ - M ≤ evalHamiltonian h φ y p ∧ evalHamiltonian h φ y p ≤ h * ‖p‖ + M := by
  obtain ⟨M, hM_nn, hM⟩ := isPeriodicContinuousOnBall_bounded hφ
  refine ⟨M, hM_nn, fun y p => ⟨?_, ?_⟩⟩
  · by_cases hp : p = 0
    · subst hp
      have h0 := le_evalHamiltonian hφ y 0 (mem_closedBall_self hh.le)
      have hb := (abs_le.mp (hM y 0 (mem_closedBall_self hh.le))).2
      simp only [inner_zero_left, norm_zero, mul_zero, zero_sub] at h0 ⊢
      linarith
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      let v : E n := (h / ‖p‖) • p
      have hv_mem : v ∈ Metric.closedBall (0 : E n) h := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [div_mul_cancel₀ _ hp_pos.ne']
      have hinner : inner ℝ p v = h * ‖p‖ := by
        dsimp only [v]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hp_pos.ne']
      have hle := le_evalHamiltonian hφ y p hv_mem
      have hb := (abs_le.mp (hM y v hv_mem)).2
      linarith
  · refine evalHamiltonian_le hh fun v hv => ?_
    have hv_le : ‖v‖ ≤ h := by simpa [mem_closedBall_zero_iff] using hv
    have hcs : inner ℝ p v ≤ h * ‖p‖ :=
      (real_inner_le_norm p v).trans (by nlinarith [norm_nonneg p])
    have hb := (abs_le.mp (hM y v hv)).1
    linarith

private lemma evalHamiltonian_joint_convex {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ₁ φ₂ : E n × E n → ℝ}
    (hφ₁ : IsPeriodicContinuousOnBall h φ₁) (hφ₂ : IsPeriodicContinuousOnBall h φ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (y p₁ p₂ : E n) :
    evalHamiltonian h (a • φ₁ + b • φ₂) y (a • p₁ + b • p₂) ≤
      a * evalHamiltonian h φ₁ y p₁ + b * evalHamiltonian h φ₂ y p₂ := by
  refine evalHamiltonian_le hh fun v hv => ?_
  have h1 := le_evalHamiltonian hφ₁ y p₁ hv
  have h2 := le_evalHamiltonian hφ₂ y p₂ hv
  have hlin : inner ℝ (a • p₁ + b • p₂) v - (a • φ₁ + b • φ₂) (y, v) =
      a * (inner ℝ p₁ v - φ₁ (y, v)) + b * (inner ℝ p₂ v - φ₂ (y, v)) := by
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hlin]
  nlinarith

private lemma evalHamiltonian_smul {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : E n × E n → ℝ} (hφ : IsPeriodicContinuousOnBall h φ)
    {s : ℝ} (hs : 0 ≤ s) (y p : E n) :
    evalHamiltonian h (s • φ) y (s • p) = s * evalHamiltonian h φ y p := by
  apply le_antisymm
  · refine evalHamiltonian_le hh fun v hv => ?_
    have h1 := le_evalHamiltonian hφ y p hv
    have heq : inner ℝ (s • p) v - (s • φ) (y, v) = s * (inner ℝ p v - φ (y, v)) := by
      simp only [inner_smul_left, RCLike.conj_to_real, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left h1 hs
  · obtain ⟨v, hv, hv_eq⟩ := evalHamiltonian_attained hh hφ y p
    rw [hv_eq]
    have hle := le_evalHamiltonian ((PeriodicContinuousBall n h).smul_mem s hφ) y (s • p) hv
    have heq : inner ℝ (s • p) v - (s • φ) (y, v) = s * (inner ℝ p v - φ (y, v)) := by
      simp only [inner_smul_left, RCLike.conj_to_real, Pi.smul_apply, smul_eq_mul]; ring
    linarith

private lemma evalHamiltonian_uc_ball {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : E n × E n → ℝ} (hφ : IsPeriodicContinuousOnBall h φ) (R : ℝ) :
    UniformContinuousOn (Function.uncurry (evalHamiltonian h φ))
      (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
  have huc := Metric.uniformContinuousOn_iff.mp (isPeriodicContinuousOnBall_uniformContinuousOn hφ)
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / 2) (by linarith)
  refine ⟨min δ₁ (ε / (2 * h)), lt_min hδ₁_pos (by positivity), ?_⟩
  rintro ⟨y₁, p₁⟩ _ ⟨y₂, p₂⟩ _ hdist
  have hdy : dist y₁ y₂ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdp : dist p₁ p₂ < ε / (2 * h) :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hpoint : ∀ v ∈ Metric.closedBall (0 : E n) h,
      |φ (y₁, v) - φ (y₂, v)| < ε / 2 := fun v hv => by
    have hd : dist (y₁, v) (y₂, v) < δ₁ := by
      simpa [Prod.dist_eq] using hdy
    simpa [Real.dist_eq] using hδ₁ (y₁, v) ⟨trivial, hv⟩ (y₂, v) ⟨trivial, hv⟩ hd
  have hsub_le : ∀ (a₁ a₂ b₁ b₂ : E n),
      (∀ v ∈ Metric.closedBall (0 : E n) h, |φ (a₁, v) - φ (a₂, v)| < ε / 2) →
      dist b₁ b₂ < ε / (2 * h) →
      evalHamiltonian h φ a₁ b₁ - evalHamiltonian h φ a₂ b₂ < ε := by
    intro a₁ a₂ b₁ b₂ hφd hbd
    obtain ⟨v, hv, hv_eq⟩ := evalHamiltonian_attained hh hφ a₁ b₁
    have h2 := le_evalHamiltonian hφ a₂ b₂ hv
    have hv_le : ‖v‖ ≤ h := by simpa [mem_closedBall_zero_iff] using hv
    have h1 : inner ℝ (b₁ - b₂) v ≤ ‖b₁ - b₂‖ * h :=
      (real_inner_le_norm (b₁ - b₂) v).trans
        (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
    have hbn : ‖b₁ - b₂‖ * h < ε / 2 := by
      rw [← dist_eq_norm]
      have hmul := mul_lt_mul_of_pos_right hbd hh
      have : ε / (2 * h) * h = ε / 2 := by field_simp [hh.ne']
      linarith
    have hinner_diff : inner ℝ b₁ v - inner ℝ b₂ v = inner ℝ (b₁ - b₂) v := by
      rw [inner_sub_left]
    have hφ_diff : |φ (a₁, v) - φ (a₂, v)| < ε / 2 := hφd v hv
    have hφ_up := (abs_lt.mp hφ_diff).1
    linarith
  rw [Real.dist_eq, abs_lt]
  simp only [Function.uncurry_apply_pair]
  refine ⟨?_, ?_⟩
  · have hrev := hsub_le y₂ y₁ p₂ p₁
      (fun v hv => by rw [abs_sub_comm]; exact hpoint v hv)
      (by rwa [dist_comm])
    linarith
  · exact hsub_le y₁ y₂ p₁ p₂ hpoint hdp

/-- **Properties of `H_φ`** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-convextorus.tex`, `\eqref{condition H convex in torus}`, lines 19–24 and 105–110):
for `h > 0` and `φ` continuous on `ℝⁿ × closedBall 0 h` and `ℤⁿ`-periodic in `y`,
`H_φ` is continuous on `ℝⁿ × ℝⁿ`, `ℤⁿ`-periodic in `y`, convex in `p`, and satisfies
`IsCoerciveStaticHamiltonian (evalHamiltonian h φ)` (including uniform coercivity
`⨅ y, H_φ(y, p) → +∞` as `‖p‖ → ∞`). -/
theorem evalHamiltonian_properties {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsPeriodicContinuousOnBall h φ) :
    Continuous (Function.uncurry (evalHamiltonian h φ)) ∧
      (∀ p, AnalysisBase.Domains.IsPeriodic (fun y => evalHamiltonian h φ y p)) ∧
      (∀ y, ConvexOn ℝ Set.univ (evalHamiltonian h φ y)) ∧
      IsCoerciveStaticHamiltonian (evalHamiltonian h φ) := by
  have huc : ∀ R > 0, UniformContinuousOn (Function.uncurry (evalHamiltonian h φ))
      (Set.univ ×ˢ Metric.ball (0 : E n) R) :=
    fun R _ => evalHamiltonian_uc_ball hh hφ R
  have hcont : Continuous (Function.uncurry (evalHamiltonian h φ)) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, p⟩
    have hopen : IsOpen ((Set.univ : Set (E n)) ×ˢ Metric.ball (0 : E n) (‖p‖ + 1)) :=
      isOpen_univ.prod Metric.isOpen_ball
    have hmem : (y, p) ∈ (Set.univ : Set (E n)) ×ˢ Metric.ball (0 : E n) (‖p‖ + 1) :=
      ⟨trivial, by simp⟩
    exact (huc (‖p‖ + 1) (by positivity)).continuousOn.continuousAt (hopen.mem_nhds hmem)
  have hper : ∀ p, IsPeriodic (fun y => evalHamiltonian h φ y p) := fun p k y => by
    unfold evalHamiltonian
    apply congrArg sSup
    exact Set.image_congr fun v hv => by
      have h := hφ.2 v hv k y
      dsimp only at h
      rw [h]
  have hconv : ∀ y, ConvexOn ℝ Set.univ (evalHamiltonian h φ y) := fun y => by
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab => ?_⟩
    have h1 := evalHamiltonian_joint_convex hh hφ hφ ha hb y p₁ p₂
    have hφ_eq : a • φ + b • φ = φ := by
      ext q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * φ q + b * φ q = (a + b) * φ q := by ring
        _ = φ q := by rw [hab, one_mul]
    rw [hφ_eq] at h1
    simpa [smul_eq_mul] using h1
  obtain ⟨M, hM_nn, hlin⟩ := evalHamiltonian_linear_bounds hh hφ
  have hcoerc : IsCoerciveStaticHamiltonian (evalHamiltonian h φ) := by
    refine ⟨?_, huc, ?_⟩
    · intro R hR
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨h * R + M, ?_⟩
      rintro _ ⟨⟨y, p⟩, ⟨_, hp⟩, rfl⟩
      rw [mem_ball_zero_iff] at hp
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      dsimp only [Function.uncurry]
      have ⟨hl, hu⟩ := hlin y p
      exact ⟨by nlinarith [norm_nonneg p], by nlinarith [norm_nonneg p]⟩
    · rw [Filter.tendsto_atTop]
      intro C
      refine Filter.mem_of_superset
        (Bornology.isBounded_def.mp
          (Metric.isBounded_closedBall (x := (0 : E n)) (r := max ((C + M) / h) 0)))
        fun p hp => ?_
      simp only [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hp
      have hge : (C + M) / h < ‖p‖ := (le_max_left _ _).trans_lt hp
      have hinf_ge : h * ‖p‖ - M ≤ ⨅ y : E n, evalHamiltonian h φ y p :=
        le_ciInf fun y => (hlin y p).1
      have hC_le : C ≤ h * ‖p‖ - M := by
        have hmul := mul_lt_mul_of_pos_left hge hh
        rw [mul_div_cancel₀ _ hh.ne'] at hmul
        linarith
      exact hC_le.trans hinf_ge
  exact ⟨hcont, hper, hconv, hcoerc⟩

/-! ### Auxiliary Lipschitz bound for continuous periodic subsolutions -/

/-- Every continuous `ℤⁿ`-periodic static viscosity subsolution `u` of `λ u + H(y, Du) ≤ 0` on
`ℝⁿ`, with `IsCoerciveStaticHamiltonian H`, is globally Lipschitz.

Unlike `staticViscosity_lipschitz_of_coercive` (which requires a full viscosity solution with
`λ = 1`), this applies to subsolutions alone and arbitrary `λ : ℝ`, using the boundedness of
continuous periodic functions and `IsCoerciveStaticHamiltonian.exists_norm_le_of_le`. -/
theorem staticViscositySubsolution_lipschitz_of_coercive_periodic {n : ℕ}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : AnalysisBase.Domains.IsPeriodic u)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p) u) :
    ∃ C₁ : NNReal, LipschitzWith C₁ u := by
  obtain ⟨M, _, hM⟩ := continuous_isPeriodic_bounded hu_cont hu_per
  obtain ⟨C₁, hC₁⟩ := hH.exists_norm_le_of_le (|lam| * M)
  refine ⟨C₁, AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hu_cont
    fun x p hp => ?_⟩
  have hsub : lam * u x + H x p ≤ 0 := hu_sub.le_zero trivial hp
  have hneg : -(lam * u x) ≤ |lam| * M := by
    calc -(lam * u x) ≤ |lam * u x| := neg_le_abs _
      _ = |lam| * |u x| := abs_mul lam (u x)
      _ ≤ |lam| * M := mul_le_mul_of_nonneg_left (hM x) (abs_nonneg lam)
  exact hC₁ x p (by linarith)

/-! ### Items 2–4: `F_λ`, `G_{z,λ}`, `F_0`, `G_0` (Lemmas 6.1, 6.2, 6.5) -/

/-! `evalSet`, `evalCone`, `evalSetZero` and `evalConeZero` are in
`PDEBase.Spec.HamiltonJacobi.EvaluationCones`. -/

private lemma convex_evalSet_general {n : ℕ} {h lam : ℝ} (hh : 0 < h) :
    Convex ℝ (evalSet (n := n) h lam) := by
  rintro ⟨φ₁, u₁⟩ ⟨hφ₁, hu₁_cont, hu₁_per, hu₁_sub⟩
    ⟨φ₂, u₂⟩ ⟨hφ₂, hu₂_cont, hu₂_per, hu₂_sub⟩ a b ha hb hab
  have hφc : IsPeriodicContinuousOnBall h (a • φ₁ + b • φ₂) :=
    (PeriodicContinuousBall n h).add_mem
      ((PeriodicContinuousBall n h).smul_mem a hφ₁)
      ((PeriodicContinuousBall n h).smul_mem b hφ₂)
  have huc_cont : Continuous (a • u₁ + b • u₂) :=
    (continuous_const.smul hu₁_cont).add (continuous_const.smul hu₂_cont)
  have huc_per : IsPeriodic (a • u₁ + b • u₂) :=
    isPeriodic_add (isPeriodic_smul a hu₁_per) (isPeriodic_smul b hu₂_per)
  have ⟨_, _, hH₁_conv, hH₁_coerc⟩ := evalHamiltonian_properties hh hφ₁
  have ⟨_, _, hH₂_conv, hH₂_coerc⟩ := evalHamiltonian_properties hh hφ₂
  have ⟨_, _, hHc_conv, hHc_coerc⟩ := evalHamiltonian_properties hh hφc
  obtain ⟨C₁, hLip₁⟩ := staticViscositySubsolution_lipschitz_of_coercive_periodic
    hH₁_coerc hu₁_cont hu₁_per hu₁_sub
  obtain ⟨C₂, hLip₂⟩ := staticViscositySubsolution_lipschitz_of_coercive_periodic
    hH₂_coerc hu₂_cont hu₂_per hu₂_sub
  have hLipc : LipschitzWith (⟨a, ha⟩ * C₁ + ⟨b, hb⟩ * C₂) (a • u₁ + b • u₂) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hd1 := hLip₁.dist_le_mul x y
    have hd2 := hLip₂.dist_le_mul x y
    simp only [Real.dist_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd1 hd2 ⊢
    have hcoe : ((⟨a, ha⟩ * C₁ + ⟨b, hb⟩ * C₂ : ℝ≥0) : ℝ) = a * (C₁ : ℝ) + b * (C₂ : ℝ) := by
      rfl
    rw [hcoe]
    have htri : |a * u₁ x + b * u₂ x - (a * u₁ y + b * u₂ y)| ≤
        a * |u₁ x - u₁ y| + b * |u₂ x - u₂ y| := by
      have heq : a * u₁ x + b * u₂ x - (a * u₁ y + b * u₂ y) =
          a * (u₁ x - u₁ y) + b * (u₂ x - u₂ y) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    nlinarith
  have hbdd_of_coerc : ∀ (H : E n → E n → ℝ), IsCoerciveStaticHamiltonian H →
      ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M := fun H hH R hR => by
    obtain ⟨M, hM⟩ := (hH.bdd_ball R hR).subset_closedBall (0 : ℝ)
    refine ⟨M, fun x p hp => ?_⟩
    have hmem : H x p ∈ Metric.closedBall (0 : ℝ) M :=
      hM ⟨(x, p), ⟨trivial, by simpa [mem_ball_zero_iff] using hp⟩, rfl⟩
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hmem
  have hae₁ := (isStaticViscositySubsolution_iff_ae_of_convex (hbdd_of_coerc _ hH₁_coerc)
    hH₁_coerc.uc_ball hH₁_conv hLip₁).mp hu₁_sub
  have hae₂ := (isStaticViscositySubsolution_iff_ae_of_convex (hbdd_of_coerc _ hH₂_coerc)
    hH₂_coerc.uc_ball hH₂_conv hLip₂).mp hu₂_sub
  have haec : ∀ᵐ y ∂volume,
      lam * (a • u₁ + b • u₂) y +
        evalHamiltonian h (a • φ₁ + b • φ₂) y (gradient (a • u₁ + b • u₂) y) ≤ 0 := by
    filter_upwards [hae₁, hae₂, hLip₁.ae_differentiableAt, hLip₂.ae_differentiableAt]
      with y h1 h2 hd1 hd2
    have hgrad : gradient (a • u₁ + b • u₂) y = a • gradient u₁ y + b • gradient u₂ y := by
      have hfd : HasFDerivAt (a • u₁ + b • u₂)
          (a • fderiv ℝ u₁ y + b • fderiv ℝ u₂ y) y :=
        (hd1.hasFDerivAt.const_smul a).add (hd2.hasFDerivAt.const_smul b)
      unfold gradient
      rw [hfd.fderiv, map_add, map_smul, map_smul]
    rw [hgrad]
    have hconv_pt := evalHamiltonian_joint_convex hh hφ₁ hφ₂ ha hb y (gradient u₁ y) (gradient u₂ y)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hsub_c := (isStaticViscositySubsolution_iff_ae_of_convex (hbdd_of_coerc _ hHc_coerc)
    hHc_coerc.uc_ball hHc_conv hLipc).mpr haec
  exact ⟨hφc, huc_cont, huc_per, hsub_c⟩

/-- **Lemma 6.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: F lam convex`, `chapter-convextorus.tex`, lines 116–118; proof lines 161–180):
for `h > 0` and `λ > 0`, the set `F_λ = evalSet h lam` is convex. -/
theorem convex_evalSet {n : ℕ} {h lam : ℝ} (hh : 0 < h) (_hlam : 0 < lam) :
    Convex ℝ (evalSet (n := n) h lam) :=
  convex_evalSet_general hh

private lemma zero_mem_evalSet {n : ℕ} {h lam : ℝ} (hh : 0 < h) :
    ((0 : E n × E n → ℝ), (0 : E n → ℝ)) ∈ evalSet h lam := by
  refine ⟨(PeriodicContinuousBall n h).zero_mem, continuous_const, isPeriodic_const 0, ?_⟩
  refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiffOn_const fun x _ => ?_
  have hgrad : gradient (0 : E n → ℝ) x = 0 := by
    unfold gradient
    have : fderiv ℝ (0 : E n → ℝ) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
    rw [this, map_zero]
  rw [hgrad]
  simp only [Pi.zero_apply, mul_zero, zero_add]
  refine evalHamiltonian_le hh fun v _ => ?_
  simp

private lemma smul_mem_evalSet {n : ℕ} {h lam s : ℝ} (hh : 0 < h) (hs : 0 ≤ s)
    {φ : E n × E n → ℝ} {u : E n → ℝ} (hmem : (φ, u) ∈ evalSet h lam) :
    (s • φ, s • u) ∈ evalSet h lam := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simpa using zero_mem_evalSet (h := h) (lam := lam) hh
  · rcases hmem with ⟨hφ, hu_cont, hu_per, hu_sub⟩
    refine ⟨(PeriodicContinuousBall n h).smul_mem s hφ,
      continuous_const.smul hu_cont, isPeriodic_smul s hu_per, ?_⟩
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro x _ p hp
    have hp' : s⁻¹ • p ∈ AnalysisBase.Convex.frechetSuperdiff u x := by
      rw [AnalysisBase.Convex.mem_frechetSuperdiff] at hp ⊢
      intro ε hε
      filter_upwards [hp (s * ε) (mul_pos hs_pos hε)] with v hv
      simp only [Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real] at hv ⊢
      have hmul : s * u (x + v) ≤ s * (u x + s⁻¹ * inner ℝ p v + ε * ‖v‖) := by
        have hlin : s * (u x + s⁻¹ * inner ℝ p v + ε * ‖v‖) =
            s * u x + inner ℝ p v + s * ε * ‖v‖ := by
          field_simp [hs_pos.ne']
        linarith
      have hdiv := le_of_mul_le_mul_left hmul hs_pos
      linarith
    have hsub := hu_sub.le_zero trivial hp'
    have hH : evalHamiltonian h (s • φ) x p = s * evalHamiltonian h φ x (s⁻¹ • p) := by
      have hp_eq : p = s • (s⁻¹ • p) := by rw [smul_inv_smul₀ hs_pos.ne']
      nth_rw 1 [hp_eq]
      exact evalHamiltonian_smul hh hφ hs_pos.le x (s⁻¹ • p)
    simp only [Pi.smul_apply, smul_eq_mul, hH]
    nlinarith

private lemma evalCone_isConvexCone_general {n : ℕ} {h lam : ℝ} (hh : 0 < h)
    (z : E n) :
    Convex ℝ (evalCone h z lam) ∧
      (0 : E n × E n → ℝ) ∈ evalCone h z lam ∧
      ∀ s : ℝ, 0 ≤ s → ∀ f ∈ evalCone h z lam, s • f ∈ evalCone h z lam := by
  refine ⟨?_, ?_, ?_⟩
  · let Lmap : ((E n × E n → ℝ) × (E n → ℝ)) →ₗ[ℝ] (E n × E n → ℝ) :=
      { toFun := fun p q => p.1 q - lam * p.2 z
        map_add' := fun p₁ p₂ => by ext q; simp; ring
        map_smul' := fun c p => by ext q; simp; ring }
    have himg : evalCone h z lam = Lmap '' evalSet h lam := by
      ext f; constructor
      · rintro ⟨φ, u, hmem, rfl⟩; exact ⟨(φ, u), hmem, rfl⟩
      · rintro ⟨⟨φ, u⟩, hmem, rfl⟩; exact ⟨φ, u, hmem, rfl⟩
    rw [himg]
    exact (convex_evalSet_general hh).linear_image Lmap
  · refine ⟨0, 0, zero_mem_evalSet hh, ?_⟩
    ext q; simp
  · rintro s hs f ⟨φ, u, hmem, rfl⟩
    refine ⟨s • φ, s • u, smul_mem_evalSet hh hs hmem, ?_⟩
    ext q; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Lemma 6.2** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: G z lam cone`, `chapter-convextorus.tex`, lines 126–128; proof lines 183–192):
for `h > 0`, `λ > 0`, and `z ∈ ℝⁿ`, the evaluation cone `G_{z,λ} = evalCone h z lam` is a convex
cone with vertex at the origin. -/
theorem evalCone_isConvexCone {n : ℕ} {h lam : ℝ} (hh : 0 < h) (_hlam : 0 < lam)
    (z : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (evalCone h z lam) ∧
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) ∈ evalCone h z lam ∧
      ∀ s : ℝ, 0 ≤ s → ∀ f ∈ evalCone h z lam, s • f ∈ evalCone h z lam :=
  evalCone_isConvexCone_general hh z

/-- **Lemma 6.5** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label `lem: F0 G0`,
`chapter-convextorus.tex`, lines 318–328):
for `h > 0`, `F_0 = evalSetZero h` is convex, and `G_0 = evalConeZero h` is a convex cone with
vertex at the origin. -/
theorem evalSetZero_convex_and_evalConeZero_isConvexCone {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Convex ℝ (evalSetZero (n := n) h) ∧
      Convex ℝ (evalConeZero (n := n) h) ∧
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) ∈ evalConeZero (n := n) h ∧
      ∀ s : ℝ, 0 ≤ s → ∀ f ∈ evalConeZero (n := n) h, s • f ∈ evalConeZero (n := n) h := by
  have heq : evalConeZero (n := n) h = evalCone h (0 : E n) 0 := by
    ext f; simp [evalConeZero, evalSetZero, evalCone]
  rw [heq]
  exact ⟨convex_evalSet_general hh, evalCone_isConvexCone_general hh 0⟩

/-! ### Item 5: Proposition 6.7 (`±(v · Dψ(y)) ∈ G_0` and holonomic annihilation) -/

/-- For `ψ ∈ C²(ℝⁿ)` that is `ℤⁿ`-periodic, `(y, v) ↦ ⟪v, ∇ψ(y)⟫` belongs to
`PeriodicContinuousBall n h`. -/
lemma isPeriodicContinuousOnBall_grad_inner {n : ℕ} (h : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    IsPeriodicContinuousOnBall h
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        inner ℝ q.2 (gradient ψ q.1)) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hgrad_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hψ1.continuous_fderiv one_ne_zero)
  refine ⟨(continuous_snd.inner (hgrad_cont.comp continuous_fst)).continuousOn, fun v _ k y => ?_⟩
  simp only [isPeriodic_gradient hψ1 hψ_per k y]

/-- **Proposition 6.7, membership part** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `prop: further on dual of G0`, `chapter-convextorus.tex`, lines 408–424):
for `h > 0` and every `ψ ∈ C²(ℝⁿ)` that is `ℤⁿ`-periodic, both `(y, v) ↦ ⟪v, ∇ψ(y)⟫` and its
negative belong to `G_0 = evalConeZero h`. -/
theorem grad_inner_mem_evalConeZero {n : ℕ} {h : ℝ} (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      inner ℝ q.2 (gradient ψ q.1)) ∈ evalConeZero h ∧
    -(fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      inner ℝ q.2 (gradient ψ q.1)) ∈ evalConeZero h := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hφ := isPeriodicContinuousOnBall_grad_inner h hψ hψ_per
  refine ⟨⟨ψ, hφ, hψ.continuous, hψ_per, ?_⟩,
    ⟨-ψ, (PeriodicContinuousBall n h).neg_mem hφ, hψ.continuous.neg, isPeriodic_neg hψ_per, ?_⟩⟩
  · refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ hψ1.contDiffOn fun x _ => ?_
    simp only [zero_mul, zero_add]
    refine evalHamiltonian_le hh fun v _ => ?_
    rw [real_inner_comm v (gradient ψ x), sub_self]
  · refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ hψ1.neg.contDiffOn fun x _ => ?_
    simp only [zero_mul, zero_add]
    have hgrad_neg : gradient (-ψ) x = -gradient ψ x := by
      unfold gradient
      have hfd : HasFDerivAt (-ψ) (-fderiv ℝ ψ x) x :=
        (hψ1.differentiable one_ne_zero x).hasFDerivAt.neg
      rw [hfd.fderiv, map_neg]
    rw [hgrad_neg]
    refine evalHamiltonian_le hh fun v _ => ?_
    simp only [Pi.neg_apply, inner_neg_left, sub_neg_eq_add]
    rw [real_inner_comm v (gradient ψ x)]
    linarith

/-- **Proposition 6.7, linear-functional part** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `prop: further on dual of G0`, `chapter-convextorus.tex`, lines 408–424):
every `ℝ`-linear functional `Λ` on `PeriodicContinuousBall n h` that is nonnegative on `G_0`
vanishes on `(y, v) ↦ ⟪v, ∇ψ(y)⟫` for every `ℤⁿ`-periodic `ψ ∈ C²(ℝⁿ)`. -/
theorem linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Λ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hΛ : ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ Λ f)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    Λ ⟨fun q => inner ℝ q.2 (gradient ψ q.1),
      isPeriodicContinuousOnBall_grad_inner h hψ hψ_per⟩ = 0 := by
  have ⟨hpos, hneg⟩ := grad_inner_mem_evalConeZero hh hψ hψ_per
  let g : PeriodicContinuousBall n h :=
    ⟨fun q => inner ℝ q.2 (gradient ψ q.1), isPeriodicContinuousOnBall_grad_inner h hψ hψ_per⟩
  have h1 : 0 ≤ Λ g := hΛ g hpos
  have h2 : 0 ≤ Λ (-g) := hΛ (-g) hneg
  rw [map_neg] at h2
  linarith

/-! ### Item 6: Nonnegativity remark (`chapter-convextorus.tex`, lines 140–143, 334) -/

/-- **Nonnegativity remark, membership part** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 140–143 and 334):
for every `φ` continuous on `ℝⁿ × closedBall 0 h`, `ℤⁿ`-periodic in `y`, and nonnegative on
`ℝⁿ × closedBall 0 h`, we have `(φ, 0) ∈ F_λ` (for every `λ : ℝ`). -/
theorem pair_zero_mem_evalSet_of_nonneg {n : ℕ} {h lam : ℝ} (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsPeriodicContinuousOnBall h φ)
    (hφ_nn : ∀ y, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h, 0 ≤ φ (y, v)) :
    (φ, (0 : EuclideanSpace ℝ (Fin n) → ℝ)) ∈ evalSet h lam := by
  refine ⟨hφ, continuous_const, isPeriodic_const 0, ?_⟩
  refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiffOn_const fun x _ => ?_
  have hgrad : gradient (0 : E n → ℝ) x = 0 := by
    unfold gradient
    have : fderiv ℝ (0 : E n → ℝ) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
    rw [this, map_zero]
  rw [hgrad]
  simp only [Pi.zero_apply, mul_zero, zero_add]
  refine evalHamiltonian_le hh fun v hv => ?_
  simp only [inner_zero_left, zero_sub, neg_nonpos]
  exact hφ_nn x v hv

/-- **Nonnegativity remark, linear-functional part** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 140–143 and 334):
every `ℝ`-linear functional `Λ` on `PeriodicContinuousBall n h` that is nonnegative on `G_{z,λ}`
(for any `λ : ℝ`, including `λ > 0` and `λ = 0`) is nonnegative on every nonnegative
`f ∈ PeriodicContinuousBall n h`. -/
theorem linearMap_nonneg_of_nonneg_on_evalCone {n : ℕ} {h lam : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin n))
    (Λ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hΛ : ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalCone h z lam → 0 ≤ Λ f)
    (f : PeriodicContinuousBall n h)
    (hf_nn : ∀ y, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h,
      0 ≤ f.1 (y, v)) :
    0 ≤ Λ f := by
  refine hΛ f ⟨f.1, 0, pair_zero_mem_evalSet_of_nonneg hh f.2 hf_nn, ?_⟩
  ext q; simp

end PDEBase.HamiltonJacobi
