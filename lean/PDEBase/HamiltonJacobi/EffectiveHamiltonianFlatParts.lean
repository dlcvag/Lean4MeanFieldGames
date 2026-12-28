/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex
import AnalysisBase.Sobolev.CylinderPeriodicExtension
import PDEBase.Spec.HamiltonJacobi.FlatParts

/-!
# Flat parts of the effective Hamiltonian

This file formalizes Section 4.4.2 ("Flat parts of `H̄`") of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`), for the mechanical
Hamiltonian `H(y, p) = ½ |p|² - V(y)` with `V` continuous, `ℤⁿ`-periodic and `min V = 0`:

* **Definition 4.22** (lines 1238–1242): `HasFlatPartAtMin`, a flat part at the minimum value,
  defined in `PDEBase.Spec.HamiltonJacobi.FlatParts`.
* **Theorem 4.23** (`thm: flat part H bar`, statement lines 1253–1258, proof lines 1266–1304):
  if every zero of `V` in `[0, 1]ⁿ` lies in the open cube `(0, 1)ⁿ`, then `H̄ = 0` on a ball
  around `0`, so `H̄` has a flat part at `0`.
* **Example 4.25** (lines 1348–1366): in dimension `2` with `V(y₁, y₂) = Ṽ(y₁)`,
  `H̄(p₁, p₂) = K̄(p₁) + ½ p₂²`, and `H̄` has no flat part at its minimum.

The torus `𝕋ⁿ` is not used: periodic functions live on `ℝⁿ = EuclideanSpace ℝ (Fin n)`.

## Proof outline

1. By Lemma 4.21 (`effectiveHamiltonian_half_sq_sub`), `min H̄ = H̄(0) = 0`.
2. For Theorem 4.23, `K₀ = {y ∈ [0, 1]ⁿ | V y = 0}` is compact inside `openUnitCell n`. A closed
   thickening `cthickening δ K₀ ⊆ openUnitCell n` gives open neighborhoods
   `K₀ ⊆ U₁ ⊆ closure U₁ ⊆ U₂ ⊆ closure U₂ ⊆ openUnitCell n`, a lower bound `ε₀ > 0` for `V` on
   `[0, 1]ⁿ \ U₁`, and a smooth `[0, 1]`-cutoff `χ` equal to `1` on `closure U₁` supported in `U₂`.
   Extending `φ₀(y) = -χ(y) ⟪p, y⟫` periodically by `latticeSum` yields a `C¹` periodic test
   function `φ` satisfying `½ |p + ∇φ|² - V ≤ 0` everywhere when `‖p‖` is small, so `H̄(p) = 0`.
3. For Example 4.25, lifting a 1D viscosity cell solution `w` for `K` at `single 0 (p 0)` to
   `v(y) = w(single 0 (y 0))` gives a continuous periodic viscosity solution of the 2D cell problem
   at `K̄(p₁) + ½ p₂²`, forcing `H̄(p) = K̄(p₁) + ½ p₂²` and precluding an open neighborhood of
   minimizers.

## Main declarations

* `PDEBase.HamiltonJacobi.HasFlatPartAtMin`
* `PDEBase.HamiltonJacobi.hasFlatPartAtMin_iff_of_isMinOn`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_eq_zero_near_zero`
* `PDEBase.HamiltonJacobi.hasFlatPartAtMin_effectiveHamiltonian_half_sq_sub`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_fst`
* `PDEBase.HamiltonJacobi.not_hasFlatPartAtMin_half_sq_sub_fst`
* `PDEBase.HamiltonJacobi.not_trap_half_sq_sub_fst`
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains AnalysisBase.Sobolev.CylinderPeriodicExtension
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Private helpers -/

private lemma exists_euclideanCell_shift {n : ℕ} (y : Eu n) :
    ∃ k : Fin n → ℤ, y - WithLp.toLp 2 (fun i => (k i : ℝ)) ∈ euclideanCell n := by
  refine ⟨fun i => ⌈y i⌉ - 1, fun i => ?_⟩
  have h1 := Int.le_ceil (y i)
  have h2 := Int.ceil_lt_add_one (y i)
  simp only [PiLp.sub_apply, Int.cast_sub, Int.cast_one]
  constructor <;> linarith

private lemma isOpen_openUnitCell (n : ℕ) : IsOpen (openUnitCell n) := by
  have h : openUnitCell n = ⋂ i : Fin n, {x : Eu n | x i ∈ Ioo (0 : ℝ) 1} := by
    ext x
    simp [openUnitCell]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private lemma gradient_neg_mul_inner {n : ℕ} {χ : Eu n → ℝ} (hχ : ContDiff ℝ 1 χ) (p y : Eu n) :
    gradient (fun z => -(χ z * ⟪p, z⟫)) y =
      -(χ y • p + ⟪p, y⟫ • gradient χ y) := by
  have hχd : DifferentiableAt ℝ χ y := hχ.differentiable one_ne_zero y
  let Lp : StrongDual ℝ (Eu n) := InnerProductSpace.toDual ℝ (Eu n) p
  have heq : (fun z : Eu n => ⟪p, z⟫) = ⇑Lp := by
    ext z
    exact InnerProductSpace.toDual_apply_apply.symm
  have hlind : DifferentiableAt ℝ (fun z : Eu n => ⟪p, z⟫) y := by
    rw [heq]
    exact Lp.differentiableAt
  have hlinf : fderiv ℝ (fun z : Eu n => ⟪p, z⟫) y = Lp := by
    rw [heq]
    exact Lp.fderiv
  simp only [gradient, fderiv_fun_neg, fderiv_fun_mul hχd hlind, hlinf,
    map_neg, map_add, map_smul]
  dsimp only [Lp]
  rw [LinearIsometryEquiv.symm_apply_apply]

private lemma norm_single_eq_abs {m : ℕ} (i : Fin m) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  have hsq : ‖EuclideanSpace.single i a‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
    · intro j _ hj
      simp [EuclideanSpace.single, hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  nlinarith [norm_nonneg (EuclideanSpace.single i a), abs_nonneg a]

/-! ### Definition 4.22: flat parts at the minimum

`HasFlatPartAtMin` is defined in `PDEBase.Spec.HamiltonJacobi.FlatParts`. -/

/-- Equivalence between `HasFlatPartAtMin` and nonempty interior of the minimum level set when a
global minimum `p₀` is attained (Tran, `chapter-periodic.tex`, lines 1238–1242). -/
theorem hasFlatPartAtMin_iff_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn f Set.univ p₀) :
    HasFlatPartAtMin f ↔ (interior {p | f p = f p₀}).Nonempty := by
  have hset : {p | IsMinOn f Set.univ p} = {p | f p = f p₀} := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isMinOn_univ_iff]
    constructor
    · intro hp
      exact le_antisymm (hp p₀) (isMinOn_univ_iff.mp hmin p)
    · intro hp q
      rw [hp]
      exact isMinOn_univ_iff.mp hmin q
  simp [HasFlatPartAtMin, hset]

/-! ### Theorem 4.23: trapped zero set produces a flat part at `0` -/

/-- **Theorem 4.23, quantitative version** (Tran, `thm: flat part H bar`,
`chapter-periodic.tex`, statement lines 1253–1258, proof lines 1266–1304): for
`H(y, p) = ½ |p|² - V(y)` with `V` continuous, `ℤⁿ`-periodic, `0 ≤ V`, `V y₀ = 0`, and every zero
of `V` in `[0, 1]ⁿ` lying in `(0, 1)ⁿ` (which is equivalent to compact containment
`{V = 0} ⊂⊂ (0, 1)ⁿ`), there exists `r > 0` such that `H̄(p) = 0` for all `‖p‖ < r`. -/
theorem effectiveHamiltonian_half_sq_sub_eq_zero_near_zero {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V)
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y))
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (htrap : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → V y = 0 →
      ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r > 0, ∀ p, ‖p‖ < r → effectiveHamiltonian hH p = 0 := by
  have hmin := effectiveHamiltonian_half_sq_sub hV hH hVnn hy₀
  have hVp : IsPeriodic V := fun k y => by
    have h := hH.periodic k y 0
    linarith
  -- Compact zero set `K₀ = {y ∈ [0, 1]ⁿ | V y = 0} ⊂ U₁ ⊂⊂ U₂ ⊂⊂ (0, 1)ⁿ`
  let K₀ : Set (Eu n) := cellCube n ∩ {y | V y = 0}
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_cellCube n).inter_right (isClosed_eq hV continuous_const)
  have hK₀_sub : K₀ ⊆ openUnitCell n := fun y hy => htrap y hy.1 hy.2
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    hK₀_comp.exists_cthickening_subset_open (isOpen_openUnitCell n) hK₀_sub
  let U₁ : Set (Eu n) := Metric.thickening (δ / 3) K₀
  let U₂ : Set (Eu n) := Metric.thickening (2 * δ / 3) K₀
  have hK₀_U₁ : K₀ ⊆ U₁ := Metric.self_subset_thickening (by linarith) K₀
  have hU₁_open : IsOpen U₁ := Metric.isOpen_thickening
  have hU₂_open : IsOpen U₂ := Metric.isOpen_thickening
  have hU₁_cl_U₂ : closure U₁ ⊆ U₂ :=
    (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' (by linarith) (by linarith) K₀)
  have hU₂_cl_cell : closure U₂ ⊆ openUnitCell n :=
    (Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_subset_thickening' hδ (by linarith) K₀).trans
        ((Metric.thickening_subset_cthickening δ K₀).trans hδ_sub))
  -- Strictly positive lower bound `ε₀` for `V` on `[0, 1]ⁿ \ U₁`
  have hcomp_diff : IsCompact (cellCube n \ U₁) := (isCompact_cellCube n).diff hU₁_open
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ y ∈ cellCube n \ U₁, ε₀ ≤ V y := by
    by_cases hne : (cellCube n \ U₁).Nonempty
    · obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := hcomp_diff.exists_isMinOn hne hV.continuousOn
      have hy₁_ne : V y₁ ≠ 0 := fun hz => hy₁_mem.2 (hK₀_U₁ ⟨hy₁_mem.1, hz⟩)
      exact ⟨V y₁, lt_of_le_of_ne (hVnn y₁) (Ne.symm hy₁_ne), fun y hy => hy₁_min hy⟩
    · refine ⟨1, one_pos, fun y hy => False.elim (hne ⟨y, hy⟩)⟩
  -- Smooth cutoff `χ : ℝⁿ → [0, 1]` with `χ = 1` on `closure U₁` and `support χ = U₂`
  obtain ⟨χ, hχ_cd', hχ_range, hχ_supp, hχ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (1 : ℕ∞)) hU₂_open isClosed_closure hU₁_cl_U₂
  have hχ_cd : ContDiff ℝ 1 χ := hχ_cd'.of_le (by simp)
  -- Uniform bounds on `‖y‖` and `‖gradient χ y‖` on `[0, 1]ⁿ`
  obtain ⟨M_y0, hM_y0⟩ := (isCompact_cellCube n).isBounded.subset_closedBall (0 : Eu n)
  let M_y : ℝ := max M_y0 0
  have hM_y_nonneg : 0 ≤ M_y := le_max_right _ _
  have hM_y_bound : ∀ y ∈ cellCube n, ‖y‖ ≤ M_y := fun y hy => by
    have := hM_y0 hy
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left _ _)
  have hK_grad : IsCompact ((fun y => ‖gradient χ y‖) '' cellCube n) :=
    (isCompact_cellCube n).image (continuous_norm.comp (continuous_gradient hχ_cd))
  obtain ⟨M_g0, hM_g0⟩ := hK_grad.isBounded.subset_closedBall (0 : ℝ)
  let M_g : ℝ := max M_g0 0
  have hM_g_nonneg : 0 ≤ M_g := le_max_right _ _
  have hM_g_bound : ∀ y ∈ cellCube n, ‖gradient χ y‖ ≤ M_g := fun y hy => by
    have := hM_g0 ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  let C : ℝ := 1 + M_y * M_g
  have hC_pos : 0 < C := by
    have : 0 ≤ M_y * M_g := mul_nonneg hM_y_nonneg hM_g_nonneg
    dsimp only [C]
    linarith
  let r : ℝ := Real.sqrt (2 * ε₀) / C
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (by linarith)) hC_pos
  refine ⟨r, hr_pos, fun p hp => le_antisymm ?_ (hmin.2 p)⟩
  -- For `‖p‖ < r`, extend `φ₀(y) = -χ(y) ⟪p, y⟫` periodically by `latticeSum`
  let φ₀ : Eu n → ℝ := fun y => -(χ y * ⟪p, y⟫)
  let ψ : ℝ × Eu n → ℝ := fun z => φ₀ z.2
  let φ : Eu n → ℝ := fun y => latticeSum ψ (0, y)
  have hlin_cd : ContDiff ℝ 1 (fun y : Eu n => ⟪p, y⟫) := by
    have heq : (fun y : Eu n => ⟪p, y⟫) = (InnerProductSpace.toDual ℝ (Eu n) p) := by
      ext y
      exact InnerProductSpace.toDual_apply_apply.symm
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (Eu n) p).contDiff
  have hφ₀_cd : ContDiff ℝ 1 φ₀ := (hχ_cd.mul hlin_cd).neg
  have hψ_cd : ContDiff ℝ 1 ψ := hφ₀_cd.comp contDiff_snd
  have hψ_tsupp : tsupport ψ ⊆ Set.univ ×ˢ openUnitCell n := by
    have hsupp_sub : Function.support ψ ⊆ Set.univ ×ˢ closure U₂ := by
      rintro ⟨t, y⟩ hz
      refine ⟨trivial, ?_⟩
      have hχ_ne : χ y ≠ 0 := by
        intro h0
        apply hz
        simp [ψ, φ₀, h0]
      exact subset_closure (by rwa [← hχ_supp])
    have hts : tsupport ψ ⊆ Set.univ ×ˢ closure U₂ :=
      closure_minimal hsupp_sub (isClosed_univ.prod isClosed_closure)
    exact hts.trans (Set.prod_mono Subset.rfl hU₂_cl_cell)
  have hφ_cd : ContDiff ℝ 1 φ :=
    (contDiff_latticeSum hψ_cd hψ_tsupp).comp (contDiff_const.prodMk contDiff_id)
  have hφ_per : IsPeriodic φ := fun k y => latticeSum_periodic 0 k y
  have hgrad_cell : ∀ y ∈ euclideanCell n, gradient φ y = gradient φ₀ y := fun y hy => by
    let ι : Eu n → ℝ × Eu n := fun z => ((0 : ℝ), z)
    have hι_cd : ContDiff ℝ 1 ι := contDiff_const.prodMk contDiff_id
    have hι_d : DifferentiableAt ℝ ι y := hι_cd.differentiable one_ne_zero y
    have hl_d : DifferentiableAt ℝ (latticeSum ψ) (ι y) :=
      (contDiff_latticeSum hψ_cd hψ_tsupp).differentiable one_ne_zero (0, y)
    have hψ_d : DifferentiableAt ℝ ψ (ι y) := hψ_cd.differentiable one_ne_zero (0, y)
    have hf1 : fderiv ℝ φ y = (fderiv ℝ (latticeSum ψ) (0, y)).comp (fderiv ℝ ι y) :=
      fderiv_comp (f := ι) (g := latticeSum ψ) y hl_d hι_d
    have hf2 : fderiv ℝ φ₀ y = (fderiv ℝ ψ (0, y)).comp (fderiv ℝ ι y) :=
      fderiv_comp (f := ι) (g := ψ) y hψ_d hι_d
    have hf_eq : fderiv ℝ φ y = fderiv ℝ φ₀ y := by
      rw [hf1, hf2, fderiv_latticeSum_on_cell hψ_cd hψ_tsupp 0 hy]
    simp only [gradient, hf_eq]
  have hcell_le : ∀ y ∈ euclideanCell n, 1 / 2 * ‖p + gradient φ y‖ ^ 2 - V y ≤ 0 := by
    intro y hy
    rw [hgrad_cell y hy]
    have hy_cube : y ∈ cellCube n := fun i => ⟨(hy i).1.le, (hy i).2⟩
    by_cases hyU₁ : y ∈ U₁
    · have hχ_one_y : χ y = 1 := (hχ_one y).mp (subset_closure hyU₁)
      have hχ_ev : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [hU₁_open.mem_nhds hyU₁] with z hz
        exact (hχ_one z).mp (subset_closure hz)
      have hf_zero : fderiv ℝ χ y = 0 := by
        rw [hχ_ev.fderiv_eq]
        exact fderiv_const_apply (1 : ℝ)
      have hgrad_zero : gradient χ y = 0 := by
        simp [gradient, hf_zero]
      have hp_zero : p + gradient φ₀ y = 0 := by
        dsimp only [φ₀]
        rw [gradient_neg_mul_inner hχ_cd p y, hχ_one_y, hgrad_zero]
        simp
      rw [hp_zero, norm_zero]
      have := hVnn y
      linarith
    · have hy_diff : y ∈ cellCube n \ U₁ := ⟨hy_cube, hyU₁⟩
      have hV_ge : ε₀ ≤ V y := hε₀_le y hy_diff
      have hχ_mem : χ y ∈ Icc (0 : ℝ) 1 := hχ_range ⟨y, rfl⟩
      have h1χ : |1 - χ y| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hχ_mem.1, hχ_mem.2]
      have hsum_eq : p + gradient φ₀ y = (1 - χ y) • p - ⟪p, y⟫ • gradient χ y := by
        dsimp only [φ₀]
        rw [gradient_neg_mul_inner hχ_cd p y]
        module
      have hnorm_le : ‖p + gradient φ₀ y‖ ≤ C * ‖p‖ := by
        rw [hsum_eq]
        have htri := norm_sub_le ((1 - χ y) • p) (⟪p, y⟫ • gradient χ y)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri
        have hterm1 : |1 - χ y| * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right h1χ (norm_nonneg p)
        have hcs : |⟪p, y⟫| ≤ ‖p‖ * M_y :=
          (abs_real_inner_le_norm p y).trans
            (mul_le_mul_of_nonneg_left (hM_y_bound y hy_cube) (norm_nonneg p))
        have hterm2 : |⟪p, y⟫| * ‖gradient χ y‖ ≤ (‖p‖ * M_y) * M_g :=
          mul_le_mul hcs (hM_g_bound y hy_cube) (norm_nonneg _)
            (mul_nonneg (norm_nonneg p) hM_y_nonneg)
        have hC_eq : C * ‖p‖ = 1 * ‖p‖ + (‖p‖ * M_y) * M_g := by
          dsimp only [C]
          ring
        linarith
      have hCp_lt : C * ‖p‖ < Real.sqrt (2 * ε₀) := by
        have hp' : C * ‖p‖ < C * r := mul_lt_mul_of_pos_left hp hC_pos
        have hr' : C * r = Real.sqrt (2 * ε₀) := by
          dsimp only [r]
          field_simp
        linarith
      have hsq_le : ‖p + gradient φ₀ y‖ ^ 2 ≤ 2 * ε₀ := by
        have h1 : ‖p + gradient φ₀ y‖ ^ 2 ≤ (C * ‖p‖) ^ 2 := by
          nlinarith [norm_nonneg (p + gradient φ₀ y)]
        have h2 : (C * ‖p‖) ^ 2 ≤ (Real.sqrt (2 * ε₀)) ^ 2 := by
          nlinarith [mul_nonneg hC_pos.le (norm_nonneg p), Real.sqrt_nonneg (2 * ε₀)]
        rw [Real.sq_sqrt (by linarith)] at h2
        exact h1.trans h2
      linarith
  refine hH.effectiveHamiltonian_le_of_contDiff p hφ_cd hφ_per fun y => ?_
  obtain ⟨k, hk⟩ := exists_euclideanCell_shift y
  have h1 := hcell_le (y - WithLp.toLp 2 (fun i => (k i : ℝ))) hk
  have heqV : V (y - WithLp.toLp 2 (fun i => (k i : ℝ))) = V y := by
    have := hVp k (y - WithLp.toLp 2 (fun i => (k i : ℝ)))
    rw [sub_add_cancel] at this
    exact this.symm
  have heqG : gradient φ (y - WithLp.toLp 2 (fun i => (k i : ℝ))) = gradient φ y := by
    have := gradient_periodic hφ_per k (y - WithLp.toLp 2 (fun i => (k i : ℝ)))
    rw [sub_add_cancel] at this
    exact this.symm
  rwa [heqV, heqG] at h1

/-- **Theorem 4.23** (Tran, `thm: flat part H bar`, `chapter-periodic.tex`, statement lines
1253–1258, proof lines 1266–1304): under the hypotheses of
`effectiveHamiltonian_half_sq_sub_eq_zero_near_zero`, the effective Hamiltonian has a flat part at
its minimum value `0`. -/
theorem hasFlatPartAtMin_effectiveHamiltonian_half_sq_sub {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V)
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y))
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (htrap : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → V y = 0 →
      ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    HasFlatPartAtMin (effectiveHamiltonian hH) := by
  have hmin_all := effectiveHamiltonian_half_sq_sub hV hH hVnn hy₀
  have hmin0 : IsMinOn (effectiveHamiltonian hH) Set.univ (0 : Eu n) :=
    isMinOn_univ_iff.mpr fun p => by rw [hmin_all.1]; exact hmin_all.2 p
  rw [hasFlatPartAtMin_iff_of_isMinOn hmin0, hmin_all.1]
  obtain ⟨r, hr, hzero⟩ :=
    effectiveHamiltonian_half_sq_sub_eq_zero_near_zero hV hH hVnn hy₀ htrap
  have hsub : Metric.ball (0 : Eu n) r ⊆ {p | effectiveHamiltonian hH p = 0} :=
    fun p hp => hzero p (by simpa [mem_ball_zero_iff] using hp)
  exact ⟨0, interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hr)⟩

/-! ### Example 4.25: a 2D potential depending on one variable has no flat part -/

private lemma isSupergradient_lift2_snd_eq_zero {w : Eu 1 → ℝ} {x q : Eu 2}
    (h : AnalysisBase.Convex.IsSupergradient
      (fun y : Eu 2 => w (EuclideanSpace.single (0 : Fin 1) (y 0))) x q) :
    q 1 = 0 := by
  have h_abs : ∀ ε : ℝ, 0 < ε → |q 1| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
    set t : ℝ := δ / 2 with ht
    have ht_pos : 0 < t := half_pos hδ
    let hp : Eu 2 := t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let hm : Eu 2 := (-t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hnorm_p : ‖hp‖ = t := by
      dsimp only [hp]
      rw [norm_smul, norm_single_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos]
      simp
    have hnorm_m : ‖hm‖ = t := by
      dsimp only [hm]
      rw [norm_smul, norm_single_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      simp
    have h_p := hb (show dist hp 0 < δ by rw [dist_zero_right, hnorm_p, ht]; linarith)
    have h_m := hb (show dist hm 0 < δ by rw [dist_zero_right, hnorm_m, ht]; linarith)
    have hx_p : (x + hp) 0 = x 0 := by
      simp [hp, EuclideanSpace.single]
    have hx_m : (x + hm) 0 = x 0 := by
      simp [hm, EuclideanSpace.single]
    have hin_p : inner ℝ q hp = t * q 1 := by
      dsimp only [hp]
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    have hin_m : inner ℝ q hm = -(t * q 1) := by
      dsimp only [hm]
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    dsimp only at h_p h_m
    rw [hx_p, hin_p, hnorm_p] at h_p
    rw [hx_m, hin_m, hnorm_m] at h_m
    have h1 : t * q 1 ≤ t * ε := by
      nlinarith
    have h2 : t * (-ε) ≤ t * q 1 := by
      nlinarith
    rw [abs_le]
    exact ⟨le_of_mul_le_mul_left h2 ht_pos, le_of_mul_le_mul_left h1 ht_pos⟩
  have hle : |q 1| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    simpa using h_abs ε hε
  exact abs_nonpos_iff.mp hle

private lemma isSupergradient_lift2_fst {w : Eu 1 → ℝ} {x q : Eu 2}
    (h : AnalysisBase.Convex.IsSupergradient
      (fun y : Eu 2 => w (EuclideanSpace.single (0 : Fin 1) (y 0))) x q) :
    AnalysisBase.Convex.IsSupergradient w (EuclideanSpace.single (0 : Fin 1) (x 0))
      (EuclideanSpace.single (0 : Fin 1) (q 0)) := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h₁ hh₁ => ?_⟩
  let h₂ : Eu 2 := EuclideanSpace.single (0 : Fin 2) (h₁ 0)
  have hnorm_le : ‖h₂‖ ≤ ‖h₁‖ := by
    dsimp only [h₂]
    rw [norm_single_eq_abs]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h₁ 0
  have hh₂ : dist h₂ 0 < δ := by
    rw [dist_zero_right] at hh₁ ⊢
    exact hnorm_le.trans_lt hh₁
  have h_ineq := hb hh₂
  have hx2 : (x + h₂) 0 = x 0 + h₁ 0 := by
    simp [h₂, EuclideanSpace.single]
  have hs_add : EuclideanSpace.single (0 : Fin 1) (x 0) + h₁ =
      EuclideanSpace.single (0 : Fin 1) (x 0 + h₁ 0) := by
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  have hin : inner ℝ q h₂ = inner ℝ (EuclideanSpace.single (0 : Fin 1) (q 0)) h₁ := by
    dsimp only [h₂]
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  dsimp only at h_ineq
  rw [hx2, ← hs_add, hin] at h_ineq
  have heps : ε * ‖h₂‖ ≤ ε * ‖h₁‖ := mul_le_mul_of_nonneg_left hnorm_le hε.le
  linarith

private lemma isSubgradient_lift2_snd_eq_zero {w : Eu 1 → ℝ} {x q : Eu 2}
    (h : AnalysisBase.Convex.IsSubgradient
      (fun y : Eu 2 => w (EuclideanSpace.single (0 : Fin 1) (y 0))) x q) :
    q 1 = 0 := by
  have h_abs : ∀ ε : ℝ, 0 < ε → |q 1| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
    set t : ℝ := δ / 2 with ht
    have ht_pos : 0 < t := half_pos hδ
    let hp : Eu 2 := t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let hm : Eu 2 := (-t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hnorm_p : ‖hp‖ = t := by
      dsimp only [hp]
      rw [norm_smul, norm_single_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos]
      simp
    have hnorm_m : ‖hm‖ = t := by
      dsimp only [hm]
      rw [norm_smul, norm_single_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      simp
    have h_p := hb (show dist hp 0 < δ by rw [dist_zero_right, hnorm_p, ht]; linarith)
    have h_m := hb (show dist hm 0 < δ by rw [dist_zero_right, hnorm_m, ht]; linarith)
    have hx_p : (x + hp) 0 = x 0 := by
      simp [hp, EuclideanSpace.single]
    have hx_m : (x + hm) 0 = x 0 := by
      simp [hm, EuclideanSpace.single]
    have hin_p : inner ℝ q hp = t * q 1 := by
      dsimp only [hp]
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    have hin_m : inner ℝ q hm = -(t * q 1) := by
      dsimp only [hm]
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    dsimp only at h_p h_m
    rw [hx_p, hin_p, hnorm_p] at h_p
    rw [hx_m, hin_m, hnorm_m] at h_m
    have h1 : t * (-ε) ≤ t * q 1 := by
      nlinarith
    have h2 : t * q 1 ≤ t * ε := by
      nlinarith
    rw [abs_le]
    exact ⟨le_of_mul_le_mul_left h1 ht_pos, le_of_mul_le_mul_left h2 ht_pos⟩
  have hle : |q 1| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    simpa using h_abs ε hε
  exact abs_nonpos_iff.mp hle

private lemma isSubgradient_lift2_fst {w : Eu 1 → ℝ} {x q : Eu 2}
    (h : AnalysisBase.Convex.IsSubgradient
      (fun y : Eu 2 => w (EuclideanSpace.single (0 : Fin 1) (y 0))) x q) :
    AnalysisBase.Convex.IsSubgradient w (EuclideanSpace.single (0 : Fin 1) (x 0))
      (EuclideanSpace.single (0 : Fin 1) (q 0)) := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h₁ hh₁ => ?_⟩
  let h₂ : Eu 2 := EuclideanSpace.single (0 : Fin 2) (h₁ 0)
  have hnorm_le : ‖h₂‖ ≤ ‖h₁‖ := by
    dsimp only [h₂]
    rw [norm_single_eq_abs]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h₁ 0
  have hh₂ : dist h₂ 0 < δ := by
    rw [dist_zero_right] at hh₁ ⊢
    exact hnorm_le.trans_lt hh₁
  have h_ineq := hb hh₂
  have hx2 : (x + h₂) 0 = x 0 + h₁ 0 := by
    simp [h₂, EuclideanSpace.single]
  have hs_add : EuclideanSpace.single (0 : Fin 1) (x 0) + h₁ =
      EuclideanSpace.single (0 : Fin 1) (x 0 + h₁ 0) := by
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  have hin : inner ℝ q h₂ = inner ℝ (EuclideanSpace.single (0 : Fin 1) (q 0)) h₁ := by
    dsimp only [h₂]
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  dsimp only at h_ineq
  rw [hx2, ← hs_add, hin] at h_ineq
  have heps : ε * ‖h₂‖ ≤ ε * ‖h₁‖ := mul_le_mul_of_nonneg_left hnorm_le hε.le
  linarith

/-- **Example 4.25, dimension-splitting formula** (Tran, `chapter-periodic.tex`, lines
1348–1366): for `V(y₁, y₂) = V₀(y₁)`, `H̄(p₁, p₂) = K̄(p₁) + ½ p₂²`, where `K̄` is the 1D
effective Hamiltonian of `K(y₁, p₁) = ½ |p₁|² - V₀(y₁)` (the binder is named `V₀` because Lean 4
rejects `Ṽ` as an identifier). The book states the formula without proof ("it is clear"); here it
is proved by lifting a 1D periodic viscosity cell solution `w` at `single 0 (p 0)` to
`v(y) = w(single 0 (y 0))`. -/
theorem effectiveHamiltonian_half_sq_sub_fst
    {V₀ : ℝ → ℝ}
    (hK : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 1) => 1 / 2 * ‖p‖ ^ 2 - V₀ (y 0)))
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 2) => 1 / 2 * ‖p‖ ^ 2 - V₀ (y 0)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    effectiveHamiltonian hH p =
      effectiveHamiltonian hK (EuclideanSpace.single (0 : Fin 1) (p 0)) + 1 / 2 * p 1 ^ 2 := by
  let p₁ : Eu 1 := EuclideanSpace.single (0 : Fin 1) (p 0)
  obtain ⟨w, hwc, hwp, hws⟩ := isCellConstant_effectiveHamiltonian hK p₁
  let v : Eu 2 → ℝ := fun y => w (EuclideanSpace.single (0 : Fin 1) (y 0))
  have hsingle_smul : ∀ a : ℝ,
      EuclideanSpace.single (0 : Fin 1) a = a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro a
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  have hvc : Continuous v := by
    have hmap : (fun y : Eu 2 => EuclideanSpace.single (0 : Fin 1) (y 0)) =
        fun y : Eu 2 => y 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
      funext fun y => hsingle_smul (y 0)
    change Continuous (w ∘ fun y : Eu 2 => EuclideanSpace.single (0 : Fin 1) (y 0))
    rw [hmap]
    exact hwc.comp ((PiLp.continuous_apply 2 _ 0).smul continuous_const)
  have hvp : IsPeriodic v := by
    intro k y
    dsimp only [v]
    let k₁ : Fin 1 → ℤ := fun _ => k 0
    have e : EuclideanSpace.single (0 : Fin 1) ((y + WithLp.toLp 2 (fun i => (k i : ℝ))) 0) =
        EuclideanSpace.single (0 : Fin 1) (y 0) + WithLp.toLp 2 (fun i => (k₁ i : ℝ)) := by
      ext i
      fin_cases i
      simp [EuclideanSpace.single, k₁]
    rw [e, hwp k₁]
  have hnorm_split : ∀ q : Eu 2, q 1 = 0 →
      1 / 2 * ‖p + q‖ ^ 2 = 1 / 2 * ‖p₁ + EuclideanSpace.single (0 : Fin 1) (q 0)‖ ^ 2 +
        1 / 2 * p 1 ^ 2 := by
    intro q hq1
    rw [EuclideanSpace.norm_sq_eq (p + q), Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq (p₁ + EuclideanSpace.single (0 : Fin 1) (q 0)), Fin.sum_univ_one]
    simp [p₁, EuclideanSpace.single, hq1, Real.norm_eq_abs, sq_abs]
    ring
  have hcell : IsCellConstant (fun y p' : Eu 2 => 1 / 2 * ‖p'‖ ^ 2 - V₀ (y 0)) p
      (effectiveHamiltonian hK p₁ + 1 / 2 * p 1 ^ 2) := by
    refine ⟨v, hvc, hvp, ?_, ?_⟩
    · rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
      intro y _ q hq
      have hq1 := isSupergradient_lift2_snd_eq_zero hq
      have hq0 := isSupergradient_lift2_fst hq
      have h1 : 1 / 2 * ‖p₁ + EuclideanSpace.single (0 : Fin 1) (q 0)‖ ^ 2 -
          V₀ ((EuclideanSpace.single (0 : Fin 1) (y 0)) 0) - effectiveHamiltonian hK p₁ ≤ 0 :=
        hws.1.le_zero trivial hq0
      have hy0 : (EuclideanSpace.single (0 : Fin 1) (y 0)) 0 = y 0 := by
        simp [EuclideanSpace.single]
      rw [hy0] at h1
      change 1 / 2 * ‖p + q‖ ^ 2 - V₀ (y 0) - (effectiveHamiltonian hK p₁ + 1 / 2 * p 1 ^ 2) ≤ 0
      rw [hnorm_split q hq1]
      linarith
    · rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
      intro y _ q hq
      have hq1 := isSubgradient_lift2_snd_eq_zero hq
      have hq0 := isSubgradient_lift2_fst hq
      have h1 : 0 ≤ 1 / 2 * ‖p₁ + EuclideanSpace.single (0 : Fin 1) (q 0)‖ ^ 2 -
          V₀ ((EuclideanSpace.single (0 : Fin 1) (y 0)) 0) - effectiveHamiltonian hK p₁ :=
        hws.2.nonneg trivial hq0
      have hy0 : (EuclideanSpace.single (0 : Fin 1) (y 0)) 0 = y 0 := by
        simp [EuclideanSpace.single]
      rw [hy0] at h1
      change 0 ≤ 1 / 2 * ‖p + q‖ ^ 2 - V₀ (y 0) - (effectiveHamiltonian hK p₁ + 1 / 2 * p 1 ^ 2)
      rw [hnorm_split q hq1]
      linarith
  exact effectiveHamiltonian_eq_of_isCellConstant hH p hcell

/-- **Example 4.25, absence of a flat part** (Tran, `chapter-periodic.tex`, lines 1348–1366):
for `V(y₁, y₂) = V₀(y₁)` with `V₀` continuous, `0 ≤ V₀`, and `V₀ t₀ = 0`, `H̄` has no flat part at
its minimum value `0`. Generalizes the book's `{Ṽ = 0} = {1/2}` to any continuous potential
attaining `0`. -/
theorem not_hasFlatPartAtMin_half_sq_sub_fst
    {V₀ : ℝ → ℝ} (hV₀ : Continuous V₀)
    (hK : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 1) => 1 / 2 * ‖p‖ ^ 2 - V₀ (y 0)))
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 2) => 1 / 2 * ‖p‖ ^ 2 - V₀ (y 0)))
    (hV₀nn : ∀ t, 0 ≤ V₀ t) {t₀ : ℝ} (ht₀ : V₀ t₀ = 0) :
    ¬ HasFlatPartAtMin (effectiveHamiltonian hH) := by
  have hK_min := effectiveHamiltonian_half_sq_sub (V := fun y : Eu 1 => V₀ (y 0))
    (hV₀.comp (PiLp.continuous_apply 2 _ 0)) hK (fun y => hV₀nn (y 0))
    (y₀ := EuclideanSpace.single (0 : Fin 1) t₀) (by simpa [EuclideanSpace.single] using ht₀)
  have hH_min := effectiveHamiltonian_half_sq_sub (V := fun y : Eu 2 => V₀ (y 0))
    (hV₀.comp (PiLp.continuous_apply 2 _ 0)) hH (fun y => hV₀nn (y 0))
    (y₀ := EuclideanSpace.single (0 : Fin 2) t₀) (by simpa [EuclideanSpace.single] using ht₀)
  have hmin0 : IsMinOn (effectiveHamiltonian hH) Set.univ (0 : Eu 2) :=
    isMinOn_univ_iff.mpr fun p => by rw [hH_min.1]; exact hH_min.2 p
  intro hflat
  rw [hasFlatPartAtMin_iff_of_isMinOn hmin0, hH_min.1] at hflat
  obtain ⟨p, hp⟩ := hflat
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hp_zero : effectiveHamiltonian hH p = 0 := interior_subset hp
  rw [effectiveHamiltonian_half_sq_sub_fst hK hH p] at hp_zero
  have hK_nonneg_p := hK_min.2 (EuclideanSpace.single (0 : Fin 1) (p 0))
  have hp1_sq : p 1 ^ 2 = 0 := by nlinarith
  have hp1 : p 1 = 0 := sq_eq_zero_iff.mp hp1_sq
  let q : Eu 2 := p + (ε / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hq_ball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_single_eq_abs,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    simp [hε]
  have hq_zero : effectiveHamiltonian hH q = 0 := interior_subset (hball hq_ball)
  rw [effectiveHamiltonian_half_sq_sub_fst hK hH q] at hq_zero
  have hK_nonneg_q := hK_min.2 (EuclideanSpace.single (0 : Fin 1) (q 0))
  have hq1_sq : q 1 ^ 2 = 0 := by nlinarith
  have hq1 : q 1 = 0 := sq_eq_zero_iff.mp hq1_sq
  have hq1_val : q 1 = ε / 2 := by
    simp [q, hp1, EuclideanSpace.single]
  linarith

/-- In Example 4.25 (`chapter-periodic.tex`, lines 1353–1357), when `V₀ (1 / 2) = 0`, the trapping
hypothesis `htrap` of Theorem 4.23 fails at `(1/2, 0)`. -/
theorem not_trap_half_sq_sub_fst {V₀ : ℝ → ℝ} (h : V₀ (1 / 2) = 0) :
    ¬ ∀ y : EuclideanSpace ℝ (Fin 2), (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → V₀ (y 0) = 0 →
      ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := by
  intro htrap
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hy_icc : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i
    · simp only [y]
      norm_num
    · simp only [y]
      norm_num
  have hy_zero : V₀ (y 0) = 0 := by
    simpa [y] using h
  have hy1 := htrap y hy_icc hy_zero 1
  simp [y] at hy1

end PDEBase.HamiltonJacobi

end
