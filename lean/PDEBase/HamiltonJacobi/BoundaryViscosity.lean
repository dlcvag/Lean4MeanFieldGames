/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.BoundaryViscosity

/-!
# Viscosity Solutions of Static Boundary Value Problems

This module formalizes Appendix E (`appendix-boundary-value.tex`) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:

* **Definition E.1** (lines 35–58): `IsBoundaryViscositySubsolution`,
  `IsBoundaryViscositySupersolution`, and `IsBoundaryViscositySolution`, together with their
  specializations `IsStateConstraintViscositySolution` (lines 76–90),
  `IsDirichletViscositySolution` (lines 155–171), and `IsNeumannViscositySolution` (lines 239–256),
  and their one-dimensional counterparts on `ℝ` (`isBoundaryViscositySolution_one_iff`).
* **Example E.2** (lines 92–128): state-constraint problem `u + |u' - 1| - 1` on `(-1, 1)` —
  `v ≡ 0` solves the PDE inside but fails the state-constraint condition, while `u(x) = exp(x - 1)`
  is a state-constraint viscosity solution.
* **Example E.4** (lines 174–201): Dirichlet problem `u' - 1 = 0` on `(0, 1)` with `u(0) = u(1) = 0`
  — no classical solution exists, while `u(x) = x` is a Dirichlet viscosity solution.
* **Example E.6** (lines 259–290): Neumann problem `u + u' - x - 1 = 0` on `(0, 1)` with zero
  Neumann datum — `u(x) = x + exp(-x)` is a Neumann viscosity solution although `u'(1) ≠ 0`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private def embed1D : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.symm

private lemma embed1D_apply (t : ℝ) :
    embed1D t = WithLp.toLp 2 (fun _ : Fin 1 => t) := rfl

private lemma embed1D_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    embed1D.symm x = x 0 := rfl

private lemma gradient_comp_embed1D_symm {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) => φ (y 0)) x 0 = deriv φ (x 0) := by
  have h1 : HasDerivAt φ (deriv φ (x 0)) (x 0) :=
    (hφ.differentiable one_ne_zero (x 0)).hasDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp := h1.hasFDerivAt.comp x h2
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) => φ (y 0))
      (embed1D (deriv φ (x 0))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext v
    simp [embed1D_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hgrad.gradient]
  rfl

private lemma deriv_comp_embed1D {Φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (t : ℝ) :
    deriv (fun s : ℝ => Φ (embed1D s)) t = gradient Φ (embed1D t) 0 := by
  have hgrad : HasGradientAt Φ (gradient Φ (embed1D t)) (embed1D t) :=
    (hΦ.differentiable one_ne_zero (embed1D t)).hasGradientAt
  have hfd : HasFDerivAt Φ (innerSL ℝ (gradient Φ (embed1D t))) (embed1D t) :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hemb : HasDerivAt (fun s : ℝ => embed1D s) (embed1D 1) t := by
    simpa using embed1D.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s : ℝ => Φ (embed1D s))
      ((innerSL ℝ (gradient Φ (embed1D t))) (embed1D 1)) t :=
    hfd.comp_hasDerivAt t hemb
  rw [hcomp.deriv, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, embed1D_apply]

/-- Equivalence between Definition E.1 in dimension `n = 1` (`EuclideanSpace ℝ (Fin 1)`) and the
one-dimensional definition on `ℝ` using `deriv`. -/
theorem isBoundaryViscositySolution_one_iff
    (U : Set ℝ) (F B : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsBoundaryViscositySolution
      ((fun t : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => t)) '' U)
      (fun x z p => F (x 0) z (p 0))
      (fun x z p => B (x 0) z (p 0))
      (fun x => u (x 0)) ↔
    IsBoundaryViscositySolution1D U F B u := by
  have hU_eq : ((fun t : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => t)) '' U) = embed1D '' U := rfl
  have hcl : closure (embed1D '' U) = embed1D '' closure U :=
    (embed1D.toHomeomorph.image_closure U).symm
  have hfr : frontier (embed1D '' U) = embed1D '' frontier U :=
    (embed1D.toHomeomorph.image_frontier U).symm
  rw [hU_eq]
  constructor
  · rintro ⟨hsub, hsup⟩
    refine ⟨?_, ?_⟩
    · intro φ hφ x₀ hx₀ hmax
      let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y => φ (y 0)
      have hΦ : ContDiff ℝ 1 Φ := hφ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
      have hx₀' : embed1D x₀ ∈ closure (embed1D '' U) := by rw [hcl]; exact ⟨x₀, hx₀, rfl⟩
      have hmax' : ∀ y ∈ closure (embed1D '' U), y ≠ embed1D x₀ →
          u (y 0) - Φ y < u ((embed1D x₀) 0) - Φ (embed1D x₀) := by
        intro y hy hne
        rw [hcl] at hy
        rcases hy with ⟨t, ht, rfl⟩
        have htn : t ≠ x₀ := fun h => hne (by rw [h])
        exact hmax t ht htn
      have hres := hsub Φ hΦ (embed1D x₀) hx₀' hmax'
      have hgr : gradient Φ (embed1D x₀) 0 = deriv φ x₀ :=
        gradient_comp_embed1D_symm hφ (embed1D x₀)
      refine ⟨fun hxU => ?_, fun hxF => ?_⟩
      · have h1 := hres.1 ⟨x₀, hxU, rfl⟩
        dsimp only at h1
        rw [hgr] at h1
        exact h1
      · have h2 := hres.2 (by rw [hfr]; exact ⟨x₀, hxF, rfl⟩)
        dsimp only at h2
        rw [hgr] at h2
        exact h2
    · intro φ hφ x₀ hx₀ hmin
      let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y => φ (y 0)
      have hΦ : ContDiff ℝ 1 Φ := hφ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
      have hx₀' : embed1D x₀ ∈ closure (embed1D '' U) := by rw [hcl]; exact ⟨x₀, hx₀, rfl⟩
      have hmin' : ∀ y ∈ closure (embed1D '' U), y ≠ embed1D x₀ →
          u ((embed1D x₀) 0) - Φ (embed1D x₀) < u (y 0) - Φ y := by
        intro y hy hne
        rw [hcl] at hy
        rcases hy with ⟨t, ht, rfl⟩
        have htn : t ≠ x₀ := fun h => hne (by rw [h])
        exact hmin t ht htn
      have hres := hsup Φ hΦ (embed1D x₀) hx₀' hmin'
      have hgr : gradient Φ (embed1D x₀) 0 = deriv φ x₀ :=
        gradient_comp_embed1D_symm hφ (embed1D x₀)
      refine ⟨fun hxU => ?_, fun hxF => ?_⟩
      · have h1 := hres.1 ⟨x₀, hxU, rfl⟩
        dsimp only at h1
        rw [hgr] at h1
        exact h1
      · have h2 := hres.2 (by rw [hfr]; exact ⟨x₀, hxF, rfl⟩)
        dsimp only at h2
        rw [hgr] at h2
        exact h2
  · rintro ⟨hsub, hsup⟩
    refine ⟨?_, ?_⟩
    · intro Φ hΦ x₀ hx₀ hmax
      rw [hcl] at hx₀
      rcases hx₀ with ⟨t₀, ht₀, rfl⟩
      let φ : ℝ → ℝ := fun s => Φ (embed1D s)
      have hφ : ContDiff ℝ 1 φ := hΦ.comp embed1D.contDiff
      have hmax' : ∀ y ∈ closure U, y ≠ t₀ → u y - φ y < u t₀ - φ t₀ := by
        intro y hy hne
        have hy' : embed1D y ∈ closure (embed1D '' U) := by rw [hcl]; exact ⟨y, hy, rfl⟩
        have hne' : embed1D y ≠ embed1D t₀ := fun h => hne (embed1D.injective h)
        exact hmax (embed1D y) hy' hne'
      have hres := hsub φ hφ t₀ ht₀ hmax'
      have hgr : deriv φ t₀ = gradient Φ (embed1D t₀) 0 := deriv_comp_embed1D hΦ t₀
      refine ⟨fun hxU => ?_, fun hxF => ?_⟩
      · rcases hxU with ⟨t, ht, heq⟩
        have ht_eq : t = t₀ := embed1D.injective heq
        subst ht_eq
        simpa [embed1D_apply, hgr] using hres.1 ht
      · rw [hfr] at hxF
        rcases hxF with ⟨t, ht, heq⟩
        have ht_eq : t = t₀ := embed1D.injective heq
        subst ht_eq
        simpa [embed1D_apply, hgr] using hres.2 ht
    · intro Φ hΦ x₀ hx₀ hmin
      rw [hcl] at hx₀
      rcases hx₀ with ⟨t₀, ht₀, rfl⟩
      let φ : ℝ → ℝ := fun s => Φ (embed1D s)
      have hφ : ContDiff ℝ 1 φ := hΦ.comp embed1D.contDiff
      have hmin' : ∀ y ∈ closure U, y ≠ t₀ → u t₀ - φ t₀ < u y - φ y := by
        intro y hy hne
        have hy' : embed1D y ∈ closure (embed1D '' U) := by rw [hcl]; exact ⟨y, hy, rfl⟩
        have hne' : embed1D y ≠ embed1D t₀ := fun h => hne (embed1D.injective h)
        exact hmin (embed1D y) hy' hne'
      have hres := hsup φ hφ t₀ ht₀ hmin'
      have hgr : deriv φ t₀ = gradient Φ (embed1D t₀) 0 := deriv_comp_embed1D hΦ t₀
      refine ⟨fun hxU => ?_, fun hxF => ?_⟩
      · rcases hxU with ⟨t, ht, heq⟩
        have ht_eq : t = t₀ := embed1D.injective heq
        subst ht_eq
        simpa [embed1D_apply, hgr] using hres.1 ht
      · rw [hfr] at hxF
        rcases hxF with ⟨t, ht, heq⟩
        have ht_eq : t = t₀ := embed1D.injective heq
        subst ht_eq
        simpa [embed1D_apply, hgr] using hres.2 ht

/-! ### 1D derivative helpers at interior and endpoint extrema on `[a, b]` -/

private lemma deriv_eq_of_isMaxOn_Icc_interior {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    {u φ : ℝ → ℝ} (hu : DifferentiableAt ℝ u x₀) (hφ : DifferentiableAt ℝ φ x₀)
    (hmax : ∀ y ∈ Set.Icc a b, y ≠ x₀ → u y - φ y < u x₀ - φ x₀) :
    deriv φ x₀ = deriv u x₀ := by
  have hloc : IsLocalMax (fun y => u y - φ y) x₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with y hy
    by_cases heq : y = x₀
    · rw [heq]
    · exact le_of_lt (hmax y (Set.Ioo_subset_Icc_self hy) heq)
  have h0 : deriv (fun y => u y - φ y) x₀ = 0 := hloc.deriv_eq_zero
  have hsub : deriv (fun y => u y - φ y) x₀ = deriv u x₀ - deriv φ x₀ :=
    (hu.hasDerivAt.sub hφ.hasDerivAt).deriv
  linarith

private lemma deriv_eq_of_isMinOn_Icc_interior {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    {u φ : ℝ → ℝ} (hu : DifferentiableAt ℝ u x₀) (hφ : DifferentiableAt ℝ φ x₀)
    (hmin : ∀ y ∈ Set.Icc a b, y ≠ x₀ → u x₀ - φ x₀ < u y - φ y) :
    deriv φ x₀ = deriv u x₀ := by
  have hloc : IsLocalMin (fun y => u y - φ y) x₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with y hy
    by_cases heq : y = x₀
    · rw [heq]
    · exact le_of_lt (hmin y (Set.Ioo_subset_Icc_self hy) heq)
  have h0 : deriv (fun y => u y - φ y) x₀ = 0 := hloc.deriv_eq_zero
  have hsub : deriv (fun y => u y - φ y) x₀ = deriv u x₀ - deriv φ x₀ :=
    (hu.hasDerivAt.sub hφ.hasDerivAt).deriv
  linarith

private lemma deriv_le_of_isMinOn_Icc_right {a b : ℝ} (hab : a < b)
    {u φ : ℝ → ℝ} (hu : DifferentiableAt ℝ u b) (hφ : DifferentiableAt ℝ φ b)
    (hmin : ∀ y ∈ Set.Icc a b, y ≠ b → u b - φ b < u y - φ y) :
    deriv u b ≤ deriv φ b := by
  have hd : HasDerivAt (fun y => u y - φ y) (deriv u b - deriv φ b) b :=
    hu.hasDerivAt.sub hφ.hasDerivAt
  have htend : Tendsto (fun y => (u y - φ y - (u b - φ b)) / (y - b)) (𝓝[<] b)
      (𝓝 (deriv u b - deriv φ b)) := by
    have h := hd.hasDerivWithinAt (s := Set.Iio b)
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [slope_def_field]
  have hev : ∀ᶠ y in 𝓝[<] b, (u y - φ y - (u b - φ b)) / (y - b) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hab] with y hy
    have hnum : 0 < u y - φ y - (u b - φ b) :=
      sub_pos.mpr (hmin y (Set.Ioo_subset_Icc_self hy) hy.2.ne)
    have hden : y - b < 0 := sub_neg.mpr hy.2
    exact le_of_lt (div_neg_of_pos_of_neg hnum hden)
  have hnonpos : deriv u b - deriv φ b ≤ 0 := le_of_tendsto htend hev
  linarith

private lemma deriv_ge_of_isMaxOn_Icc_right {a b : ℝ} (hab : a < b)
    {u φ : ℝ → ℝ} (hu : DifferentiableAt ℝ u b) (hφ : DifferentiableAt ℝ φ b)
    (hmax : ∀ y ∈ Set.Icc a b, y ≠ b → u y - φ y < u b - φ b) :
    deriv φ b ≤ deriv u b := by
  have hmin : ∀ y ∈ Set.Icc a b, y ≠ b → (-u) b - (-φ) b < (-u) y - (-φ) y := by
    intro y hy hne
    simp only [Pi.neg_apply]
    linarith [hmax y hy hne]
  have h := deriv_le_of_isMinOn_Icc_right hab hu.neg hφ.neg hmin
  rw [deriv.neg, deriv.neg] at h
  linarith

private lemma deriv_ge_of_isMinOn_Icc_left {a b : ℝ} (hab : a < b)
    {u φ : ℝ → ℝ} (hu : DifferentiableAt ℝ u a) (hφ : DifferentiableAt ℝ φ a)
    (hmin : ∀ y ∈ Set.Icc a b, y ≠ a → u a - φ a < u y - φ y) :
    deriv φ a ≤ deriv u a := by
  have hd : HasDerivAt (fun y => u y - φ y) (deriv u a - deriv φ a) a :=
    hu.hasDerivAt.sub hφ.hasDerivAt
  have htend : Tendsto (fun y => (u y - φ y - (u a - φ a)) / (y - a)) (𝓝[>] a)
      (𝓝 (deriv u a - deriv φ a)) := by
    have h := hd.hasDerivWithinAt (s := Set.Ioi a)
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [slope_def_field]
  have hev : ∀ᶠ y in 𝓝[>] a, 0 ≤ (u y - φ y - (u a - φ a)) / (y - a) := by
    filter_upwards [Ioo_mem_nhdsGT hab] with y hy
    have hnum : 0 < u y - φ y - (u a - φ a) :=
      sub_pos.mpr (hmin y (Set.Ioo_subset_Icc_self hy) hy.1.ne')
    have hden : 0 < y - a := sub_pos.mpr hy.1
    exact le_of_lt (div_pos hnum hden)
  have hnonneg : 0 ≤ deriv u a - deriv φ a := ge_of_tendsto htend hev
  linarith

private lemma deriv_le_of_isMaxOn_Icc_left {a b : ℝ} (hab : a < b)
    {u φ : ℝ → ℝ} (hu : DifferentiableAt ℝ u a) (hφ : DifferentiableAt ℝ φ a)
    (hmax : ∀ y ∈ Set.Icc a b, y ≠ a → u y - φ y < u a - φ a) :
    deriv u a ≤ deriv φ a := by
  have hmin : ∀ y ∈ Set.Icc a b, y ≠ a → (-u) a - (-φ) a < (-u) y - (-φ) y := by
    intro y hy hne
    simp only [Pi.neg_apply]
    linarith [hmax y hy hne]
  have h := deriv_ge_of_isMinOn_Icc_left hab hu.neg hφ.neg hmin
  rw [deriv.neg, deriv.neg] at h
  linarith

/-! ### Example E.2: State-constraint problem on `(-1, 1)` -/

/-- **Example E.2(a)** (Tran, `appendix-boundary-value.tex`, lines 104–107):
The zero function solves `v(x) + |v'(x) - 1| - 1 = 0` classically in `(-1, 1)`. -/
theorem example_E2_zero_solves_interior :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (0 : ℝ) + |deriv (fun _ : ℝ => (0 : ℝ)) x - 1| - 1 = 0 := by
  intro x _
  simp [deriv_const]

/-- **Example E.2(b)** (Tran, `appendix-boundary-value.tex`, lines 108–114):
The zero function is not a viscosity solution of the state-constraint problem
`u + |u' - 1| - 1` on `(-1, 1)`, tested by `φ(x) = x - 1` at `x₀ = 1`. -/
theorem example_E2_zero_not_stateConstraint :
    ¬ IsStateConstraintViscositySolution1D (Set.Ioo (-1 : ℝ) 1)
      (fun _ z p => z + |p - 1| - 1) (fun _ => 0) := by
  intro hsol
  have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  have hfr : frontier (Set.Ioo (-1 : ℝ) 1) = {-1, 1} := frontier_Ioo (by norm_num)
  let φ : ℝ → ℝ := fun x => x - 1
  have hφ : ContDiff ℝ 1 φ := contDiff_id.sub contDiff_const
  have h1_cl : (1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by rw [hcl]; norm_num
  have h1_fr : (1 : ℝ) ∈ frontier (Set.Ioo (-1 : ℝ) 1) := by rw [hfr]; simp
  have hmin : ∀ y ∈ closure (Set.Ioo (-1 : ℝ) 1), y ≠ (1 : ℝ) →
      (0 : ℝ) - φ 1 < (0 : ℝ) - φ y := by
    intro y hy hne
    rw [hcl] at hy
    have hlt : y < 1 := lt_of_le_of_ne hy.2 hne
    dsimp only [φ]
    linarith
  have hge := (hsol.2 φ hφ 1 h1_cl hmin).2 h1_fr
  have hd : deriv φ 1 = 1 := by simp [φ]
  dsimp only at hge
  rw [max_self, hd] at hge
  norm_num at hge

/-- **Example E.2(c)** (Tran, `appendix-boundary-value.tex`, lines 115–128):
`u(x) = exp (x - 1)` is a viscosity solution of the state-constraint problem
`u + |u' - 1| - 1` on `(-1, 1)` (verifying both interior points and both endpoints `1` and `-1`). -/
theorem example_E2_exp_isStateConstraint :
    IsStateConstraintViscositySolution1D (Set.Ioo (-1 : ℝ) 1)
      (fun _ z p => z + |p - 1| - 1) (fun x => Real.exp (x - 1)) := by
  have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  have hfr : frontier (Set.Ioo (-1 : ℝ) 1) = {-1, 1} := frontier_Ioo (by norm_num)
  let u : ℝ → ℝ := fun x => Real.exp (x - 1)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (Real.exp (x - 1)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    simpa [u] using h1.exp
  have hu_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u x + |deriv u x - 1| - 1 = 0 := by
    intro x hx
    rw [(hu_deriv x).deriv]
    have hle1 : Real.exp (x - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.2])
    rw [abs_of_nonpos (by linarith : Real.exp (x - 1) - 1 ≤ 0)]
    dsimp only [u]
    ring
  refine ⟨?_, ?_⟩
  · intro φ hφ x₀ hx₀ hmax
    have hmax' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, y ≠ x₀ → u y - φ y < u x₀ - φ x₀ := by
      simpa [hcl] using hmax
    have hd := deriv_eq_of_isMaxOn_Icc_interior hx₀ (hu_deriv x₀).differentiableAt
      (hφ.differentiable one_ne_zero x₀) hmax'
    dsimp only
    rw [hd, hu_eq x₀ (Set.Ioo_subset_Icc_self hx₀)]
  · intro φ hφ x₀ hx₀ hmin
    have hmin' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, y ≠ x₀ → u x₀ - φ x₀ < u y - φ y := by
      simpa [hcl] using hmin
    refine ⟨fun hxU => ?_, fun hxF => ?_⟩
    · have hd := deriv_eq_of_isMinOn_Icc_interior hxU (hu_deriv x₀).differentiableAt
        (hφ.differentiable one_ne_zero x₀) hmin'
      dsimp only
      rw [hd, hu_eq x₀ (Set.Ioo_subset_Icc_self hxU)]
    · rw [max_self]
      rw [hfr] at hxF
      rcases hxF with rfl | rfl
      · -- Left endpoint `x₀ = -1`: `φ'(-1) ≤ u'(-1) = exp (-2) ≤ 1`.
        have hd := deriv_ge_of_isMinOn_Icc_left (by norm_num : (-1 : ℝ) < 1)
          (hu_deriv (-1)).differentiableAt (hφ.differentiable one_ne_zero (-1)) hmin'
        rw [(hu_deriv (-1)).deriv] at hd
        have hle1 : Real.exp (-1 - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have habs : |deriv φ (-1) - 1| = 1 - deriv φ (-1) := by
          rw [abs_of_nonpos (by linarith)]
          ring
        dsimp only
        rw [habs]
        linarith
      · -- Right endpoint `x₀ = 1`: `φ'(1) ≥ u'(1) = 1`.
        have hd := deriv_le_of_isMinOn_Icc_right (by norm_num : (-1 : ℝ) < 1)
          (hu_deriv 1).differentiableAt (hφ.differentiable one_ne_zero 1) hmin'
        rw [(hu_deriv 1).deriv, sub_self, Real.exp_zero] at hd
        have habs : |deriv φ 1 - 1| = deriv φ 1 - 1 := abs_of_nonneg (by linarith)
        dsimp only
        rw [habs, sub_self, Real.exp_zero]
        linarith

/-! ### Example E.4: Dirichlet problem on `(0, 1)` -/

/-- **Example E.4(a)** (Tran, `appendix-boundary-value.tex`, lines 180–187):
The Dirichlet problem `u'(x) - 1 = 0` in `(0, 1)` with `u(0) = u(1) = 0` has no classical
solution. -/
theorem example_E4_no_classical_solution :
    ¬ ∃ u : ℝ → ℝ, ContinuousOn u (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u x ∧ deriv u x - 1 = 0) ∧
      u 0 = 0 ∧ u 1 = 0 := by
  rintro ⟨u, hcont, hdiff, h0, h1⟩
  have hdiffOn : DifferentiableOn ℝ u (Set.Ioo 0 1) :=
    fun x hx => (hdiff x hx).1.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope u zero_lt_one hcont hdiffOn
  rw [h0, h1, sub_self, zero_div] at hslope
  have h1c := (hdiff c hc).2
  linarith

/-- **Example E.4(b)** (Tran, `appendix-boundary-value.tex`, lines 188–201):
`u(x) = x` is a Dirichlet viscosity solution of `u'(x) - 1 = 0` on `(0, 1)` with zero boundary
datum. -/
theorem example_E4_id_isDirichletViscositySolution :
    IsDirichletViscositySolution1D (Set.Ioo (0 : ℝ) 1)
      (fun _ _ p => p - 1) (fun _ => 0) (fun x => x) := by
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := closure_Ioo (by norm_num)
  have hfr : frontier (Set.Ioo (0 : ℝ) 1) = {0, 1} := frontier_Ioo (by norm_num)
  refine ⟨?_, ?_⟩
  · intro φ hφ x₀ hx₀ hmax
    have hmax' : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ x₀ → y - φ y < x₀ - φ x₀ := by
      simpa [hcl] using hmax
    refine ⟨fun hxU => ?_, fun hxF => ?_⟩
    · have hd := deriv_eq_of_isMaxOn_Icc_interior hxU (hasDerivAt_id x₀).differentiableAt
        (hφ.differentiable one_ne_zero x₀) hmax'
      dsimp only
      rw [hd, deriv_id]
      norm_num
    · rw [hfr] at hxF
      rcases hxF with rfl | rfl
      · exact min_le_of_right_le (by norm_num)
      · have hd := deriv_ge_of_isMaxOn_Icc_right (zero_lt_one)
          (hasDerivAt_id (1 : ℝ)).differentiableAt (hφ.differentiable one_ne_zero 1) hmax'
        rw [deriv_id] at hd
        exact min_le_of_left_le (by linarith)
  · intro φ hφ x₀ hx₀ hmin
    have hmin' : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ x₀ → x₀ - φ x₀ < y - φ y := by
      simpa [hcl] using hmin
    refine ⟨fun hxU => ?_, fun hxF => ?_⟩
    · have hd := deriv_eq_of_isMinOn_Icc_interior hxU (hasDerivAt_id x₀).differentiableAt
        (hφ.differentiable one_ne_zero x₀) hmin'
      dsimp only
      rw [hd, deriv_id]
      norm_num
    · rw [hfr] at hxF
      rcases hxF with rfl | rfl
      · exact le_max_of_le_right (by norm_num)
      · exact le_max_of_le_right (by norm_num)

/-! ### Example E.6: Neumann problem on `(0, 1)` -/

/-- **Example E.6(a)** (Tran, `appendix-boundary-value.tex`, line 281):
For `u(x) = x + exp (-x)`, `u'(1) = 1 - exp (-1) ≠ 0`, so the Neumann condition fails classically
at `x₀ = 1`. -/
theorem example_E6_deriv_one_ne_zero :
    deriv (fun x : ℝ => x + Real.exp (-x)) 1 ≠ 0 := by
  have hd : HasDerivAt (fun x : ℝ => x + Real.exp (-x)) (1 - Real.exp (-1)) 1 := by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) 1 := (hasDerivAt_id (1 : ℝ)).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-1) * (-1)) 1 := h1.exp
    have h3 := (hasDerivAt_id (1 : ℝ)).add h2
    exact h3.congr_deriv (by ring)
  rw [hd.deriv]
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- **Example E.6(b)** (Tran, `appendix-boundary-value.tex`, lines 259–290):
`u(x) = x + exp (-x)` is a viscosity solution of the Neumann problem `u + u' - x - 1 = 0` on
`(0, 1)` with outer normal `γ(x) = 2x - 1` (`γ(0) = -1`, `γ(1) = 1`) and zero Neumann datum. -/
theorem example_E6_isNeumannViscositySolution :
    IsNeumannViscositySolution1D (Set.Ioo (0 : ℝ) 1)
      (fun x z p => z + p - x - 1) (fun x => 2 * x - 1) (fun _ => 0)
      (fun x => x + Real.exp (-x)) := by
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := closure_Ioo (by norm_num)
  have hfr : frontier (Set.Ioo (0 : ℝ) 1) = {0, 1} := frontier_Ioo (by norm_num)
  let u : ℝ → ℝ := fun x => x + Real.exp (-x)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (1 - Real.exp (-x)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x := h1.exp
    exact ((hasDerivAt_id x).add h2).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · intro φ hφ x₀ hx₀ hmax
    have hmax' : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ x₀ → u y - φ y < u x₀ - φ x₀ := by
      simpa [hcl] using hmax
    refine ⟨fun hxU => ?_, fun hxF => ?_⟩
    · have hd := deriv_eq_of_isMaxOn_Icc_interior hxU (hu_deriv x₀).differentiableAt
        (hφ.differentiable one_ne_zero x₀) hmax'
      rw [hd, (hu_deriv x₀).deriv]
      dsimp only [u]
      linarith
    · rw [hfr] at hxF
      rcases hxF with rfl | rfl
      · -- `x₀ = 0`: `φ'(0) ≥ u'(0) = 0`, so `B = φ'(0) * (-1) ≤ 0`.
        have hd := deriv_le_of_isMaxOn_Icc_left zero_lt_one (hu_deriv 0).differentiableAt
          (hφ.differentiable one_ne_zero 0) hmax'
        rw [(hu_deriv 0).deriv, neg_zero, Real.exp_zero, sub_self] at hd
        exact min_le_of_right_le (by linarith)
      · -- `x₀ = 1`: `φ'(1) ≤ u'(1) = 1 - exp (-1)`, so `F = u(1) + φ'(1) - 2 ≤ 0`.
        have hd := deriv_ge_of_isMaxOn_Icc_right zero_lt_one (hu_deriv 1).differentiableAt
          (hφ.differentiable one_ne_zero 1) hmax'
        rw [(hu_deriv 1).deriv] at hd
        refine min_le_of_left_le ?_
        dsimp only [u]
        linarith
  · intro φ hφ x₀ hx₀ hmin
    have hmin' : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ x₀ → u x₀ - φ x₀ < u y - φ y := by
      simpa [hcl] using hmin
    refine ⟨fun hxU => ?_, fun hxF => ?_⟩
    · have hd := deriv_eq_of_isMinOn_Icc_interior hxU (hu_deriv x₀).differentiableAt
        (hφ.differentiable one_ne_zero x₀) hmin'
      rw [hd, (hu_deriv x₀).deriv]
      dsimp only [u]
      linarith
    · rw [hfr] at hxF
      rcases hxF with rfl | rfl
      · -- `x₀ = 0`: `φ'(0) ≤ u'(0) = 0`, so `B = φ'(0) * (-1) ≥ 0`.
        have hd := deriv_ge_of_isMinOn_Icc_left zero_lt_one (hu_deriv 0).differentiableAt
          (hφ.differentiable one_ne_zero 0) hmin'
        rw [(hu_deriv 0).deriv, neg_zero, Real.exp_zero, sub_self] at hd
        exact le_max_of_le_right (by linarith)
      · -- `x₀ = 1`: `φ'(1) ≥ u'(1) = 1 - exp (-1) > 0`, so `B = φ'(1) * 1 ≥ 0`.
        have hd := deriv_le_of_isMinOn_Icc_right zero_lt_one (hu_deriv 1).differentiableAt
          (hφ.differentiable one_ne_zero 1) hmin'
        rw [(hu_deriv 1).deriv] at hd
        have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        exact le_max_of_le_right (by linarith)

end PDEBase.HamiltonJacobi
