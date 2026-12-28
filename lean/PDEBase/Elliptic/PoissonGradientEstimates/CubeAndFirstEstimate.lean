/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian
import PDEBase.Elliptic.WeakMaximumPrinciple

/-!
# Gradient Estimates for Poisson's Equation: Auxiliaries and the Cube and First Estimates

First part of `PDEBase.Elliptic.PoissonGradientEstimates`, after D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Classics in Mathematics, Springer,
2001), Chapter 3, Section 3.4, pp. 37–41. It contains the auxiliary lemmas on second derivatives,
Laplacians, reflections, boxes and the minimum principle, and proves

* `PDEBase.Elliptic.gt_poisson_cube_gradient_estimate` (`(3.15)`, p. 37), and
* `PDEBase.Elliptic.gt_poisson_gradient_estimate` (Theorem 3.9, `(3.16)`, pp. 38, 41).

The auxiliary lemmas used by the later parts are public here.
-/

set_option autoImplicit false

namespace PDEBase.Elliptic

open Set Filter Topology Metric InnerProductSpace Laplacian
open scoped BigOperators

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Auxiliary lemmas: Laplacian, reflections, boxes, and minimum principle -/

/-- Minimum principle for constant-coefficient diagonal elliptic operators
`L u = ∑ j, c j * ∂_j² u`: if `c j ≥ θ > 0`, `L u ≤ 0` on a bounded nonempty open `U`,
and `0 ≤ u` on `frontier U`, then `0 ≤ u` on `closure U`. -/
lemma diag_min_principle {n : ℕ} (hn : 0 < n) {U : Set (E n)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {c : Fin n → ℝ} {θ : ℝ} (hθ : 0 < θ) (hc : ∀ j, θ ≤ c j)
    {u : E n → ℝ} (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hsuper : ∀ x ∈ U, ∑ j : Fin n, c j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) ≤ 0)
    (hbdry : ∀ y ∈ frontier U, 0 ≤ u y) :
    ∀ x ∈ closure U, 0 ≤ u x := by
  let a : E n → Fin n → Fin n → ℝ := fun _ i j => if i = j then c i else 0
  let b : E n → Fin n → ℝ := fun _ _ => 0
  have ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U := fun _ _ => continuousOn_const
  have hb_cont : ∀ i, ContinuousOn (fun x => b x i) U := fun _ => continuousOn_const
  have ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, |a x i j| ≤ A := by
    refine ⟨∑ i : Fin n, |c i|, fun _ _ i j => ?_⟩
    dsimp [a]
    split_ifs with h
    · exact Finset.single_le_sum (fun k _ => abs_nonneg (c k)) (Finset.mem_univ i)
    · rw [abs_zero]
      exact Finset.sum_nonneg fun k _ => abs_nonneg (c k)
  have hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, |b x i| ≤ B := ⟨0, fun _ _ _ => by simp [b]⟩
  have hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i := fun _ _ i j => by
    dsimp [a]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j := by
    intro x _ ξ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinner : ∑ j : Fin n, a x i j * ξ i * ξ j = c i * ξ i ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp [a, sq, mul_assoc]
      · intro j _ hji
        simp [a, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hinner]
    exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
  have hwmp := (weak_maximum_principle hn hU hUb hUne hθ ha_cont hb_cont ha_bdd hb_bdd
    hsymm hell hu huc).2
  have hsub : ∀ x ∈ U, 0 ≤ -(∑ i : Fin n, ∑ j : Fin n,
      a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
    intro x hx
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ i : Fin n, c i *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [a]
      · intro j _ hji; simp [a, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [b, zero_mul, Finset.sum_const_zero, add_zero, hsum]
    linarith [hsuper x hx]
  obtain ⟨⟨y, hy, hmin⟩, _⟩ := hwmp hsub
  exact fun x hx => (hbdry y hy).trans (hmin x hx)

/-- Pure second derivative of `x ↦ (x k) ^ 2` along `single j 1`. -/
lemma second_fderiv_coord_sq {n : ℕ} (k j : Fin n) (x : E n) :
    fderiv ℝ (fderiv ℝ (fun y : E n => (y k) ^ 2)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
      if j = k then 2 else 0 := by
  let proj : E n →L[ℝ] ℝ := EuclideanSpace.proj k
  have h1 : ∀ y : E n, fderiv ℝ (fun z : E n => (z k) ^ 2) y = (2 * y k) • proj := fun y => by
    have hd : HasFDerivAt (fun z : E n => (proj z) ^ 2) ((2 * proj y) • proj) y := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * proj y) (proj y) := by
        simpa using hasDerivAt_pow 2 (proj y)
      exact hsq.comp_hasFDerivAt y proj.hasFDerivAt
    exact hd.fderiv
  have h2 : HasFDerivAt (fun y : E n => (2 * y k) • proj)
      (((2 : ℝ) • proj).smulRight proj) x := by
    have hd : HasFDerivAt (fun y : E n => 2 * proj y) ((2 : ℝ) • proj) x :=
      proj.hasFDerivAt.const_mul 2
    exact hd.smul_const proj
  have heq : fderiv ℝ (fderiv ℝ (fun y : E n => (y k) ^ 2)) x =
      ((2 : ℝ) • proj).smulRight proj := by
    rw [show fderiv ℝ (fun y : E n => (y k) ^ 2) = fun y => (2 * y k) • proj from funext h1]
    exact h2.fderiv
  rw [heq]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, proj]
  change 2 * (EuclideanSpace.single j (1 : ℝ)) k * (EuclideanSpace.single j (1 : ℝ)) k = _
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Pure second derivative of an affine function `x ↦ c * x k` vanishes. -/
private lemma second_fderiv_coord_mul {n : ℕ} (c : ℝ) (k j : Fin n) (x : E n) :
    fderiv ℝ (fderiv ℝ (fun y : E n => c * y k)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0 := by
  let L : E n →L[ℝ] ℝ := c • EuclideanSpace.proj k
  have heq : (fun y : E n => c * y k) = fun y => L y := by ext y; simp [L]
  rw [heq]
  have h1 : fderiv ℝ (fun y : E n => L y) = fun _ => L := funext fun y => L.hasFDerivAt.fderiv
  rw [h1, fderiv_const_apply]
  simp

/-- Second derivative of a composition with a continuous linear map `T`. -/
lemma second_fderiv_comp_clm {n m : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ 2 u U) (T : E m →L[ℝ] E n)
    {x : E m} (hx : T x ∈ U) (v w : E m) :
    fderiv ℝ (fderiv ℝ (fun y => u (T y))) x v w =
      fderiv ℝ (fderiv ℝ u) (T x) (T v) (T w) := by
  have hopen : IsOpen (T ⁻¹' U) := hU.preimage T.continuous
  have h1 : ∀ y ∈ T ⁻¹' U, fderiv ℝ (fun z => u (T z)) y = (fderiv ℝ u (T y)).comp T := by
    intro y hy
    have hd : DifferentiableAt ℝ u (T y) :=
      (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp y T.hasFDerivAt).fderiv
  have hev : fderiv ℝ (fun z => u (T z)) =ᶠ[𝓝 x] fun y => (fderiv ℝ u (T y)).comp T :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) h1
  rw [hev.fderiv_eq]
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) (T x) :=
    ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  let compR : (E n →L[ℝ] ℝ) →L[ℝ] (E m →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (E m) (E n) ℝ).flip T
  have h2 : HasFDerivAt (fun y => compR (fderiv ℝ u (T y)))
      (compR.comp ((fderiv ℝ (fderiv ℝ u) (T x)).comp T)) x :=
    compR.hasFDerivAt.comp x (hdu.hasFDerivAt.comp x T.hasFDerivAt)
  change fderiv ℝ (fun y => compR (fderiv ℝ u (T y))) x v w = _
  rw [h2.fderiv]
  rfl

/-- Second derivative of a composition with an affine map `y ↦ p + T y`. -/
private lemma second_fderiv_comp_affine {n m : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ 2 u U) (p : E n) (T : E m →L[ℝ] E n)
    {x : E m} (hx : p + T x ∈ U) (v w : E m) :
    fderiv ℝ (fderiv ℝ (fun y => u (p + T y))) x v w =
      fderiv ℝ (fderiv ℝ u) (p + T x) (T v) (T w) := by
  let u' : E n → ℝ := fun z => u (p + z)
  have hU' : IsOpen ((fun z => p + z) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  have hu' : ContDiffOn ℝ 2 u' ((fun z => p + z) ⁻¹' U) :=
    hu.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have hstep1 := second_fderiv_comp_clm hU' hu' T hx v w
  -- Now relate `fderiv ℝ (fderiv ℝ u') (T x)` to `fderiv ℝ (fderiv ℝ u) (p + T x)`.
  have h1 : ∀ z ∈ (fun z => p + z) ⁻¹' U, fderiv ℝ u' z = fderiv ℝ u (p + z) := by
    intro z hz
    have hd : DifferentiableAt ℝ u (p + z) :=
      (hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have htr : HasFDerivAt (fun w : E n => p + w) (ContinuousLinearMap.id ℝ (E n)) z :=
      (hasFDerivAt_id z).const_add p
    have hc := hd.hasFDerivAt.comp z htr
    rw [ContinuousLinearMap.comp_id] at hc
    exact hc.fderiv
  have hev : fderiv ℝ u' =ᶠ[𝓝 (T x)] fun z => fderiv ℝ u (p + z) :=
    Filter.eventually_of_mem (hU'.mem_nhds hx) h1
  rw [hstep1, hev.fderiv_eq]
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) (p + T x) :=
    ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have htr : HasFDerivAt (fun w : E n => p + w) (ContinuousLinearMap.id ℝ (E n)) (T x) :=
    (hasFDerivAt_id (T x)).const_add p
  have hc := hdu.hasFDerivAt.comp (T x) htr
  rw [ContinuousLinearMap.comp_id] at hc
  change fderiv ℝ (fderiv ℝ u ∘ fun w => p + w) (T x) (T v) (T w) = _
  rw [hc.fderiv]

/-- Rotational and translational invariance of the Laplacian on `ℝⁿ`. -/
lemma laplacian_comp_isometry {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ 2 u U) (p : E n) (O : E n ≃ₗᵢ[ℝ] E n)
    {x : E n} (hx : p + O x ∈ U) :
    Δ (fun y => u (p + O y)) x = Δ u (p + O x) := by
  rw [laplacian_eq_sum_fderiv_euclidean]
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun y => u (p + O y))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ u) (p + O x)
        (O (EuclideanSpace.single i 1)) (O (EuclideanSpace.single i 1)) := fun i =>
    second_fderiv_comp_affine hU hu p O.toLinearIsometry.toContinuousLinearMap hx _ _
  simp_rw [hterm]
  let b : OrthonormalBasis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).map O
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [b, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- Reflection linear isometry flipping coordinate `i`. -/
def reflectCoord {n : ℕ} (i : Fin n) : E n ≃ₗᵢ[ℝ] E n :=
  { toLinearEquiv :=
      { toFun := fun x => WithLp.toLp 2 fun j => if j = i then -x j else x j
        invFun := fun x => WithLp.toLp 2 fun j => if j = i then -x j else x j
        map_add' := fun x y => by ext j; by_cases h : j = i <;> simp [h]; ring
        map_smul' := fun c x => by ext j; by_cases h : j = i <;> simp [h]
        left_inv := fun x => by ext j; by_cases h : j = i <;> simp [h]
        right_inv := fun x => by ext j; by_cases h : j = i <;> simp [h] }
    norm_map' := fun x => by
      simp only [EuclideanSpace.norm_eq, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i <;> simp [h] }

/-- Coordinates of the reflection `reflectCoord i`. -/
lemma reflectCoord_apply {n : ℕ} (i j : Fin n) (x : E n) :
    reflectCoord i x j = if j = i then -x j else x j := rfl

/-- The second Fréchet derivative of a sum of `C²` functions is the sum of their second derivatives.
-/
lemma second_fderiv_sum {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {u v : E n → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {x : E n} (hx : x ∈ U) (a b : E n) :
    fderiv ℝ (fderiv ℝ (fun y => u y + v y)) x a b =
      fderiv ℝ (fderiv ℝ u) x a b + fderiv ℝ (fderiv ℝ v) x a b := by
  have h1 : ∀ y ∈ U, fderiv ℝ (fun z => u z + v z) y = fderiv ℝ u y + fderiv ℝ v y := fun y hy =>
    fderiv_add ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  have hev : fderiv ℝ (fun z => u z + v z) =ᶠ[𝓝 x] fun y => fderiv ℝ u y + fderiv ℝ v y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) h1
  have hdu := ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
    (by simp)
  have hdv := ((hv.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
    (by simp)
  rw [hev.fderiv_eq, fderiv_fun_add hdu hdv]
  simp

/-- The second Fréchet derivative of a difference of `C²` functions is the difference of their
second derivatives. -/
lemma second_fderiv_sub {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {u v : E n → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {x : E n} (hx : x ∈ U) (a b : E n) :
    fderiv ℝ (fderiv ℝ (fun y => u y - v y)) x a b =
      fderiv ℝ (fderiv ℝ u) x a b - fderiv ℝ (fderiv ℝ v) x a b := by
  have h1 : ∀ y ∈ U, fderiv ℝ (fun z => u z - v z) y = fderiv ℝ u y - fderiv ℝ v y := fun y hy =>
    fderiv_sub ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  have hev : fderiv ℝ (fun z => u z - v z) =ᶠ[𝓝 x] fun y => fderiv ℝ u y - fderiv ℝ v y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) h1
  have hdu := ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
    (by simp)
  have hdv := ((hv.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
    (by simp)
  rw [hev.fderiv_eq, fderiv_fun_sub hdu hdv]
  simp

/-- The second Fréchet derivative of a constant multiple of a `C²` function. -/
lemma second_fderiv_const_mul {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    (c : ℝ) {u : E n → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {x : E n} (hx : x ∈ U) (a b : E n) :
    fderiv ℝ (fderiv ℝ (fun y => c * u y)) x a b =
      c * fderiv ℝ (fderiv ℝ u) x a b := by
  have h1 : ∀ y ∈ U, fderiv ℝ (fun z => c * u z) y = c • fderiv ℝ u y := fun y hy => by
    simpa [smul_eq_mul] using
      (((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv
  have hev : fderiv ℝ (fun z => c * u z) =ᶠ[𝓝 x] fun y => c • fderiv ℝ u y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) h1
  rw [hev.fderiv_eq]
  have hdu := ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
    (by simp)
  rw [fderiv_fun_const_smul hdu]
  simp

/-- The Laplacian of a sum of `C²` functions on an open set is the sum of the Laplacians. -/
lemma laplacian_add_on {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {u v : E n → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {x : E n} (hx : x ∈ U) :
    Δ (fun y => u y + v y) x = Δ u x + Δ v x := by
  simp only [laplacian_eq_sum_fderiv_euclidean, second_fderiv_sum hU hu hv hx,
    Finset.sum_add_distrib]

/-- The Laplacian of a difference of `C²` functions on an open set is the difference of the
Laplacians. -/
lemma laplacian_sub_on {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {u v : E n → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {x : E n} (hx : x ∈ U) :
    Δ (fun y => u y - v y) x = Δ u x - Δ v x := by
  simp only [laplacian_eq_sum_fderiv_euclidean, second_fderiv_sub hU hu hv hx,
    Finset.sum_sub_distrib]

/-- The Laplacian of a constant multiple of a `C²` function on an open set. -/
lemma laplacian_const_mul_on {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    (c : ℝ) {u : E n → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {x : E n} (hx : x ∈ U) :
    Δ (fun y => c * u y) x = c * Δ u x := by
  simp only [laplacian_eq_sum_fderiv_euclidean, second_fderiv_const_mul hU c hu hx, Finset.mul_sum]

/-- Open box `{x : E n | ∀ j, a j < x j ∧ x j < b j}` has closure `{x | ∀ j, a j ≤ x j ∧ x j ≤ b j}`
when `∀ j, a j < b j`. -/
lemma closure_openBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ j, a j < b j) :
    closure {x : E n | ∀ j : Fin n, a j < x j ∧ x j < b j} =
      {x : E n | ∀ j : Fin n, a j ≤ x j ∧ x j ≤ b j} := by
  let S : Set (E n) := {x | ∀ j, a j < x j ∧ x j < b j}
  let C : Set (E n) := {x | ∀ j, a j ≤ x j ∧ x j ≤ b j}
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ j : Fin n, ((fun x : E n => x j) ⁻¹' Icc (a j) (b j)) := by
      ext x; simp [C, Icc]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_Icc.preimage (EuclideanSpace.proj j).continuous
  refine Subset.antisymm (closure_minimal (fun x hx j => ⟨(hx j).1.le, (hx j).2.le⟩) hC_closed) ?_
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let mid : E n := WithLp.toLp 2 fun j => (a j + b j) / 2
  have hmid : mid ∈ S := fun j => by
    dsimp [mid]
    constructor <;> linarith [hab j]
  -- Move slightly from `x` toward `mid`.
  let t : ℝ := min (1 / 2) (ε / (2 * (‖mid - x‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : E n := (1 - t) • x + t • mid
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hyj : y j = (1 - t) * x j + t * mid j := by simp [y]
    rw [hyj]
    have h1 : a j < mid j := (hmid j).1
    have h2 : mid j < b j := (hmid j).2
    have hx1 : a j ≤ x j := (hx j).1
    have hx2 : x j ≤ b j := (hx j).2
    constructor <;> nlinarith
  · rw [dist_eq_norm, show x - y = -(t • (mid - x)) by dsimp [y]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have htle : t ≤ ε / (2 * (‖mid - x‖ + 1)) := min_le_right _ _
    have hpos_den : 0 < ‖mid - x‖ + 1 := by positivity
    calc t * ‖mid - x‖ ≤ (ε / (2 * (‖mid - x‖ + 1))) * ‖mid - x‖ :=
          mul_le_mul_of_nonneg_right htle (norm_nonneg _)
      _ < (ε / (2 * (‖mid - x‖ + 1))) * (2 * (‖mid - x‖ + 1)) := by
          gcongr
          linarith [norm_nonneg (mid - x)]
      _ = ε := div_mul_cancel₀ ε (by positivity)

/-- An open box in `ℝⁿ` is open. -/
lemma isOpen_openBox {n : ℕ} (a b : Fin n → ℝ) :
    IsOpen {x : E n | ∀ j : Fin n, a j < x j ∧ x j < b j} := by
  have heq : {x : E n | ∀ j : Fin n, a j < x j ∧ x j < b j} =
      ⋂ j : Fin n, ((fun x : E n => x j) ⁻¹' Ioo (a j) (b j)) := by
    ext x; simp [Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous

/-- An open box in `ℝⁿ` is bounded. -/
lemma isBounded_openBox {n : ℕ} (a b : Fin n → ℝ) :
    Bornology.IsBounded {x : E n | ∀ j : Fin n, a j < x j ∧ x j < b j} := by
  let R : ℝ := ∑ j : Fin n, (|a j| + |b j|)
  refine (isBounded_closedBall (x := (0 : E n)) (r := R)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have hcoord : ∀ j : Fin n, |x j| ≤ |a j| + |b j| := fun j => by
    have h1 := (hx j).1
    have h2 := (hx j).2
    rw [abs_le]
    constructor <;>
      linarith [neg_abs_le (a j), le_abs_self (b j), abs_nonneg (a j), abs_nonneg (b j)]
  calc ‖x‖ = Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) := EuclideanSpace.norm_eq x
    _ ≤ Real.sqrt ((∑ j : Fin n, |x j|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hsum_sq : ∑ j : Fin n, |x j| ^ 2 ≤ (∑ j : Fin n, |x j|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg (x j)
        simpa [Real.norm_eq_abs] using hsum_sq
    _ = ∑ j : Fin n, |x j| := Real.sqrt_sq (Finset.sum_nonneg fun j _ => abs_nonneg (x j))
    _ ≤ R := Finset.sum_le_sum fun j _ => hcoord j

/-! ### Cube gradient estimate `(3.15)` (p. 37) -/

/-- **Gilbarg–Trudinger, Cube Gradient Estimate `(3.15)` (p. 37).**
Let `Q = {x ∈ ℝⁿ : ∀ j, |x_j| < d}` (`n > 0`, `d > 0`), `u ∈ C²(Q) ∩ C⁰(Q̄)`, `Δu = f` on `Q`,
`|u| ≤ M` on `∂Q`, and `|f| ≤ N` on `Q` (`M, N ≥ 0`). Then for every coordinate `i`,
`|D_i u(0)| ≤ (n / d) * M + (d / 2) * N`. -/
theorem gt_poisson_cube_gradient_estimate {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d)
    {u f : E n → ℝ}
    (hu : ContDiffOn ℝ 2 u {x | ∀ j : Fin n, |x j| < d})
    (huc : ContinuousOn u (closure {x | ∀ j : Fin n, |x j| < d}))
    (hΔ : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, Δ u x = f x)
    {M N : ℝ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N)
    (hM : ∀ y ∈ frontier {x : E n | ∀ j : Fin n, |x j| < d}, |u y| ≤ M)
    (hN : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, |f x| ≤ N)
    (i : Fin n) :
    |fderiv ℝ u 0 (EuclideanSpace.single i 1)| ≤ ((n : ℝ) / d) * M + (d / 2) * N := by
  let Q : Set (E n) := {x | ∀ j : Fin n, |x j| < d}
  have hQ_box : Q = {x : E n | ∀ j : Fin n, -d < x j ∧ x j < d} := by
    ext x; simp [Q, abs_lt]
  have hQ_open : IsOpen Q := by rw [hQ_box]; exact isOpen_openBox _ _
  have hQ_cl : closure Q = {x : E n | ∀ j : Fin n, -d ≤ x j ∧ x j ≤ d} := by
    rw [hQ_box]; exact closure_openBox fun _ => by linarith
  -- Half-cube `Q' = {x | (∀ j ≠ i, |x j| < d) ∧ 0 < x i < d}`
  let a' : Fin n → ℝ := fun j => if j = i then 0 else -d
  let b' : Fin n → ℝ := fun _ => d
  let Q' : Set (E n) := {x | ∀ j : Fin n, a' j < x j ∧ x j < b' j}
  have hQ'_open : IsOpen Q' := isOpen_openBox a' b'
  have hQ'_bdd : Bornology.IsBounded Q' := isBounded_openBox a' b'
  have hQ'_ne : Q'.Nonempty := by
    refine ⟨(d / 2) • EuclideanSpace.single i 1, fun j => ?_⟩
    by_cases h : j = i
    · subst h; simp [a', b', hd]
    · simp [a', b', h, hd]
  have hQ'_cl : closure Q' = {x : E n | ∀ j : Fin n, a' j ≤ x j ∧ x j ≤ b' j} :=
    closure_openBox fun j => by dsimp [a', b']; split_ifs <;> linarith
  have hQ'_sub : Q' ⊆ Q := fun x hx j => by
    rw [abs_lt]
    have h := hx j
    dsimp [a', b'] at h
    split_ifs at h with hj
    · exact ⟨by linarith, h.2⟩
    · exact h
  have hQ'_cl_sub : closure Q' ⊆ closure Q := closure_mono hQ'_sub
  -- Reflection `R = reflectCoord i` preserves `Q` and `closure Q` and `frontier Q`.
  let R := reflectCoord i
  have hR_Q : ∀ x ∈ Q, R x ∈ Q := fun x hx j => by
    rw [reflectCoord_apply]
    split_ifs <;> simpa using hx j
  have hR_cl : ∀ x ∈ closure Q, R x ∈ closure Q := fun x hx => by
    rw [hQ_cl] at hx ⊢
    intro j
    rw [reflectCoord_apply]
    have h := hx j
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact h
  have hR_fr : ∀ x ∈ frontier Q, R x ∈ frontier Q := fun x hx => by
    rw [frontier, hQ_open.interior_eq] at hx ⊢
    refine ⟨hR_cl x hx.1, fun hmem => hx.2 ?_⟩
    have hinv : R (R x) = x := R.symm_apply_apply x
    simpa [hinv] using hR_Q (R x) hmem
  -- Odd part `φ x = (1/2) * (u x - u (R x))`
  let φ : E n → ℝ := fun x => (1 / 2 : ℝ) * (u x - u (R x))
  have huR_c2 : ContDiffOn ℝ 2 (fun x => u (R x)) Q' :=
    hu.comp R.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffOn
      (fun x hx => hR_Q x (hQ'_sub hx))
  have hφ_c2 : ContDiffOn ℝ 2 φ Q' :=
    contDiffOn_const.mul ((hu.mono hQ'_sub).sub huR_c2)
  have hφ_cont : ContinuousOn φ (closure Q') :=
    continuousOn_const.mul ((huc.mono hQ'_cl_sub).sub
      (huc.comp R.continuous.continuousOn (fun x hx => hR_cl x (hQ'_cl_sub hx))))
  have hΔφ : ∀ x ∈ Q', |Δ φ x| ≤ N := by
    intro x hx
    have h1 : Δ φ x = (1 / 2 : ℝ) * (Δ u x - Δ (fun y => u (R y)) x) := by
      dsimp [φ]
      rw [laplacian_const_mul_on hQ'_open (1 / 2) ((hu.mono hQ'_sub).sub huR_c2) hx,
        laplacian_sub_on hQ'_open (hu.mono hQ'_sub) huR_c2 hx]
    have h2 : Δ (fun y => u (R y)) x = Δ u (R x) := by
      have := laplacian_comp_isometry hQ_open hu 0 R (by simpa using hR_Q x (hQ'_sub hx))
      simpa using this
    rw [h1, h2, hΔ x (hQ'_sub hx), hΔ (R x) (hR_Q x (hQ'_sub hx))]
    have hfx := hN x (hQ'_sub hx)
    have hfRx := hN (R x) (hR_Q x (hQ'_sub hx))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |f x - f (R x)| ≤ (1 / 2 : ℝ) * (|f x| + |f (R x)|) := by
          gcongr; exact abs_sub _ _
      _ ≤ (1 / 2 : ℝ) * (N + N) := by linarith
      _ = N := by ring
  -- Barrier `ψ` from GT p. 38
  let ψ : E n → ℝ := fun x =>
    (M / d ^ 2) * ((∑ j ∈ Finset.univ.erase i, (x j) ^ 2) +
      ((n : ℝ) * d) * x i - ((n : ℝ) - 1) * (x i) ^ 2) +
    (N * d / 2) * x i - (N / 2) * (x i) ^ 2
  have hψ_c2 : ContDiff ℝ 2 ψ := by
    dsimp [ψ]
    fun_prop
  -- Compute `Δ ψ x = -N`
  have hΔψ : ∀ x : E n, Δ ψ x = -N := by
    intro x
    have hsum_sq : ∀ j : Fin n,
        fderiv ℝ (fderiv ℝ (fun y : E n => ∑ k ∈ Finset.univ.erase i, (y k) ^ 2)) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
          if j = i then 0 else 2 := by
      intro j
      have hlin : ∀ (s : Finset (Fin n)),
          fderiv ℝ (fderiv ℝ (fun y : E n => ∑ k ∈ s, (y k) ^ 2)) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
            ∑ k ∈ s, fderiv ℝ (fderiv ℝ (fun y : E n => (y k) ^ 2)) x
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 : fderiv ℝ (fun _ : E n => (0 : ℝ)) = fun _ => 0 :=
            funext fun _ => fderiv_const_apply 0
          rw [h0, fderiv_const_apply]
          simp
        | @insert a s ha ih =>
          have hrew : (fun y : E n => ∑ k ∈ insert a s, (y k) ^ 2) =
              fun y => (y a) ^ 2 + ∑ k ∈ s, (y k) ^ 2 := by
            ext y; exact Finset.sum_insert ha
          rw [hrew, second_fderiv_sum isOpen_univ (by fun_prop) (by fun_prop) (mem_univ x),
            ih, Finset.sum_insert ha]
      rw [hlin (Finset.univ.erase i)]
      simp_rw [second_fderiv_coord_sq]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp [hne]
      · simp only [hji, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hnot
    have hψ_lap : Δ ψ x =
        (M / d ^ 2) * (Δ (fun y : E n => ∑ k ∈ Finset.univ.erase i, (y k) ^ 2) x +
          Δ (fun y : E n => ((n : ℝ) * d) * y i) x -
          ((n : ℝ) - 1) * Δ (fun y : E n => (y i) ^ 2) x) +
        Δ (fun y : E n => (N * d / 2) * y i) x -
        (N / 2) * Δ (fun y : E n => (y i) ^ 2) x := by
      dsimp [ψ]
      rw [laplacian_sub_on isOpen_univ (by fun_prop) (by fun_prop) (mem_univ x),
        laplacian_add_on isOpen_univ (by fun_prop) (by fun_prop) (mem_univ x),
        laplacian_const_mul_on isOpen_univ (M / d ^ 2) (by fun_prop) (mem_univ x),
        laplacian_sub_on isOpen_univ (by fun_prop) (by fun_prop) (mem_univ x),
        laplacian_add_on isOpen_univ (by fun_prop) (by fun_prop) (mem_univ x),
        laplacian_const_mul_on isOpen_univ ((n : ℝ) - 1) (by fun_prop) (mem_univ x),
        laplacian_const_mul_on isOpen_univ (N / 2) (by fun_prop) (mem_univ x)]
    have hL1 : Δ (fun y : E n => ∑ k ∈ Finset.univ.erase i, (y k) ^ 2) x = 2 * ((n : ℝ) - 1) := by
      rw [laplacian_eq_sum_fderiv_euclidean]
      simp_rw [hsum_sq]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin n => ¬j = i)).card = n - 1 := by
        have heq : Finset.univ.filter (fun j : Fin n => ¬j = i) = Finset.univ.erase i := by
          ext j; simp
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hcard, Nat.cast_sub hn, Nat.cast_one]
      ring
    have hL2 : Δ (fun y : E n => ((n : ℝ) * d) * y i) x = 0 := by
      rw [laplacian_eq_sum_fderiv_euclidean]
      simp [second_fderiv_coord_mul]
    have hL3 : Δ (fun y : E n => (N * d / 2) * y i) x = 0 := by
      rw [laplacian_eq_sum_fderiv_euclidean]
      simp [second_fderiv_coord_mul]
    have hL4 : Δ (fun y : E n => (y i) ^ 2) x = 2 := by
      rw [laplacian_eq_sum_fderiv_euclidean]
      simp_rw [second_fderiv_coord_sq]
      simp
    rw [hψ_lap, hL1, hL2, hL3, hL4]
    ring
  -- Boundary inequality `|φ y| ≤ ψ y` on `frontier Q'`.
  have hbdry : ∀ y ∈ frontier Q', |φ y| ≤ ψ y := by
    intro y hy
    have hy_cl : y ∈ closure Q' := hy.1
    rw [hQ'_cl] at hy_cl
    have hyi0 : 0 ≤ y i := by simpa [a'] using (hy_cl i).1
    have hyid : y i ≤ d := by simpa [b'] using (hy_cl i).2
    have hN_term : 0 ≤ (N * d / 2) * y i - (N / 2) * (y i) ^ 2 := by
      have : (N * d / 2) * y i - (N / 2) * (y i) ^ 2 = (N / 2) * y i * (d - y i) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by positivity) hyi0) (by linarith)
    have hquad_nonneg : 0 ≤ ((n : ℝ) * d) * y i - ((n : ℝ) - 1) * (y i) ^ 2 := by
      have : ((n : ℝ) * d) * y i - ((n : ℝ) - 1) * (y i) ^ 2 =
          y i * (d + ((n : ℝ) - 1) * (d - y i)) := by ring
      rw [this]
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact mul_nonneg hyi0 (by nlinarith)
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    by_cases hy0 : y i = 0
    · have hRy : R y = y := by
        ext j
        rw [reflectCoord_apply]
        split_ifs with hj
        · subst hj; simp [hy0]
        · rfl
      have hφ0 : φ y = 0 := by simp [φ, hRy]
      rw [hφ0, abs_zero]
      dsimp [ψ]
      have h1 : 0 ≤ (M / d ^ 2) * ((∑ j ∈ Finset.univ.erase i, (y j) ^ 2) +
          ((n : ℝ) * d) * y i - ((n : ℝ) - 1) * (y i) ^ 2) :=
        mul_nonneg (div_nonneg hM0 (sq_nonneg d)) (by linarith)
      linarith
    · -- `y i > 0`, so `y ∈ frontier Q` (either `y i = d` or `|y j| = d` for some `j ≠ i`).
      have hy_not_Q' : y ∉ Q' := by
        rw [frontier, hQ'_open.interior_eq] at hy
        exact hy.2
      have hy_frQ : y ∈ frontier Q := by
        rw [frontier, hQ_open.interior_eq]
        refine ⟨hQ'_cl_sub hy.1, fun hyQ => hy_not_Q' fun j => ?_⟩
        dsimp [a', b']
        split_ifs with hj
        · subst hj
          exact ⟨lt_of_le_of_ne hyi0 (Ne.symm hy0), (abs_lt.mp (hyQ j)).2⟩
        · exact abs_lt.mp (hyQ j)
      have hφ_le_M : |φ y| ≤ M := by
        have h1 := hM y hy_frQ
        have h2 := hM (R y) (hR_fr y hy_frQ)
        dsimp [φ]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc (1 / 2 : ℝ) * |u y - u (R y)| ≤ (1 / 2 : ℝ) * (|u y| + |u (R y)|) := by
              gcongr; exact abs_sub _ _
          _ ≤ (1 / 2 : ℝ) * (M + M) := by linarith
          _ = M := by ring
      -- Show `M ≤ ψ y` since either `y i = d` or `|y j| = d` for some `j ≠ i`.
      have hM_le_ψ : M ≤ ψ y := by
        by_cases hyd : y i = d
        · have hrew : (∑ j ∈ Finset.univ.erase i, (y j) ^ 2) +
              ((n : ℝ) * d) * y i - ((n : ℝ) - 1) * (y i) ^ 2 =
              (∑ j ∈ Finset.univ.erase i, (y j) ^ 2) + d ^ 2 := by
            rw [hyd]; ring
          dsimp [ψ]
          rw [hrew]
          have h1 : M = (M / d ^ 2) * d ^ 2 := by field_simp [hd.ne']
          have h2 : (M / d ^ 2) * d ^ 2 ≤
              (M / d ^ 2) * ((∑ j ∈ Finset.univ.erase i, (y j) ^ 2) + d ^ 2) := by
            gcongr
            linarith
          linarith
        · have hex_j : ∃ j ≠ i, |y j| = d := by
            by_contra hall
            push Not at hall
            apply hy_not_Q'
            intro j
            dsimp [a', b']
            split_ifs with hj
            · subst hj
              exact ⟨lt_of_le_of_ne hyi0 (Ne.symm hy0), lt_of_le_of_ne hyid hyd⟩
            · have hcl := hy_cl j
              simp only [a', b', hj, ↓reduceIte] at hcl
              have hle : |y j| ≤ d := abs_le.mpr hcl
              exact abs_lt.mp (lt_of_le_of_ne hle (hall j hj))
          obtain ⟨j, hji, hyjd⟩ := hex_j
          have hsq_le : d ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, (y k) ^ 2 := by
            have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            have h1 := Finset.single_le_sum (fun k _ => sq_nonneg (y k)) hmem
            rw [← sq_abs (y j), hyjd] at h1
            exact h1
          dsimp [ψ]
          have h1 : M = (M / d ^ 2) * d ^ 2 := by field_simp [hd.ne']
          have h2 : (M / d ^ 2) * d ^ 2 ≤
              (M / d ^ 2) * ((∑ k ∈ Finset.univ.erase i, (y k) ^ 2) +
                ((n : ℝ) * d) * y i - ((n : ℝ) - 1) * (y i) ^ 2) := by
            gcongr
            linarith
          linarith
      exact hφ_le_M.trans hM_le_ψ
  -- Apply minimum principle to `ψ + φ` and `ψ - φ` on `Q'`.
  have hle_pos : ∀ x ∈ closure Q', 0 ≤ ψ x + φ x := by
    refine diag_min_principle hn hQ'_open hQ'_bdd hQ'_ne (c := fun _ => 1) zero_lt_one
      (fun _ => le_rfl) (hψ_c2.contDiffOn.add hφ_c2) (hψ_c2.continuous.continuousOn.add hφ_cont)
      (fun x hx => ?_) (fun y hy => by linarith [neg_abs_le (φ y), hbdry y hy])
    have hsum : ∑ j : Fin n, (1 : ℝ) * fderiv ℝ (fderiv ℝ (fun z => ψ z + φ z)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = Δ (fun z => ψ z + φ z) x := by
      simp [laplacian_eq_sum_fderiv_euclidean]
    rw [hsum, laplacian_add_on hQ'_open hψ_c2.contDiffOn hφ_c2 hx, hΔψ x]
    linarith [le_abs_self (Δ φ x), hΔφ x hx]
  have hle_neg : ∀ x ∈ closure Q', 0 ≤ ψ x - φ x := by
    refine diag_min_principle hn hQ'_open hQ'_bdd hQ'_ne (c := fun _ => 1) zero_lt_one
      (fun _ => le_rfl) (hψ_c2.contDiffOn.sub hφ_c2) (hψ_c2.continuous.continuousOn.sub hφ_cont)
      (fun x hx => ?_) (fun y hy => by linarith [le_abs_self (φ y), hbdry y hy])
    have hsum : ∑ j : Fin n, (1 : ℝ) * fderiv ℝ (fderiv ℝ (fun z => ψ z - φ z)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = Δ (fun z => ψ z - φ z) x := by
      simp [laplacian_eq_sum_fderiv_euclidean]
    rw [hsum, laplacian_sub_on hQ'_open hψ_c2.contDiffOn hφ_c2 hx, hΔψ x]
    linarith [neg_abs_le (Δ φ x), hΔφ x hx]
  -- Evaluate at `t • single i 1` (`0 < t < d`), divide by `t`, and let `t → 0⁺`.
  have hbound_t : ∀ t ∈ Ioo (0 : ℝ) d,
      |φ (t • EuclideanSpace.single i 1) / t| ≤
        (M / d ^ 2) * ((n : ℝ) * d - ((n : ℝ) - 1) * t) + (N * d / 2) - (N / 2) * t := by
    intro t ht
    let xt : E n := t • EuclideanSpace.single i 1
    have hxt_cl : xt ∈ closure Q' := by
      rw [hQ'_cl]
      intro j
      by_cases h : j = i
      · subst h; simp [xt, a', b', ht.1.le, ht.2.le]
      · simp [xt, a', b', h, hd.le]
    have habs : |φ xt| ≤ ψ xt := abs_le.mpr ⟨by linarith [hle_pos xt hxt_cl],
      by linarith [hle_neg xt hxt_cl]⟩
    have hψ_xt : ψ xt = t * ((M / d ^ 2) * ((n : ℝ) * d - ((n : ℝ) - 1) * t) +
        (N * d / 2) - (N / 2) * t) := by
      have hsum0 : ∑ j ∈ Finset.univ.erase i, (xt j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [xt, hne]
      have hxti : xt i = t := by simp [xt]
      dsimp [ψ]
      rw [hsum0, hxti]
      ring
    rw [hψ_xt] at habs
    rw [abs_div, abs_of_pos ht.1]
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  -- `φ (t • single i 1) / t → fderiv ℝ u 0 (single i 1)` as `t → 0⁺`.
  have h0_mem : (0 : E n) ∈ Q := fun j => by simp [hd]
  have hu0_diff : DifferentiableAt ℝ u 0 :=
    (hu.contDiffAt (hQ_open.mem_nhds h0_mem)).differentiableAt (by simp)
  have hderiv_φ : HasDerivAt (fun t : ℝ => φ (t • EuclideanSpace.single i 1))
      (fderiv ℝ u 0 (EuclideanSpace.single i 1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => u (t • EuclideanSpace.single i 1))
        (fderiv ℝ u 0 (EuclideanSpace.single i 1)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
      have hu0' : HasFDerivAt u (fderiv ℝ u 0) ((0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
        simpa using hu0_diff.hasFDerivAt
      exact hu0'.comp_hasDerivAt 0 hl
    have h2 : HasDerivAt (fun t : ℝ => u (R (t • EuclideanSpace.single i 1)))
        (-fderiv ℝ u 0 (EuclideanSpace.single i 1)) 0 := by
      have hR_eq : ∀ t : ℝ, R (t • EuclideanSpace.single i 1) =
          (-t) • EuclideanSpace.single i 1 := fun t => by
        ext j
        rw [reflectCoord_apply]
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      simp_rw [hR_eq]
      have hl : HasDerivAt (fun t : ℝ => (-t) • EuclideanSpace.single i (1 : ℝ))
          (-(EuclideanSpace.single i 1)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.smul_const (EuclideanSpace.single i (1 : ℝ))
      have hu0' : HasFDerivAt u (fderiv ℝ u 0) ((-(0 : ℝ)) • EuclideanSpace.single i (1 : ℝ)) := by
        simpa using hu0_diff.hasFDerivAt
      have hcomp := hu0'.comp_hasDerivAt 0 hl
      rw [map_neg] at hcomp
      exact hcomp
    have hsub := (h1.sub h2).const_mul (1 / 2 : ℝ)
    convert hsub using 1
    ring
  have hslope_tend : Tendsto (fun t : ℝ => |φ (t • EuclideanSpace.single i 1) / t|)
      (𝓝[>] (0 : ℝ)) (𝓝 |fderiv ℝ u 0 (EuclideanSpace.single i 1)|) := by
    have h0 : φ 0 = 0 := by simp [φ, map_zero]
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderiv_φ
    have hsub_ne : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht => ht.ne'
    have hmono := (hs.mono_left (nhdsWithin_mono 0 hsub_ne)).abs
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [h0, smul_eq_mul, div_eq_inv_mul]
  have hrhs_tend : Tendsto (fun t : ℝ =>
      (M / d ^ 2) * ((n : ℝ) * d - ((n : ℝ) - 1) * t) + (N * d / 2) - (N / 2) * t)
      (𝓝[>] (0 : ℝ)) (𝓝 (((n : ℝ) / d) * M + (d / 2) * N)) := by
    have hc : Continuous (fun t : ℝ =>
        (M / d ^ 2) * ((n : ℝ) * d - ((n : ℝ) - 1) * t) + (N * d / 2) - (N / 2) * t) := by
      fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hval : (M / d ^ 2) * ((n : ℝ) * d - ((n : ℝ) - 1) * 0) + (N * d / 2) - (N / 2) * 0 =
        ((n : ℝ) / d) * M + (d / 2) * N := by
      field_simp [hd.ne']; ring
    rwa [hval] at h0
  exact le_of_tendsto_of_tendsto hslope_tend hrhs_tend
    (Filter.Eventually.mono (Ioo_mem_nhdsGT hd) hbound_t)

/-! ### Auxiliary geometric lemma for interior balls in an open set `Ω` -/

/-- A ball centred at `x ∈ Ω`, of radius the distance from `x` to `frontier Ω`, lies in `Ω`. -/
lemma ball_infDist_frontier_subset {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {x : E n} (hx : x ∈ Ω) :
    ball x (Metric.infDist x (frontier Ω)) ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  -- The segment `[0, 1] ∋ t ↦ (1 - t) • x + t • y` leaves `Ω`, so it meets `frontier Ω`.
  let γ : ℝ → E n := fun t => (1 - t) • x + t • y
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Ω}
  have h1A : (1 : ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, by simpa [γ] using hyΩ⟩
  have hA_ne : A.Nonempty := ⟨1, h1A⟩
  have hA_bdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  let t₀ : ℝ := sInf A
  have ht₀_ge : 0 ≤ t₀ := le_csInf hA_ne fun t ht => ht.1.1
  have ht₀_le : t₀ ≤ 1 := csInf_le hA_bdd h1A
  have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
  have hA_closed : IsClosed A := isClosed_Icc.inter (hΩ.isClosed_compl.preimage hγ_cont)
  have ht₀_mem : t₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have h0 : t₀ = 0 := le_antisymm (not_lt.mp hle) ht₀_ge
    have : x ∉ Ω := by simpa [γ, h0] using ht₀_mem.2
    exact this hx
  have hfr : γ t₀ ∈ frontier Ω := by
    rw [frontier, hΩ.interior_eq]
    refine ⟨?_, ht₀_mem.2⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k => γ (t₀ - t₀ / ((k : ℝ) + 2)), fun k => ?_, ?_⟩
    · by_contra hnot
      have hk_pos : 0 < t₀ / ((k : ℝ) + 2) := div_pos ht₀_pos (by positivity)
      have hk_lt : t₀ - t₀ / ((k : ℝ) + 2) < t₀ := by linarith
      have hk_ge : 0 ≤ t₀ - t₀ / ((k : ℝ) + 2) := by
        have : t₀ / ((k : ℝ) + 2) ≤ t₀ := div_le_self ht₀_pos.le (by linarith)
        linarith
      have hk_le : t₀ - t₀ / ((k : ℝ) + 2) ≤ 1 := by linarith
      have : t₀ ≤ t₀ - t₀ / ((k : ℝ) + 2) := csInf_le hA_bdd ⟨⟨hk_ge, hk_le⟩, hnot⟩
      linarith
    · have htend : Tendsto (fun k : ℕ => t₀ - t₀ / ((k : ℝ) + 2)) atTop (𝓝 t₀) := by
        have h1 : Tendsto (fun k : ℕ => t₀ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h1
      exact hγ_cont.continuousAt.tendsto.comp htend
  have hdist_le : dist x (γ t₀) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm,
      show x - γ t₀ = t₀ • (x - y) by dsimp [γ]; module,
      norm_smul, Real.norm_of_nonneg ht₀_ge]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le
  have hinf_le : Metric.infDist x (frontier Ω) ≤ dist x (γ t₀) :=
    Metric.infDist_le_dist_of_mem hfr
  rw [mem_ball, dist_comm] at hy
  linarith

/-- The operator norm of a linear functional on `ℝⁿ` is at most the sum of the absolute values of
its values on the standard basis vectors. -/
lemma opNorm_le_sum_coords {n : ℕ} (L : E n →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, |L (EuclideanSpace.single i 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun v => ?_
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  rw [Real.norm_eq_abs]
  calc |∑ i : Fin n, L (v i • EuclideanSpace.single i 1)|
      ≤ ∑ i : Fin n, |L (v i • EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |v i| * |L (EuclideanSpace.single i 1)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ i : Fin n, ‖v‖ * |L (EuclideanSpace.single i 1)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hvi : |v i| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        exact mul_le_mul_of_nonneg_right hvi (abs_nonneg _)
    _ = (∑ i : Fin n, |L (EuclideanSpace.single i 1)|) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-! ### Theorem 3.9, first estimate `(3.16)` (pp. 38, 41) -/

/-- **Gilbarg–Trudinger, Theorem 3.9, first estimate `(3.16)` (pp. 38, 41).**
For every `n > 0`, there exists `C > 0` depending only on `n` such that for every open
`Ω ⊆ ℝⁿ`, every `u ∈ C²(Ω)` with `Δu = f` in `Ω`, and `M, K ≥ 0` with `|u| ≤ M` and
`d_x² |f(x)| ≤ K` on `Ω` (`d_x = dist(x, ∂Ω)`), every `x ∈ Ω` satisfies
`d_x ‖Du(x)‖ ≤ C * (M + K)`. -/
theorem gt_poisson_gradient_estimate {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (E n)} (_hΩ : IsOpen Ω)
        {u f : E n → ℝ}
        (_hu : ContDiffOn ℝ 2 u Ω)
        (_hΔ : ∀ x ∈ Ω, Δ u x = f x)
        {M K : ℝ} (_hM0 : 0 ≤ M) (_hK0 : 0 ≤ K)
        (_hM : ∀ x ∈ Ω, |u x| ≤ M)
        (_hK : ∀ x ∈ Ω, (Metric.infDist x (frontier Ω)) ^ 2 * |f x| ≤ K),
        ∀ x ∈ Ω, Metric.infDist x (frontier Ω) * ‖fderiv ℝ u x‖ ≤ C * (M + K) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let C : ℝ := 2 * (n : ℝ) ^ 2 * Real.sqrt n + Real.sqrt n
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro Ω hΩ u f hu hΔ M K hM0 hK0 hM hK x hx
  set dx : ℝ := Metric.infDist x (frontier Ω)
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := frontier Ω)) with hdx0 | hdx_pos
  · rw [show dx = 0 from hdx0.symm, zero_mul]
    positivity
  -- Apply `(3.15)` to `u_x(z) = u(x + z)` on `Q_d` with `d = dx / (2 √n)`.
  set d : ℝ := dx / (2 * Real.sqrt n)
  have hd_pos : 0 < d := div_pos hdx_pos (by positivity)
  let Q : Set (E n) := {z | ∀ j : Fin n, |z j| < d}
  have hQ_box : Q = {z : E n | ∀ j : Fin n, -d < z j ∧ z j < d} := by
    ext z; simp [Q, abs_lt]
  have hQ_cl : closure Q = {z : E n | ∀ j : Fin n, -d ≤ z j ∧ z j ≤ d} := by
    rw [hQ_box]; exact closure_openBox fun _ => by linarith
  have hnorm_cl : ∀ z ∈ closure Q, ‖z‖ ≤ dx / 2 := by
    intro z hz
    rw [hQ_cl] at hz
    have hsq : ∑ j : Fin n, ‖z j‖ ^ 2 ≤ (n : ℝ) * d ^ 2 := by
      calc ∑ j : Fin n, ‖z j‖ ^ 2 ≤ ∑ _ : Fin n, d ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
            have h := hz j
            nlinarith [abs_le.mpr h]
        _ = (n : ℝ) * d ^ 2 := by simp
    calc ‖z‖ = Real.sqrt (∑ j : Fin n, ‖z j‖ ^ 2) := EuclideanSpace.norm_eq z
      _ ≤ Real.sqrt ((n : ℝ) * d ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt n * d := by
          rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hd_pos.le]
      _ = dx / 2 := by
          dsimp [d]
          have hsqn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hsqn]
  have hsub_Ω : ∀ z ∈ closure Q, x + z ∈ Ω := fun z hz => by
    apply ball_infDist_frontier_subset hΩ hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hnorm_cl z hz).trans_lt (by linarith)
  have hinf_ge : ∀ z ∈ closure Q, dx / 2 ≤ Metric.infDist (x + z) (frontier Ω) := by
    intro z hz
    have hlip := Metric.infDist_le_infDist_add_dist (x := x) (y := x + z) (s := frontier Ω)
    rw [dist_eq_norm, show x - (x + z) = -z by abel, norm_neg] at hlip
    linarith [hnorm_cl z hz]
  let ux : E n → ℝ := fun z => u (x + z)
  let fx : E n → ℝ := fun z => f (x + z)
  have hux_c2 : ContDiffOn ℝ 2 ux Q :=
    hu.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hsub_Ω z (subset_closure hz)
  have hux_cont : ContinuousOn ux (closure Q) :=
    hu.continuousOn.comp (continuous_const.add continuous_id).continuousOn hsub_Ω
  have hux_Δ : ∀ z ∈ Q, Δ ux z = fx z := fun z hz => by
    have h1 := laplacian_comp_isometry hΩ hu x (LinearIsometryEquiv.refl ℝ (E n))
      (hsub_Ω z (subset_closure hz))
    simpa [ux, fx] using h1.trans (hΔ (x + z) (hsub_Ω z (subset_closure hz)))
  have hfx_bd : ∀ z ∈ Q, |fx z| ≤ 4 * K / dx ^ 2 := by
    intro z hz
    have hdy := hinf_ge z (subset_closure hz)
    have hdy_pos : 0 < Metric.infDist (x + z) (frontier Ω) := lt_of_lt_of_le (by linarith) hdy
    have hKz := hK (x + z) (hsub_Ω z (subset_closure hz))
    have hsq : (dx / 2) ^ 2 ≤ (Metric.infDist (x + z) (frontier Ω)) ^ 2 := by nlinarith
    have h1 : (dx / 2) ^ 2 * |fx z| ≤ K :=
      (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans hKz
    rw [le_div_iff₀ (sq_pos_of_pos hdx_pos)]
    linarith
  have hcoord_bd : ∀ i : Fin n,
      |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤
        ((n : ℝ) / d) * M + (d / 2) * (4 * K / dx ^ 2) := by
    intro i
    have h315 := gt_poisson_cube_gradient_estimate hn hd_pos hux_c2 hux_cont hux_Δ
      hM0 (by positivity)
      (fun y hy => hM (x + y) (hsub_Ω y (frontier_subset_closure hy)))
      hfx_bd i
    have hfd_eq : fderiv ℝ ux 0 = fderiv ℝ u x := by
      have hd : DifferentiableAt ℝ u (x + 0) :=
        (hu.contDiffAt (hΩ.mem_nhds (by simpa using hx))).differentiableAt (by simp)
      have htr : HasFDerivAt (fun w : E n => x + w) (ContinuousLinearMap.id ℝ (E n)) 0 :=
        (hasFDerivAt_id (0 : E n)).const_add x
      have hc := hd.hasFDerivAt.comp (0 : E n) htr
      rw [ContinuousLinearMap.comp_id, add_zero] at hc
      exact hc.fderiv
    rwa [hfd_eq] at h315
  have hnorm_bd : ‖fderiv ℝ u x‖ ≤ (n : ℝ) * (((n : ℝ) / d) * M + (d / 2) * (4 * K / dx ^ 2)) := by
    calc ‖fderiv ℝ u x‖ ≤ ∑ i : Fin n, |fderiv ℝ u x (EuclideanSpace.single i 1)| :=
          opNorm_le_sum_coords (fderiv ℝ u x)
      _ ≤ ∑ _ : Fin n, (((n : ℝ) / d) * M + (d / 2) * (4 * K / dx ^ 2)) :=
          Finset.sum_le_sum fun i _ => hcoord_bd i
      _ = (n : ℝ) * (((n : ℝ) / d) * M + (d / 2) * (4 * K / dx ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hnorm_bd hdx_pos.le
  refine hmul.trans ?_
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsimp : dx * ((n : ℝ) * (((n : ℝ) / d) * M + (d / 2) * (4 * K / dx ^ 2))) =
      (2 * (n : ℝ) ^ 2 * Real.sqrt n) * M + Real.sqrt n * K := by
    dsimp [d]
    have hsq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    have hdx_ne : dx ≠ 0 := hdx_pos.ne'
    have hsqn_ne : Real.sqrt n ≠ 0 := hsqn_pos.ne'
    field_simp [hdx_ne, hsqn_ne]
    rw [hsq2]
    field_simp [hdx_ne]
    ring
  rw [hsimp]
  dsimp [C]
  have h1 : 0 ≤ 2 * (n : ℝ) ^ 2 * Real.sqrt n * K := by positivity
  have h2 : 0 ≤ Real.sqrt n * M := by positivity
  linarith

end PDEBase.Elliptic
