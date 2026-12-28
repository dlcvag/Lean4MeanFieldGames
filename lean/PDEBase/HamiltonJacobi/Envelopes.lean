/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.DoublingDerivatives

/-!
# Construction of new solutions of nonlinear first-order PDEs from envelopes

Following L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 3.1.2, Definition
and Theorem 1 (printed pp. 94–95), we prove that the envelope (singular integral) of a `C¹`
`m`-parameter family of solutions of a general nonlinear first-order partial differential equation
`F(Du, u, x) = 0` is itself a `C¹` solution on `U`:

Given open sets `U ⊆ ℝⁿ` and `A ⊆ ℝᵐ`, a `C¹` function `u : ℝⁿ × ℝᵐ → ℝ` on `U × A` such that
`x ↦ u(x, a)` solves `F(D_x u(x, a), u(x, a), x) = 0` on `U` for every parameter `a ∈ A`, and a `C¹`
selector `φ : ℝⁿ → ℝᵐ` on `U` mapping `U` into `A` and solving the envelope condition
`D_a u(x, φ(x)) = 0` on `U`, any function `v : ℝⁿ → ℝ` agreeing with `x ↦ u(x, φ(x))` on `U` is `C¹`
on `U`, has spatial gradient `Dv(x) = D_x u(x, φ(x))` at every `x ∈ U` (geometric tangency of the
graphs), and solves `F(Dv(x), v(x), x) = 0` on `U`.

## Representation notes

* Ambient spaces are `EuclideanSpace ℝ (Fin n)` for the state variable `x` and
  `EuclideanSpace ℝ (Fin m)` for the parameter `a` (matching `U ⊂ ℝⁿ` and `A ⊂ ℝᵐ` in the
  Definition on printed p. 94, which covers complete integrals with `m = n` as well as general
  integrals along `C¹` hypersurfaces with `m = n - 1` on printed p. 95).
* Because `U` and `A` are open and `u` is `C¹` on `U × A`, `y ↦ u(y, a)` is Fréchet differentiable
  at every `x ∈ U` for every `a ∈ A`, so `gradient (fun y => u (y, a)) x` is always the genuine
  spatial gradient `D_x u(x, a)`. The envelope condition `D_a u(x, φ(x)) = 0` (equation (12),
  printed p. 94) is expressed non-vacuously via `HasFDerivAt (fun a => u (x, a)) 0 (φ x)`.
* No regularity assumption on `F` is needed: the proof differentiates only `v(x) = u(x, φ(x))` via
  the multivariable chain rule and substitutes `Dv(x) = D_x u(x, φ(x))` and `v(x) = u(x, φ(x))`
  pointwise into `F(D_x u(x, a), u(x, a), x) = 0` at `a = φ(x) ∈ A`.
* While Evans phrases Theorem 1 as "Assume further that the envelope `v`, defined by (12) and (13)
  above, exists and is a `C¹` function", the Definition on printed p. 94 already specifies that `u`
  is `C¹` on `U × A` and `φ` is a `C¹` function of `x`, from which `ContDiffOn ℝ 1 v U` follows
  automatically and is proved here as part of the conclusion.

## Main declarations

* `PDEBase.HamiltonJacobi.envelope_solves_pde`: Evans §3.1.2, Theorem 1 (printed p. 94).
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Construction of new solutions from envelopes** (L. C. Evans, *Partial Differential Equations*,
2nd ed., §3.1.2, Theorem 1, printed p. 94; proof and tangency remark on printed p. 95).

Let `U ⊆ ℝⁿ` and `A ⊆ ℝᵐ` be open sets, let `u : ℝⁿ × ℝᵐ → ℝ` be `C¹` on `U × A`, and suppose that
for each `a ∈ A` the function `y ↦ u(y, a)` solves `F(D_x u(x, a), u(x, a), x) = 0` for all
`x ∈ U`. Let `φ : ℝⁿ → ℝᵐ` be `C¹` on `U` with `φ(U) ⊆ A` and `D_a u(x, φ(x)) = 0` for all `x ∈ U`,
and let `v : ℝⁿ → ℝ` satisfy `v(x) = u(x, φ(x))` for all `x ∈ U`. Then `v` is `C¹` on `U`, and at
every `x ∈ U`, `v` has Fréchet derivative `⟨D_x u(x, φ(x)), ·⟩` (so `Dv(x) = D_x u(x, φ(x))`) and
solves `F(Dv(x), v(x), x) = 0`. -/
theorem envelope_solves_pde {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : IsOpen A)
    {F : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiffOn ℝ 1 u (U ×ˢ A))
    (hu_pde : ∀ x ∈ U, ∀ a ∈ A, F (gradient (fun y => u (y, a)) x, u (x, a), x) = 0)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiffOn ℝ 1 φ U)
    (hφA : Set.MapsTo φ U A)
    (hφ_env : ∀ x ∈ U,
      HasFDerivAt (fun a => u (x, a)) (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (φ x))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ x ∈ U, v x = u (x, φ x)) :
    ContDiffOn ℝ 1 v U ∧
      ∀ x ∈ U,
        HasFDerivAt v (innerSL ℝ (gradient (fun y => u (y, φ x)) x)) x ∧
        F (gradient v x, v x, x) = 0 := by
  have hv_cd : ContDiffOn ℝ 1 v U :=
    (hu.comp (contDiffOn_id.prodMk hφ) fun y hy => ⟨hy, hφA hy⟩).congr hv
  refine ⟨hv_cd, fun x hx => ?_⟩
  have hφx : φ x ∈ A := hφA hx
  have hu_diff : DifferentiableAt ℝ u (x, φ x) :=
    (hu.contDiffAt ((hU.prod hA).mem_nhds ⟨hx, hφx⟩)).differentiableAt one_ne_zero
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  set Du := fderiv ℝ u (x, φ x)
  set Dφ := fderiv ℝ φ x
  -- Spatial partial derivative of `u` at `(x, φ x)`
  have h_inl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (y, φ x))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (φ x) x)
  have hux_comp : HasFDerivAt (fun y => u (y, φ x))
      (Du.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m)))) x :=
    hu_diff.hasFDerivAt.comp x h_inl
  have hux_grad : HasFDerivAt (fun y => u (y, φ x))
      (innerSL ℝ (gradient (fun y => u (y, φ x)) x)) x := by
    rw [← toDual_eq_innerSL, ← hasGradientAt_iff_hasFDerivAt]
    exact hux_comp.differentiableAt.hasGradientAt
  have hDu_inl := hux_comp.unique hux_grad
  -- Parameter partial derivative of `u` at `(x, φ x)` vanishes by `(12)`
  have h_inr : HasFDerivAt (fun a : EuclideanSpace ℝ (Fin m) => (x, a))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) (φ x) :=
    (hasFDerivAt_const x (φ x)).prodMk (hasFDerivAt_id (φ x))
  have hua_comp : HasFDerivAt (fun a => u (x, a))
      (Du.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m)))) (φ x) :=
    hu_diff.hasFDerivAt.comp (φ x) h_inr
  have hDu_inr := hua_comp.unique (hφ_env x hx)
  -- Chain rule for `y ↦ u (y, φ y)` at `x`
  have h_graph : HasFDerivAt (fun y => (y, φ y))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod Dφ) x :=
    (hasFDerivAt_id x).prodMk hφ_diff.hasFDerivAt
  have huφ_comp : HasFDerivAt (fun y => u (y, φ y))
      (Du.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod Dφ)) x :=
    hu_diff.hasFDerivAt.comp x h_graph
  have hclm_eq :
      Du.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod Dφ) =
        innerSL ℝ (gradient (fun y => u (y, φ x)) x) := by
    ext ξ
    have hsplit : (ξ, Dφ ξ) =
        (ξ, (0 : EuclideanSpace ℝ (Fin m))) + ((0 : EuclideanSpace ℝ (Fin n)), Dφ ξ) := by
      ext <;> simp
    have h1 := DFunLike.congr_fun hDu_inl ξ
    have h2 := DFunLike.congr_fun hDu_inr (Dφ ξ)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, zero_apply] at h1 h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, hsplit, map_add, h1, h2, add_zero]
  rw [hclm_eq] at huφ_comp
  have hv_ev : v =ᶠ[𝓝 x] fun y => u (y, φ y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hv y hy
  have hv_fd : HasFDerivAt v (innerSL ℝ (gradient (fun y => u (y, φ x)) x)) x :=
    huφ_comp.congr_of_eventuallyEq hv_ev
  have hv_grad : gradient v x = gradient (fun y => u (y, φ x)) x := by
    have hhg : HasGradientAt v (gradient (fun y => u (y, φ x)) x) x := by
      rwa [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    exact hhg.gradient
  refine ⟨hv_fd, ?_⟩
  rw [hv_grad, hv x hx]
  exact hu_pde x hx (φ x) hφx

end PDEBase.HamiltonJacobi
