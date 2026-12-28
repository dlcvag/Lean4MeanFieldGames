/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.DoublingDerivatives

/-!
# Structure of the characteristic ODEs for nonlinear first-order PDEs

Following L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 3.2.1, Theorem 1
(printed p. 98; equations (1) and (11)–(12), printed pp. 96–98), we prove the structure theorem for
the characteristic system of a general nonlinear first-order partial differential equation
`F(Du, u, x) = 0` on an open set `U ⊆ ℝⁿ`: if `u ∈ C²(U)` solves `F(Du(y), u(y), y) = 0` on `U`
and a curve `x : ℝ → ℝⁿ` satisfies the projected characteristic equation
`x'(s) = D_p F(p(s), z(s), x(s))` at `s` with `x(s) ∈ U`, where `p = Du ∘ x` and `z = u ∘ x` on
`U`, then `p` and `z` satisfy the remaining characteristic equations
`p'(s) = -D_x F(p(s), z(s), x(s)) - D_z F(p(s), z(s), x(s)) p(s)` and
`z'(s) = ⟨D_p F(p(s), z(s), x(s)), p(s)⟩`, together with `F(p(s), z(s), x(s)) = 0`.

## Representation notes

* Ambient space is `EuclideanSpace ℝ (Fin n)`. Because `U` is open and `u` is `C²` on `U`, `u` is
  Fréchet differentiable at every `y ∈ U`, so `gradient u y` is always the genuine Euclidean
  gradient `Du(y)` on `U` (never Mathlib's junk zero).
* In Evans (printed p. 91), `F : ℝⁿ × ℝ × U → ℝ` is smooth; we require only the natural `C¹`
  regularity `ContDiffOn ℝ 1 F (Set.univ ×ˢ Set.univ ×ˢ U)` needed for the multivariable chain
  rule, express the partial derivatives `D_p F`, `D_z F`, `D_x F` at `(p(s), z(s), x(s))`
  non-vacuously via `HasFDerivAt`, and express derivatives along the curve via `HasDerivAt`.

## Main declarations

* `PDEBase.HamiltonJacobi.characteristic_ode_structure`: Evans §3.2.1, Theorem 1 (printed p. 98).
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private lemma hasFDerivAt_u_of_contDiffOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) :
    HasFDerivAt u (innerSL ℝ (gradient u y)) y := by
  have hdiff : DifferentiableAt ℝ u y :=
    (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
  rw [← toDual_eq_innerSL, ← hasGradientAt_iff_hasFDerivAt]
  exact hdiff.hasGradientAt

private lemma fderiv_triple_decomp {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {DF : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {p₀ x₀ dpF dxF : EuclideanSpace ℝ (Fin n)} {z₀ dzF : ℝ}
    (hDF : HasFDerivAt F DF (p₀, z₀, x₀))
    (hFp : HasFDerivAt (fun q => F (q, z₀, x₀)) (innerSL ℝ dpF) p₀)
    (hFz : HasFDerivAt (fun w => F (p₀, w, x₀)) (dzF • ContinuousLinearMap.id ℝ ℝ) z₀)
    (hFx : HasFDerivAt (fun y => F (p₀, z₀, y)) (innerSL ℝ dxF) x₀)
    (δp δx : EuclideanSpace ℝ (Fin n)) (δz : ℝ) :
    DF (δp, δz, δx) = inner ℝ dpF δp + dzF * δz + inner ℝ dxF δx := by
  have hp_emb :=
    (hasFDerivAt_id (𝕜 := ℝ) p₀).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) z₀ p₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) x₀ p₀))
  have hz_emb :=
    (hasFDerivAt_const (𝕜 := ℝ) p₀ z₀).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) z₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) x₀ z₀))
  have hx_emb :=
    (hasFDerivAt_const (𝕜 := ℝ) p₀ x₀).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) z₀ x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀))
  have hp_eq := (hDF.comp p₀ hp_emb).unique hFp
  have hz_eq := (hDF.comp z₀ hz_emb).unique hFz
  have hx_eq := (hDF.comp x₀ hx_emb).unique hFx
  have h1 : DF (δp, 0, 0) = inner ℝ dpF δp := by
    simpa [innerSL_apply_apply] using DFunLike.congr_fun hp_eq δp
  have h2 : DF (0, δz, 0) = dzF * δz := by
    simpa [smul_eq_mul] using DFunLike.congr_fun hz_eq δz
  have h3 : DF (0, 0, δx) = inner ℝ dxF δx := by
    simpa [innerSL_apply_apply] using DFunLike.congr_fun hx_eq δx
  have hsplit : (δp, δz, δx) = (δp, (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
      (((0 : EuclideanSpace ℝ (Fin n)), δz, (0 : EuclideanSpace ℝ (Fin n))) +
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), δx)) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, h1, h2, h3, add_assoc]

/-- **Structure of characteristic ODEs** (L. C. Evans, *Partial Differential Equations*, 2nd ed.,
§3.2.1, Theorem 1, printed p. 98, equations (11)–(12)).

Let `U ⊆ ℝⁿ` be open, let `F : ℝⁿ × ℝ × ℝⁿ → ℝ` be `C¹` on `ℝⁿ × ℝ × U`, and let `u : ℝⁿ → ℝ` be
`C²` on `U` and solve `F(Du(y), u(y), y) = 0` for all `y ∈ U`. Suppose `p : ℝ → ℝⁿ` and
`z : ℝ → ℝ` satisfy `p(r) = Du(x(r))` and `z(r) = u(x(r))` whenever `x(r) ∈ U`. At any parameter
`s` with `x(s) ∈ U`, if `F` has partial derivatives `dpF = D_p F(p(s), z(s), x(s))`,
`dzF = D_z F(p(s), z(s), x(s))`, and `dxF = D_x F(p(s), z(s), x(s))`, and `x` satisfies the
projected characteristic equation `x'(s) = dpF`, then `p` satisfies
`p'(s) = -dxF - dzF • p(s)`, `z` satisfies `z'(s) = ⟨dpF, p(s)⟩`, and `F(p(s), z(s), x(s)) = 0`.

Compared with Evans's statement for smooth `F`, we require only `C¹` regularity of `F` on
`ℝⁿ × ℝ × U` (the minimal hypothesis justifying the multivariable chain rule on `F`), represent
partial derivatives of `F` via `HasFDerivAt` and curve derivatives via `HasDerivAt` so that no
derivative can default to zero, and include identity (12), `F(p(s), z(s), x(s)) = 0`. -/
theorem characteristic_ode_structure {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.univ ×ˢ Set.univ ×ˢ U))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U)
    (hu_pde : ∀ y ∈ U, F (gradient u y, u y, y) = 0)
    {x p : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ}
    (hp : ∀ r, x r ∈ U → p r = gradient u (x r))
    (hz : ∀ r, x r ∈ U → z r = u (x r))
    {s : ℝ} (hs : x s ∈ U)
    {dpF dxF : EuclideanSpace ℝ (Fin n)} {dzF : ℝ}
    (hFp : HasFDerivAt (fun q => F (q, z s, x s)) (innerSL ℝ dpF) (p s))
    (hFz : HasFDerivAt (fun w => F (p s, w, x s)) (dzF • ContinuousLinearMap.id ℝ ℝ) (z s))
    (hFx : HasFDerivAt (fun y => F (p s, z s, y)) (innerSL ℝ dxF) (x s))
    (hx_ode : HasDerivAt x dpF s) :
    HasDerivAt p (-dxF - dzF • p s) s ∧
      HasDerivAt z (inner ℝ dpF (p s)) s ∧
      F (p s, z s, x s) = 0 := by
  have hps : p s = gradient u (x s) := hp s hs
  have hzs : z s = u (x s) := hz s hs
  have hxU_ev : ∀ᶠ r in 𝓝 s, x r ∈ U := hx_ode.continuousAt.eventually (hU.mem_nhds hs)
  have hp_ev : p =ᶠ[𝓝 s] fun r => gradient u (x r) := hxU_ev.mono fun r hr => hp r hr
  have hz_ev : z =ᶠ[𝓝 s] fun r => u (x r) := hxU_ev.mono fun r hr => hz r hr
  have hu_at : ContDiffAt ℝ 2 u (x s) := hu.contDiffAt (hU.mem_nhds hs)
  have hu_fd : HasFDerivAt u (innerSL ℝ (gradient u (x s))) (x s) :=
    hasFDerivAt_u_of_contDiffOn hU hu hs
  -- Characteristic equation (11)(b) for `z(s) = u(x(s))`
  have hz_ode : HasDerivAt z (inner ℝ dpF (p s)) s := by
    have hcomp : HasDerivAt (fun r => u (x r)) ((innerSL ℝ (gradient u (x s))) dpF) s :=
      hu_fd.comp_hasDerivAt s hx_ode
    rw [innerSL_apply_apply, ← hps, real_inner_comm] at hcomp
    exact hcomp.congr_of_eventuallyEq hz_ev
  -- Second derivative of `u` and Fréchet derivative of `gradient u` at `x s`
  set D2u := fderiv ℝ (fderiv ℝ u) (x s)
  have hdfu : HasFDerivAt (fderiv ℝ u) D2u (x s) :=
    ((hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  set symmCLM :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hgrad_fd : HasFDerivAt (gradient u) (symmCLM.comp D2u) (x s) :=
    symmCLM.hasFDerivAt.comp (x s) hdfu
  have hsymm : IsSymmSndFDerivAt ℝ u (x s) := hu_at.isSymmSndFDerivAt (by simp)
  -- Joint Fréchet derivative of `F` at `(p s, z s, x s)`
  have hF_open : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Set.univ : Set ℝ) ×ˢ U) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hF_diff : DifferentiableAt ℝ F (p s, z s, x s) :=
    (hF.contDiffAt (hF_open.mem_nhds ⟨trivial, trivial, hs⟩)).differentiableAt one_ne_zero
  set DF := fderiv ℝ F (p s, z s, x s)
  -- Differentiate `y ↦ F(gradient u y, u y, y) = 0` at `x s`
  have hΦ_fd : HasFDerivAt (fun y => (gradient u y, u y, y))
      ((symmCLM.comp D2u).prod
        ((innerSL ℝ (gradient u (x s))).prod (ContinuousLinearMap.id ℝ _))) (x s) :=
    hgrad_fd.prodMk (hu_fd.prodMk (hasFDerivAt_id (x s)))
  have hF_at_xs : HasFDerivAt F DF (gradient u (x s), u (x s), x s) := by
    rw [← hps, ← hzs]
    exact hF_diff.hasFDerivAt
  have hFΦ_fd : HasFDerivAt (fun y => F (gradient u y, u y, y))
      (DF.comp ((symmCLM.comp D2u).prod
        ((innerSL ℝ (gradient u (x s))).prod (ContinuousLinearMap.id ℝ _)))) (x s) :=
    hF_at_xs.comp (x s) hΦ_fd
  have hFΦ_zero : HasFDerivAt (fun y => F (gradient u y, u y, y))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x s) := by
    have hev : (fun y => F (gradient u y, u y, y)) =ᶠ[𝓝 (x s)] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hs) fun y hy => hu_pde y hy
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (x s)).congr_of_eventuallyEq hev
  have hzero_eq := hFΦ_fd.unique hFΦ_zero
  -- Identify `symmCLM (D2u dpF)` via symmetry of `D2u`
  have hgrad_deriv_eq : symmCLM (D2u dpF) = -dxF - dzF • p s := by
    apply ext_inner_right ℝ
    intro ξ
    have hξ := DFunLike.congr_fun hzero_eq ξ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, innerSL_apply_apply] at hξ
    rw [fderiv_triple_decomp hF_diff.hasFDerivAt hFp hFz hFx
      (symmCLM (D2u ξ)) ξ (inner ℝ (gradient u (x s)) ξ)] at hξ
    have hsym_inner : inner ℝ dpF (symmCLM (D2u ξ)) = inner ℝ (symmCLM (D2u dpF)) ξ := by
      have h1 : inner ℝ (symmCLM (D2u ξ)) dpF = D2u ξ dpF := by
        change InnerProductSpace.toDual ℝ _
          ((InnerProductSpace.toDual ℝ _).symm (D2u ξ)) dpF = D2u ξ dpF
        rw [LinearIsometryEquiv.apply_symm_apply]
      have h2 : inner ℝ (symmCLM (D2u dpF)) ξ = D2u dpF ξ := by
        change InnerProductSpace.toDual ℝ _
          ((InnerProductSpace.toDual ℝ _).symm (D2u dpF)) ξ = D2u dpF ξ
        rw [LinearIsometryEquiv.apply_symm_apply]
      rw [real_inner_comm, h1, hsymm.eq ξ dpF, h2]
    rw [hsym_inner, ← hps] at hξ
    rw [inner_sub_left, inner_neg_left, real_inner_smul_left]
    linarith
  have hp_ode : HasDerivAt p (-dxF - dzF • p s) s := by
    have hcomp : HasDerivAt (fun r => gradient u (x r)) (symmCLM (D2u dpF)) s :=
      hgrad_fd.comp_hasDerivAt s hx_ode
    rw [hgrad_deriv_eq] at hcomp
    exact hcomp.congr_of_eventuallyEq hp_ev
  exact ⟨hp_ode, hz_ode, hps ▸ hzs ▸ hu_pde (x s) hs⟩

end PDEBase.HamiltonJacobi
