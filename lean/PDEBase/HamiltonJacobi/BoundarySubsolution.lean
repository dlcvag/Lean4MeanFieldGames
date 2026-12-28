/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BoundaryDynamicProgramming

/-!
# The state-constraint value is a viscosity subsolution in the interior

Part 3 (subsolution half) of the route to Tran's Theorem E.3 (`appendix-boundary-value.tex`,
lines 133–148). Let `w = boundaryDiscountedValue U H` be the discounted value over paths of the
closed domain. At a strict maximum point `x₀ ∈ U` of `w - φ` over `closure U`, run the straight
path `s ↦ x₀ - s v`, which stays in the open set `U` for short times, use the dynamic
programming bound `w(x₀) ≤ ∫₀ᵗ e^{-s} L(γ, v) ds + e^{-t} w(γ t)`, test against `φ` and divide
by `t`. This gives `w(x₀) + ⟨Dφ(x₀), v⟩ ≤ L(x₀, v)` for every `v`, and biconjugation
`H = L*` turns it into `w(x₀) + H(x₀, Dφ(x₀)) ≤ 0`.

## Main declarations

* `boundary_subsolution_inner_le_of_dpp`: the same inequality for any function that satisfies
  the dynamic programming bound along straight paths; it also serves the Dirichlet problem.
* `boundaryDiscountedValue_subsolution_inner_le`: the inequality for one velocity `v`.
* `boundaryDiscountedValue_add_hamiltonian_le_zero`: `w(x₀) + H(x₀, Dφ(x₀)) ≤ 0`.
* `boundaryDiscountedValue_isSubsolution_interior`: the interior half of the state-constraint
  definition, for `F(x, z, p) = z + H(x, p)`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- For a fixed velocity, the Lagrangian is continuous in the position on the closed domain. -/
theorem boundary_lagrangian_continuousOn_slice {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (v : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U) := by
  have hucont := boundary_lagrangian_uniformContinuousOn_ball hU_bdd hH hH_conv hH_sup
    (‖v‖ + 1)
  have hv' : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖v‖ + 1) := by
    rw [mem_ball_zero_iff]; linarith
  have hcomp : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) => (z, v)) (closure U) :=
    (continuousOn_id.prodMk continuousOn_const)
  have hmaps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin n) => (z, v)) (closure U)
      (closure U ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖v‖ + 1)) :=
    fun z hz => Set.mk_mem_prod hz hv'
  have hc := hucont.continuousOn.comp hcomp hmaps
  refine hc.congr (fun z _ => ?_)
  simp only [Function.comp_apply, Function.uncurry_apply_pair]

/-- **Interior test inequality, for any function with the dynamic programming bound.** Suppose
that `w(x₀)` is at most the cost of any short straight path inside `U` plus the discounted value
of `w` at its end. If `w - φ` has a maximum over the open set `U` at `x₀ ∈ U`, then
`w(x₀) + ⟨Dφ(x₀), v⟩ ≤ L(x₀, v)`, where `v` is the reversed velocity of the path. -/
theorem boundary_subsolution_inner_le_of_dpp {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ∀ v : EuclideanSpace ℝ (Fin n),
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U))
    {w φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    (hmax : ∀ y ∈ U, w y - φ y ≤ w x₀ - φ x₀) (v : EuclideanSpace ℝ (Fin n))
    (hdpp : ∀ t : ℝ, 0 < t → (∀ s ∈ Icc 0 t, segPath x₀ (x₀ - v) 0 1 s ∈ U) →
      IntegrableOn (fun s => Real.exp (-s) * lagrangianOfHamiltonian H
        (segPath x₀ (x₀ - v) 0 1 s) (-deriv (segPath x₀ (x₀ - v) 0 1) s)) (Ioc 0 t) →
      w (segPath x₀ (x₀ - v) 0 1 0) ≤ (∫ s in (0 : ℝ)..t,
        Real.exp (-s) * lagrangianOfHamiltonian H
          (segPath x₀ (x₀ - v) 0 1 s) (-deriv (segPath x₀ (x₀ - v) 0 1) s)) +
        Real.exp (-t) * w (segPath x₀ (x₀ - v) 0 1 t)) :
    w x₀ + inner ℝ (gradient φ x₀) v ≤ lagrangianOfHamiltonian H x₀ v := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := segPath x₀ (x₀ - v) 0 1
  have hγeq : ∀ s, γ s = x₀ - s • v := by
    intro s; simp [γ, segPath, sub_eq_add_neg]
  have hγd : ∀ s, -deriv γ s = v := by
    intro s; simp [γ, deriv_segPath]
  have hγ0 : γ 0 = x₀ := by simp [hγeq]
  have hγcont : Continuous γ := by
    have : γ = fun s => x₀ - s • v := funext hγeq
    rw [this]; fun_prop
  have hγder : HasDerivAt γ (-v) 0 := by
    have : γ = fun s => x₀ - s • v := funext hγeq
    rw [this]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_sub x₀
  -- the set of times for which the straight path stays in `U`
  have hVopen : IsOpen {s : ℝ | γ s ∈ U} := hU_open.preimage hγcont
  have h0V : (0 : ℝ) ∈ {s : ℝ | γ s ∈ U} := by simpa [hγ0] using hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
  have hVsub : ∀ s, |s| < r → γ s ∈ U := fun s hs =>
    hball (by simpa [Real.dist_eq] using hs)
  -- the integrand
  let f : ℝ → ℝ := fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) v
  have hfcont : ContinuousOn f {s : ℝ | γ s ∈ U} := by
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.mul ?_
    exact (hL v).comp hγcont.continuousOn (fun s hs => subset_closure hs)
  have hI : ∀ t, (∫ s in (0 : ℝ)..t,
      Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) =
      ∫ s in (0 : ℝ)..t, f s := by
    intro t
    simp only [hγd, f]
  -- the pointwise inequality for small positive times
  let g : ℝ → ℝ := fun t => (∫ s in (0 : ℝ)..t, f s) +
    Real.exp (-t) * (φ (γ t) - φ x₀) - (1 - Real.exp (-t)) * w x₀
  have hg_nonneg : ∀ t, 0 < t → t < r → 0 ≤ g t := by
    intro t ht htr
    have hsub : ∀ s ∈ Icc 0 t, γ s ∈ U := fun s hs =>
      hVsub s (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
    have hint : IntegrableOn (fun s => Real.exp (-s) *
        lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ioc 0 t) := by
      have : (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) = f := by
        funext s; simp only [hγd, f]
      rw [this]
      exact ((hfcont.mono (fun s hs => hsub s hs)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hdpp := hdpp t ht hsub hint
    change w (γ 0) ≤ (∫ s in (0 : ℝ)..t,
      Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-t) * w (γ t) at hdpp
    rw [hI t] at hdpp
    have hγt : γ t ∈ U := hsub t ⟨ht.le, le_rfl⟩
    have hm := hmax (γ t) hγt
    have he : 0 < Real.exp (-t) := Real.exp_pos _
    have hγ0' : γ 0 = x₀ := hγ0
    rw [hγ0'] at hdpp
    simp only [g]
    nlinarith [mul_le_mul_of_nonneg_left (show w (γ t) ≤ w x₀ + (φ (γ t) - φ x₀) by linarith) he.le]
  -- derivative of `g` at zero
  have hmeas : StronglyMeasurableAtFilter f (𝓝 0) volume :=
    (hfcont.mono (fun s hs => hs)).stronglyMeasurableAtFilter hVopen 0 h0V
  have hfc : ContinuousAt f 0 := hfcont.continuousAt (hVopen.mem_nhds h0V)
  have hdI : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right
      IntervalIntegrable.refl hmeas hfc
  have hφd : HasFDerivAt φ (fderiv ℝ φ x₀) (γ 0) := by
    rw [hγ0]; exact (hφ.differentiable one_ne_zero x₀).hasFDerivAt
  have hdφ : HasDerivAt (fun t => φ (γ t)) (fderiv ℝ φ x₀ (-v)) 0 :=
    hφd.comp_hasDerivAt 0 hγder
  have hde : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-0) * -1) 0 :=
    (hasDerivAt_neg (0 : ℝ)).exp
  have hg : HasDerivAt g ((f 0 + (-Real.exp (-0) * (φ (γ 0) - φ x₀) +
      Real.exp (-0) * fderiv ℝ φ x₀ (-v))) - Real.exp (-0) * w x₀) 0 := by
    have hB := hde.mul (hdφ.sub_const (φ x₀))
    have hC := ((hde.const_sub 1).mul_const (w x₀))
    refine HasDerivAt.congr_deriv ((hdI.add hB).sub hC) ?_
    ring
  have hg0 : g 0 = 0 := by simp [g, hγ0]
  have hslope := hg.tendsto_slope_zero_right
  have hnn : 0 ≤ (f 0 + (-Real.exp (-0) * (φ (γ 0) - φ x₀) +
      Real.exp (-0) * fderiv ℝ φ x₀ (-v))) - Real.exp (-0) * w x₀ := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have := hg_nonneg t ht.1 ht.2
    rw [zero_add, hg0, sub_zero]
    exact smul_nonneg (inv_nonneg.mpr ht.1.le) this
  have hgrad : fderiv ℝ φ x₀ v = inner ℝ (gradient φ x₀) v := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have hf0 : f 0 = lagrangianOfHamiltonian H x₀ v := by simp [f, hγ0]
  rw [hγ0, hf0, map_neg, hgrad] at hnn
  simp at hnn
  linarith

/-- **Interior test inequality.** If `u = boundaryDiscountedValue U H` and `u - φ` has a maximum
over `closure U` at an interior point `x₀` of the open set `U`, then
`u(x₀) + ⟨Dφ(x₀), v⟩ ≤ L(x₀, v)` for every velocity `v`. -/
theorem boundaryDiscountedValue_subsolution_inner_le {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y))
    (hL : ∀ v : EuclideanSpace ℝ (Fin n),
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    (hmax : ∀ y ∈ closure U, boundaryDiscountedValue U H y - φ y ≤
      boundaryDiscountedValue U H x₀ - φ x₀) (v : EuclideanSpace ℝ (Fin n)) :
    boundaryDiscountedValue U H x₀ + inner ℝ (gradient φ x₀) v ≤
      lagrangianOfHamiltonian H x₀ v :=
  boundary_subsolution_inner_le_of_dpp hU_open hL hφ hx₀
    (fun y hy => hmax y (subset_closure hy)) v fun t ht hsub hint =>
      boundaryDiscountedValue_le_segment_add_value hbdd ht.le
        (fun s hs => subset_closure (hsub s hs))
        (absolutelyContinuousOnInterval_segPath x₀ (x₀ - v) 0 1 0 t) hint

/-- Biconjugation turns the test inequalities `a + ⟨p, v⟩ ≤ L(x, v)` for all `v` into
`a + H(x, p) ≤ 0`. -/
theorem boundary_add_hamiltonian_le_zero_of_inner_le {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U) {a : ℝ}
    (h : ∀ v, a + inner ℝ p v ≤ lagrangianOfHamiltonian H x v) : a + H x p ≤ 0 := by
  have hconv := hH_conv x hx
  have hsup := boundary_hamiltonian_superlinear hH_sup hx
  have hbi := lagrangianOfHamiltonian_biconjugate hconv hsup p
  have hiSup := lagrangianOfHamiltonian_eq_iSup (H := lagrangianOfHamiltonian H) (x := x)
    (convexOn_lagrangianOfHamiltonian hconv hsup)
    (superlinear_lagrangianOfHamiltonian hconv hsup) p
  rw [hbi] at hiSup
  have hle : H x p ≤ -a := by
    rw [hiSup]
    refine ciSup_le fun q => ?_
    have := h q
    rw [real_inner_comm]
    linarith
  linarith

/-- **Subsolution inequality at an interior test point.** At a maximum point `x₀ ∈ U` of
`u - φ` over `closure U`, with `u = boundaryDiscountedValue U H`, one has
`u(x₀) + H(x₀, Dφ(x₀)) ≤ 0`. -/
theorem boundaryDiscountedValue_add_hamiltonian_le_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y))
    (hL : ∀ v : EuclideanSpace ℝ (Fin n),
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    (hmax : ∀ y ∈ closure U, boundaryDiscountedValue U H y - φ y ≤
      boundaryDiscountedValue U H x₀ - φ x₀) :
    boundaryDiscountedValue U H x₀ + H x₀ (gradient φ x₀) ≤ 0 :=
  boundary_add_hamiltonian_le_zero_of_inner_le hH_conv hH_sup (subset_closure hx₀) fun v =>
    boundaryDiscountedValue_subsolution_inner_le hU_open hbdd hL hφ hx₀ hmax v

/-- **The state-constraint value is a viscosity subsolution in the interior.** For
`F(x, z, p) = z + H(x, p)` and `u = boundaryDiscountedValue U H`, at every strict maximum
point `x₀ ∈ U` of `u - φ` over `closure U` (`φ` of class `C¹`), `F(x₀, u(x₀), Dφ(x₀)) ≤ 0`.
This is the first half of `IsStateConstraintViscositySolution`. -/
theorem boundaryDiscountedValue_isSubsolution_interior {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
      ∀ x₀ ∈ U, (∀ y ∈ closure U, y ≠ x₀ →
          boundaryDiscountedValue U H y - φ y <
            boundaryDiscountedValue U H x₀ - φ x₀) →
        (fun (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) p => z + H x p) x₀
          (boundaryDiscountedValue U H x₀) (gradient φ x₀) ≤ 0 := by
  intro φ hφ x₀ hx₀ hmax
  have hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y) := fun y _ =>
    boundaryDiscountedCosts_bddBelow hU_bdd hH hH_conv hH_sup y
  refine boundaryDiscountedValue_add_hamiltonian_le_zero hU_open hH_conv hH_sup hbdd
    (boundary_lagrangian_continuousOn_slice hU_bdd hH hH_conv hH_sup) hφ hx₀ ?_
  intro y hy
  by_cases hyx : y = x₀
  · rw [hyx]
  · exact (hmax y hy hyx).le

end PDEBase.HamiltonJacobi

end
