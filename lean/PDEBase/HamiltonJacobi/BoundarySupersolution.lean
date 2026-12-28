/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BoundarySubsolution
import PDEBase.Spec.HamiltonJacobi.BoundaryViscosity

/-!
# The supersolution property of discounted value functions up to the boundary

The supersolution half of Theorems E.3 and E.5 of Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`appendix-boundary-value.tex`, lines 133–148 and 209–230), which the book states
without proof. If a test function `φ` touches a value function from below at `x₀` and the
inequality `φ + H(x, Dφ) ≥ 0` failed at `x₀`, it would fail near `x₀` by a fixed amount `θ`. The
Fenchel inequality, integrated along a path that stays near `x₀` up to time `T`, then makes the
cost of the path exceed the value by `θ (1 - e^{-T})`. Superlinearity bounds from below the time
a path of bounded cost needs to leave a neighbourhood of `x₀`, so nearly optimal paths give a
contradiction. No bound on the speed of these paths is used.

## Main declarations

* `boundary_verification`: the integrated Fenchel inequality along a path.
* `boundary_displacement_le`: the cost of a path controls its displacement.
* `boundary_supersolution_of_near_optimal`: the supersolution inequality from nearly optimal
  paths, which may stop on an exit set.
* `boundaryDiscountedValue_isSupersolution`: the state-constraint value is a supersolution on
  the closed domain.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- A function of class `C¹` composed with an absolutely continuous path is absolutely
continuous. -/
theorem boundary_absolutelyContinuous_comp {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (fun s => φ (γ s)) a b := by
  obtain ⟨B, hB⟩ := hγ.exists_bound
  obtain ⟨K, hK⟩ := hφ.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) B) (isCompact_closedBall _ _)
  exact hK.comp_absolutelyContinuousOnInterval (fun s hs => by simpa using hB s hs) hγ

/-- An absolutely continuous path is differentiable almost everywhere. -/
theorem boundary_ae_hasDerivAt {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ s, s ∈ uIcc a b → HasDerivAt γ (deriv γ s) s := by
  filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hsab
  exact (hs hsab).hasDerivAt

/-- The Fréchet derivative in terms of the gradient. -/
theorem boundary_fderiv_eq_inner {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : fderiv ℝ φ x v = inner ℝ (gradient φ x) v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- **Integrated Fenchel inequality.** If `φ + H(x, Dφ) ≤ -θ` along a path of the closed domain
on `(0, T)`, then the discounted action up to time `T` plus `e^{-T} φ(γ(T))` exceeds `φ(γ(0))`
by at least `θ (1 - e^{-T})`. -/
theorem boundary_verification {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {T θ : ℝ} (hT : 0 ≤ T)
    (hγU : ∀ s ∈ Icc 0 T, γ s ∈ closure U)
    (hγ : AbsolutelyContinuousOnInterval γ 0 T)
    (hint : IntervalIntegrable
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) volume 0 T)
    (hθ : ∀ s ∈ Icc 0 T, φ (γ s) + H (γ s) (gradient φ (γ s)) ≤ -θ) :
    φ (γ 0) + θ * (1 - Real.exp (-T)) ≤
      (∫ s in (0 : ℝ)..T, Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-T) * φ (γ T) := by
  have hexpd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
    intro s; simpa using (hasDerivAt_neg s).exp
  have hexpc : ContDiff ℝ 1 fun s : ℝ => Real.exp (-s) := by fun_prop
  have hG : AbsolutelyContinuousOnInterval (fun s => Real.exp (-s) * φ (γ s)) 0 T :=
    (hexpc.contDiffOn.absolutelyContinuousOnInterval).mul
      (boundary_absolutelyContinuous_comp hφ hγ)
  have hFTC := PDEBase.Interface.integral_deriv_eq_sub_of_absolutelyContinuousOnInterval hG
  have hGi := PDEBase.Interface.intervalIntegrable_deriv_of_absolutelyContinuousOnInterval hG
  have hEi : IntervalIntegrable (fun s : ℝ => θ * Real.exp (-s)) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hE : ∫ s in (0 : ℝ)..T, θ * Real.exp (-s) = θ * (1 - Real.exp (-T)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (f := fun s => -(θ * Real.exp (-s))) (f' := fun s => θ * Real.exp (-s))
      (fun s _ => by simpa using ((hexpd s).const_mul θ).fun_neg) hEi
    rw [h]; simp; ring
  have hmono : ∫ s in (0 : ℝ)..T, (θ * Real.exp (-s) -
      deriv (fun s => Real.exp (-s) * φ (γ s)) s) ≤
      ∫ s in (0 : ℝ)..T,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s) := by
    refine intervalIntegral.integral_mono_ae_restrict hT (hEi.sub hGi) hint ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [boundary_ae_hasDerivAt hγ] with s hs hsT
    have hd := hs (by rwa [uIcc_of_le hT])
    have h1 : HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ s) (deriv γ s)) s :=
      ((hφ.differentiable one_ne_zero) (γ s)).hasFDerivAt.comp_hasDerivAt s hd
    have h2 := ((hexpd s).mul h1).deriv
    change θ * Real.exp (-s) - deriv ((fun s => Real.exp (-s)) * fun s => φ (γ s)) s ≤ _
    rw [h2, boundary_fderiv_eq_inner]
    have h3 := boundary_inner_sub_le_lagrangian hH_conv hH_sup (hγU s hsT)
      (gradient φ (γ s)) (-deriv γ s)
    rw [inner_neg_right] at h3
    have h4 := hθ s hsT
    have h5 : θ + φ (γ s) - inner ℝ (gradient φ (γ s)) (deriv γ s) ≤
        lagrangianOfHamiltonian H (γ s) (-deriv γ s) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-s)).le
    linarith
  rw [intervalIntegral.integral_sub hEi hGi, hE, hFTC] at hmono
  simp only [neg_zero, Real.exp_zero, one_mul] at hmono
  linarith

/-- The Lagrangian grows faster than any linear function of the speed, uniformly on the closed
domain. -/
theorem boundary_lagrangian_superlinear {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ closure U, ∀ v, K * ‖v‖ - c ≤ lagrangianOfHamiltonian H x v := by
  obtain ⟨M, hM⟩ := boundary_hamiltonian_bounded_on_ball hU_bdd hH K
  refine ⟨|M|, abs_nonneg _, fun x hx v => ?_⟩
  have hp : ‖(K * ‖v‖⁻¹) • v‖ ≤ K := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_right hK (inv_mul_le_one (a := ‖v‖))
  have h1 := boundary_inner_sub_le_lagrangian hH_conv hH_sup hx ((K * ‖v‖⁻¹) • v) v
  have h2 : inner ℝ ((K * ‖v‖⁻¹) • v) v = K * ‖v‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖v‖ 0 with h | h
    · simp [h]
    · field_simp
  have h3 := (abs_le.mp (hM x hx _ hp)).2
  linarith [le_abs_self M]

/-- The discounted action up to a time `T ≤ 1` controls the displacement of the path. -/
theorem boundary_displacement_le {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {K c : ℝ} (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hL : ∀ x ∈ closure U, ∀ v, K * ‖v‖ - c ≤ lagrangianOfHamiltonian H x v)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hγU : ∀ s ∈ Icc 0 T, γ s ∈ closure U)
    (hγ : AbsolutelyContinuousOnInterval γ 0 T)
    (hint : IntervalIntegrable
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) volume 0 T) :
    Real.exp (-1) * K * ‖γ T - γ 0‖ ≤
      (∫ s in (0 : ℝ)..T, Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        c * T := by
  have hd := PDEBase.Interface.intervalIntegrable_deriv_of_absolutelyContinuousOnInterval hγ
  have hFTC := PDEBase.Interface.integral_deriv_eq_sub_of_absolutelyContinuousOnInterval hγ
  have h1 : ‖γ T - γ 0‖ ≤ ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ := by
    rw [← hFTC]; exact intervalIntegral.norm_integral_le_integral_norm hT
  have hmono : ∫ s in (0 : ℝ)..T, (Real.exp (-1) * K * ‖deriv γ s‖ - c) ≤
      ∫ s in (0 : ℝ)..T,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s) := by
    refine intervalIntegral.integral_mono_on hT
      ((hd.norm.const_mul _).sub intervalIntegrable_const) hint fun s hs => ?_
    have h2 := hL (γ s) (hγU s hs) (-deriv γ s)
    rw [norm_neg] at h2
    have h3 : Real.exp (-1) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith [hs.2])
    have h4 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-s)).le
    have h6 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hK (norm_nonneg (deriv γ s)))
    nlinarith [mul_le_mul_of_nonneg_right h4 hc]
  rw [intervalIntegral.integral_sub (hd.norm.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  have h7 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos (-1)).le hK)
  linarith

/-- **The supersolution inequality from nearly optimal paths.** Let `φ ≤ w` on the closed
domain, and suppose that from points arbitrarily close to `x₀` there are paths, on `[0, T]` with
`T ≤ 1`, along which the action plus the discounted value `w` stays below `φ(γ(0)) + ε`, and
which either last until `T = 1` or stop at time `T` on the exit set `S`, with exit cost `b`. If
`b` exceeds `φ` by a fixed amount on `S` near `x₀`, then `φ(x₀) + H(x₀, Dφ(x₀)) ≥ 0`. -/
theorem boundary_supersolution_of_near_optimal {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {w φ b : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure U)
    (hφw : ∀ y ∈ closure U, φ y ≤ w y) {C : ℝ} (hC : ∀ y ∈ closure U, |w y| ≤ C)
    {S : Set (EuclideanSpace ℝ (Fin n))} {κ r₁ : ℝ} (hκ : 0 < κ) (hr₁ : 0 < r₁)
    (hS : ∀ z ∈ S, ‖z - x₀‖ < r₁ → φ z + κ ≤ b z)
    (hpath : ∀ ε > 0, ∀ δ > 0, ∃ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ),
      ‖γ 0 - x₀‖ < δ ∧ 0 < T ∧ T ≤ 1 ∧ (∀ s ∈ Icc 0 T, γ s ∈ closure U) ∧
      AbsolutelyContinuousOnInterval γ 0 T ∧
      IntervalIntegrable
        (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) volume 0 T ∧
      (∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
          Real.exp (-t) * w (γ t) ≤ φ (γ 0) + ε) ∧
      ((T = 1 ∧ (∫ s in (0 : ℝ)..T,
          Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
            Real.exp (-T) * w (γ T) ≤ φ (γ 0) + ε) ∨
        (γ T ∈ S ∧ (∫ s in (0 : ℝ)..T,
          Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
            Real.exp (-T) * b (γ T) ≤ φ (γ 0) + ε))) :
    0 ≤ φ x₀ + H x₀ (gradient φ x₀) := by
  by_contra hcon
  push Not at hcon
  set θ := -(φ x₀ + H x₀ (gradient φ x₀)) / 2 with hθ
  have hθpos : 0 < θ := by rw [hθ]; linarith
  -- the inequality fails by `θ` near `x₀`
  have hgc : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hc : ContinuousOn (fun z => φ z + H z (gradient φ z)) (closure U) :=
    hφ.continuous.continuousOn.add
      (hH.comp (continuousOn_id.prodMk hgc.continuousOn) fun z hz => ⟨hz, mem_univ _⟩)
  have hev := (hc x₀ hx₀).tendsto.eventually_lt_const
    (show φ x₀ + H x₀ (gradient φ x₀) < -θ by rw [hθ]; linarith)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨r₃, hr₃, hb₃⟩ := Metric.continuousAt_iff.mp
    (hφ.continuous.continuousAt (x := x₀)) 1 one_pos
  set r := min r₁ r₂ / 2 with hr
  have hrpos : 0 < r := by positivity
  have hrr₁ : r < r₁ := by rw [hr]; linarith [min_le_left r₁ r₂, lt_min hr₁ hr₂]
  have hrr₂ : r < r₂ := by rw [hr]; linarith [min_le_right r₁ r₂, lt_min hr₁ hr₂]
  have hnear : ∀ z ∈ closure U, ‖z - x₀‖ ≤ r → φ z + H z (gradient φ z) ≤ -θ := fun z hz hzr =>
    le_of_lt (hb₂ ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, hz⟩)
  -- the time needed to leave the neighbourhood
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x₀ hx₀)
  set D := |φ x₀| + 2 + C with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  set K := (D + 1) / (Real.exp (-1) * (r / 2)) with hK
  have hKpos : 0 < K := by positivity
  have hKe : Real.exp (-1) * K * (r / 2) = D + 1 := by rw [hK]; field_simp
  obtain ⟨c, hc0, hcL⟩ := boundary_lagrangian_superlinear hU_bdd hH hH_conv hH_sup hKpos.le
  set τ := 1 / (c + 1) with hτ
  have hτpos : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one (by positivity)]; linarith
  have hexpτ : 0 < 1 - Real.exp (-τ) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτpos); linarith
  set ε := min (min (θ * (1 - Real.exp (-τ))) κ) 1 / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hmin : 0 < min (min (θ * (1 - Real.exp (-τ))) κ) 1 := by positivity
  have hε1 : ε < θ * (1 - Real.exp (-τ)) := by
    have := (min_le_left (min (θ * (1 - Real.exp (-τ))) κ) 1).trans (min_le_left _ _)
    rw [hε]; linarith
  have hε2 : ε < κ := by
    have := (min_le_left (min (θ * (1 - Real.exp (-τ))) κ) 1).trans (min_le_right _ _)
    rw [hε]; linarith
  have hε3 : ε ≤ 1 := by
    have := min_le_right (min (θ * (1 - Real.exp (-τ))) κ) 1
    rw [hε]; linarith
  have hεθ : ε < θ := by nlinarith only [hε1, mul_pos hθpos (Real.exp_pos (-τ))]
  have hgain : ∀ t, τ ≤ t → ε < θ * (1 - Real.exp (-t)) := fun t ht => by
    have : Real.exp (-t) ≤ Real.exp (-τ) := Real.exp_le_exp.mpr (by linarith)
    nlinarith only [hε1, mul_le_mul_of_nonneg_left this hθpos.le]
  obtain ⟨γ, T, hγ0, hT, hT1, hγU, hγac, hint, hrun, hend⟩ :=
    hpath ε hεpos (min (r / 2) r₃) (by positivity)
  have hγ0r : ‖γ 0 - x₀‖ < r / 2 := hγ0.trans_le (min_le_left _ _)
  have hφ0 : φ (γ 0) ≤ |φ x₀| + 1 := by
    have := hb₃ (x := γ 0) (by rw [dist_eq_norm]; exact hγ0.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2, le_abs_self (φ x₀)]
  have hver : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ‖γ s - x₀‖ ≤ r) →
      φ (γ 0) + θ * (1 - Real.exp (-t)) ≤ (∫ s in (0 : ℝ)..t,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
          Real.exp (-t) * φ (γ t) := by
    intro t ht hst
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
    have hU' : ∀ s ∈ Icc 0 t, γ s ∈ closure U := fun s hs => hγU s ⟨hs.1, hs.2.trans ht.2⟩
    exact boundary_verification hH_conv hH_sup hφ ht.1 hU' (hγac.mono hsub)
      (hint.mono_set hsub) fun s hs => hnear _ (hU' s hs) (hst s hs)
  by_cases hstay : ∀ s ∈ Icc 0 T, ‖γ s - x₀‖ ≤ r
  · -- the path stays near `x₀` until time `T`
    have h1 := hver T ⟨hT.le, le_rfl⟩ hstay
    have hTm : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    rcases hend with ⟨hT1', h2⟩ | ⟨hTS, h2⟩
    · have h3 := mul_le_mul_of_nonneg_left (hφw _ (hγU T hTm)) (Real.exp_pos (-T)).le
      have h4 := hgain T (by rw [hT1']; exact hτ1)
      linarith
    · have h3 := mul_le_mul_of_nonneg_left
        (hS _ hTS ((hstay T hTm).trans_lt hrr₁)) (Real.exp_pos (-T)).le
      have h4 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith only [h1, h2, h3, mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hεθ.le),
        mul_pos (Real.exp_pos (-T)) (sub_pos.mpr hε2)]
  · -- the path leaves the neighbourhood, for the first time at `σ < T`
    push Not at hstay
    obtain ⟨s₁, hs₁, hs₁r⟩ := hstay
    have hγc : ContinuousOn (fun s => ‖γ s - x₀‖) (Icc 0 T) := by
      have := hγac.continuousOn
      rw [uIcc_of_le hT.le] at this
      exact (this.sub continuousOn_const).norm
    have hIVT : ∀ s ∈ Icc 0 T, r < ‖γ s - x₀‖ → ∃ t ∈ Icc 0 s, ‖γ t - x₀‖ = r := by
      intro s hs hsr
      exact intermediate_value_Icc hs.1 (hγc.mono (Icc_subset_Icc_right hs.2))
        ⟨by linarith, hsr.le⟩
    have hAc : IsCompact (Icc 0 T ∩ (fun s => ‖γ s - x₀‖) ⁻¹' {r}) :=
      isCompact_Icc.of_isClosed_subset
        (hγc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨t₁, ht₁, ht₁r⟩ := hIVT s₁ hs₁ hs₁r
    obtain ⟨σ, ⟨hσT, hσr⟩, hσmin⟩ := hAc.exists_isLeast
      ⟨t₁, ⟨ht₁.1, ht₁.2.trans hs₁.2⟩, ht₁r⟩
    replace hσr : ‖γ σ - x₀‖ = r := hσr
    have hσs : σ ≤ t₁ := hσmin ⟨⟨ht₁.1, ht₁.2.trans hs₁.2⟩, ht₁r⟩
    have hσlt : σ < T := by
      refine lt_of_le_of_ne hσT.2 fun h => ?_
      have : s₁ = σ := le_antisymm (hs₁.2.trans h.ge) (hσs.trans ht₁.2)
      rw [this] at hs₁r; linarith
    have hσstay : ∀ s ∈ Icc 0 σ, ‖γ s - x₀‖ ≤ r := by
      intro s hs
      by_contra hsr
      push Not at hsr
      obtain ⟨t, ht, htr⟩ := hIVT s ⟨hs.1, hs.2.trans hσT.2⟩ hsr
      have h1 : σ ≤ t := hσmin ⟨⟨ht.1, ht.2.trans (hs.2.trans hσT.2)⟩, htr⟩
      have h2 : s = σ := le_antisymm hs.2 (h1.trans ht.2)
      rw [h2] at hsr; linarith
    have hrunσ := hrun σ ⟨hσT.1, hσlt⟩
    have hsub : uIcc 0 σ ⊆ uIcc 0 T := by
      rw [uIcc_of_le hσT.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hσT.2
    have hdisp := boundary_displacement_le hKpos.le hc0 hcL hσT.1 (hσT.2.trans hT1)
      (fun s hs => hγU s ⟨hs.1, hs.2.trans hσT.2⟩) (hγac.mono hsub) (hint.mono_set hsub)
    have hmove : r / 2 ≤ ‖γ σ - γ 0‖ := by
      have := norm_add_le (γ σ - γ 0) (γ 0 - x₀)
      rw [sub_add_sub_cancel, hσr] at this
      linarith
    have hwσ := (abs_le.mp (hC _ (hγU σ hσT))).1
    have hexpσ : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hσT.1])
    have hrunD : (∫ s in (0 : ℝ)..σ,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) ≤ D := by
      have h1 : -C ≤ Real.exp (-σ) * w (γ σ) := by
        have h2 := mul_le_mul_of_nonneg_left hwσ (Real.exp_pos (-σ)).le
        have h3 := mul_le_mul_of_nonneg_right hexpσ hC0
        linarith only [h2, h3]
      rw [hD]; linarith only [h1, hrunσ, hφ0, hε3]
    have hστ : τ ≤ σ := by
      have h1 := mul_le_mul_of_nonneg_left hmove (mul_pos he hKpos).le
      rw [hKe] at h1
      have h2 : 1 ≤ c * σ := by linarith only [h1, hdisp, hrunD]
      rw [hτ, div_le_iff₀ (by positivity)]
      linarith only [h2, hσT.1]
    have h1 := hver σ hσT hσstay
    have h2 := mul_le_mul_of_nonneg_left (hφw _ (hγU σ hσT)) (Real.exp_pos (-σ)).le
    linarith only [hgain σ hστ, h1, h2, hrunσ]

/-- **The state-constraint value is a viscosity supersolution on the closed domain.** -/
theorem boundaryDiscountedValue_isSupersolution {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    IsBoundaryViscositySupersolution U (fun x z p => z + H x p) (fun x z p => z + H x p)
      (boundaryDiscountedValue U H) := by
  intro φ hφ x₀ hx₀ hmin
  set w := boundaryDiscountedValue U H with hw
  have hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y) := fun y _ =>
    boundaryDiscountedCosts_bddBelow hU_bdd hH hH_conv hH_sup y
  obtain ⟨C, hC⟩ := boundaryDiscountedValue_bounded hU_ne hU_bdd hH hH_conv hH_sup
  -- normalize the test function so that it touches `w` at `x₀`
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y + (w x₀ - φ x₀)
  have hψ0 : ψ x₀ = w x₀ := by simp [ψ]
  have hψg : gradient ψ x₀ = gradient φ x₀ := by
    simp only [gradient, ψ, fderiv_add_const]
  have key : 0 ≤ ψ x₀ + H x₀ (gradient ψ x₀) := by
    refine boundary_supersolution_of_near_optimal hU_bdd hH hH_conv hH_sup (w := w) (b := w)
      (hφ.add contDiff_const) hx₀ (fun y hy => ?_) hC (S := ∅) one_pos one_pos
      (fun z hz => hz.elim) fun ε hε δ hδ => ?_
    · by_cases h : y = x₀
      · rw [h]; exact hψ0.le
      · have := hmin y hy h
        change φ y + (w x₀ - φ x₀) ≤ w y
        linarith
    · obtain ⟨A, ⟨γ, hγ0, hγU, hγac, hγint, rfl⟩, _, hA⟩ :=
        boundaryDiscountedValue_exists_cost_lt hx₀ (hbdd x₀ hx₀) hε
      have hall : ∀ t, 0 ≤ t → (∫ s in (0 : ℝ)..t,
          Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
            Real.exp (-t) * w (γ t) ≤ ψ (γ 0) + ε := fun t ht => by
        have := boundaryDiscountedValue_run_add_le_action hγU hγac hγint ht
          (hbdd _ (hγU t ht))
        rw [hγ0, hψ0]
        linarith
      refine ⟨γ, 1, by simpa [hγ0] using hδ, one_pos, le_rfl, fun s hs => hγU s hs.1,
        hγac 1 one_pos, ?_, fun t ht => hall t ht.1, Or.inl ⟨rfl, hall 1 zero_le_one⟩⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hγint.mono_set fun s hs => hs.1.le
  rw [hψ0, hψg] at key
  exact ⟨fun _ => key, fun _ => le_max_of_le_left key⟩

end PDEBase.HamiltonJacobi

end
