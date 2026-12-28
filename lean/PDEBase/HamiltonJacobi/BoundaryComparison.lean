/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BoundaryDomain
import PDEBase.Spec.HamiltonJacobi.BoundaryViscosity

/-!
# Comparison up to the boundary for `u + H(x, Du) = 0`

Comparison principles for the state-constraint and Dirichlet problems of Appendix E of Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`appendix-boundary-value.tex`). The book
states Theorems E.3 and E.5 without proof and refers to Soner, whose shifted doubling of
variables is used here. At a maximum point `x₀` of `u - v` over the closed domain, the function
`u(x) - v(y) - |(x - y)/ε - η|² - |y - x₀|²` is maximized, where the shift `η` points into the
domain, or out of it, so that one of the two maximum points is interior. Superlinearity of `H`
and the subsolution inequality bound the gradients, so no Lipschitz estimate is needed.

## Main declarations

* `boundaryDomain_inward_cone`: a regular domain contains a uniform cone at each point.
* `boundary_le_of_shifted_doubling`: the doubling argument at one maximum point.
* `stateConstraint_comparison`, `dirichlet_comparison`: the comparison principles.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Near each point of the closed domain there is a direction `ν` such that all short
displacements in directions close to `ν` lead from the closed domain into the open domain. -/
theorem boundaryDomain_inward_cone {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure U) :
    ∃ (ν : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
      ∀ z ∈ closure U, ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ), ‖z - x₀‖ < r → ‖w - ν‖ < r →
        0 < t → t < r → z + t • w ∈ U := by
  have hopen : IsOpen U := boundaryDomain_isOpen hρ.continuous hUρ
  have hcl := boundaryDomain_closure_eq hρ.continuous hUρ hgrad
  by_cases hxU : x₀ ∈ U
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hxU
    refine ⟨0, min 1 (δ / 2), by positivity, fun z _ w t hz hw ht htr => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    rw [sub_zero] at hw
    have h1 : ‖z + t • w - x₀‖ ≤ ‖z - x₀‖ + t * ‖w‖ := by
      calc ‖z + t • w - x₀‖ = ‖(z - x₀) + t • w‖ := by congr 1; abel
        _ ≤ ‖z - x₀‖ + ‖t • w‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    have h2 : t * ‖w‖ ≤ 1 * ‖w‖ :=
      mul_le_mul_of_nonneg_right (htr.le.trans (min_le_left _ _)) (norm_nonneg _)
    linarith [hz.trans_le (min_le_right _ _), hw.trans_le (min_le_right _ _)]
  · have hx0 : ρ x₀ = 0 := by
      have h1 : ρ x₀ ≤ 0 := by rw [hcl] at hx₀; exact hx₀
      have h2 : ¬ ρ x₀ < 0 := by rw [hUρ] at hxU; exact hxU
      linarith [not_lt.mp h2]
    set ν : EuclideanSpace ℝ (Fin n) := -gradient ρ x₀ with hν
    have hcont : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ ρ q.1 q.2 :=
      ((hρ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
    have hneg : fderiv ℝ ρ x₀ ν < 0 := by
      have h : fderiv ℝ ρ x₀ (gradient ρ x₀) = ‖gradient ρ x₀‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := gradient ρ x₀)
          (y := fderiv ℝ ρ x₀)).symm
      rw [hν, map_neg, h]
      have := norm_pos_iff.mpr (hgrad x₀ hx0)
      nlinarith
    have hev := (hcont.tendsto (x₀, ν)).eventually_lt_const hneg
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hD : 0 < ‖ν‖ + 2 := by positivity
    refine ⟨ν, min 1 (δ / (‖ν‖ + 2)), by positivity, fun z hz w t hzx hw ht htr => ?_⟩
    have hr1 : min 1 (δ / (‖ν‖ + 2)) ≤ 1 := min_le_left _ _
    have hr2 : min 1 (δ / (‖ν‖ + 2)) * (‖ν‖ + 2) ≤ δ := by
      calc _ ≤ δ / (‖ν‖ + 2) * (‖ν‖ + 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
        _ = δ := by field_simp
    set r := min 1 (δ / (‖ν‖ + 2)) with hr
    have hrpos : 0 < r := by positivity
    have hwn : ‖w‖ ≤ ‖ν‖ + 1 := by
      calc ‖w‖ = ‖(w - ν) + ν‖ := by congr 1; abel
        _ ≤ ‖w - ν‖ + ‖ν‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hder : ∀ s, HasDerivAt (fun s : ℝ => ρ (z + s • w)) (fderiv ℝ ρ (z + s • w) w) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => z + s • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add z
      exact ((hρ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => ρ (z + s • w))
      (fun s => fderiv ℝ ρ (z + s • w) w) ht
      (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
    have hcneg : fderiv ℝ ρ (z + c • w) w < 0 := by
      refine hball (z + c • w, w) ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      constructor
      · calc ‖z + c • w - x₀‖ = ‖(z - x₀) + c • w‖ := by congr 1; abel
          _ ≤ ‖z - x₀‖ + ‖c • w‖ := norm_add_le _ _
          _ = ‖z - x₀‖ + c * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hc.1.le]
          _ < r + r * (‖ν‖ + 1) := by
              have : c * ‖w‖ ≤ r * (‖ν‖ + 1) :=
                mul_le_mul (hc.2.le.trans htr.le) hwn (norm_nonneg _) hrpos.le
              linarith
          _ = r * (‖ν‖ + 2) := by ring
          _ ≤ δ := hr2
      · have : r * 1 ≤ r * (‖ν‖ + 2) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ν]) hrpos.le
        linarith
    rw [hslope] at hcneg
    have hzle : ρ z ≤ 0 := by rw [hcl] at hz; exact hz
    have h0 : ρ (z + t • w) - ρ (z + (0 : ℝ) • w) < 0 := by
      by_contra hcon
      exact absurd hcneg (not_lt.mpr (div_nonneg (not_lt.mp hcon) (by linarith)))
    rw [zero_smul, add_zero] at h0
    rw [hUρ]
    change ρ (z + t • w) < 0
    linarith

/-- The gradient of a squared norm of an affine function. -/
theorem boundary_hasGradientAt_norm_sq {n : ℕ} (c : ℝ) (d x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) => ‖c • z + d‖ ^ 2)
      ((2 * c) • (c • x + d)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => c • z + d)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    ((hasFDerivAt_id x).const_smul c).add_const d
  refine h1.norm_sq.congr_fderiv ?_
  ext v
  simp [mul_assoc]

/-- The squared norm of an affine function is of class `C¹`. -/
theorem boundary_contDiff_norm_sq {n : ℕ} (c : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 fun z : EuclideanSpace ℝ (Fin n) => ‖c • z + d‖ ^ 2 :=
  ((contDiff_id.const_smul c).add contDiff_const).norm_sq ℝ

/-- A viscosity inequality tested at strict maxima also holds at maxima that are not strict. -/
theorem boundary_subsolution_of_strict {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
      (∀ y ∈ K, y ≠ x → u y - φ y < u x - φ x) → P (gradient φ x))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hmax : ∀ y ∈ K, u y - φ y ≤ u x - φ x) : P (gradient φ x) := by
  have hq := boundary_hasGradientAt_norm_sq (1 : ℝ) (-x) x
  have hg : gradient (fun z => φ z + ‖(1 : ℝ) • z + -x‖ ^ 2) x = gradient φ x := by
    have h1 := ((hφ.differentiable one_ne_zero) x).hasGradientAt.hasFDerivAt.add hq.hasFDerivAt
    have h2 := (hasGradientAt_iff_hasFDerivAt.mpr
      (h1.congr_fderiv (map_add _ _ _).symm)).gradient
    refine h2.trans ?_
    simp
  rw [← hg]
  refine h (fun z => φ z + ‖(1 : ℝ) • z + -x‖ ^ 2)
    (hφ.add (boundary_contDiff_norm_sq 1 (-x))) fun y hy hyx => ?_
  have h1 := hmax y hy
  have h2 : 0 < ‖(1 : ℝ) • y + -x‖ ^ 2 := by
    have : (1 : ℝ) • y + -x ≠ 0 := by simpa [add_neg_eq_zero] using hyx
    positivity
  have h3 : ‖(1 : ℝ) • x + -x‖ ^ 2 = 0 := by simp
  simp only [h3]
  linarith

/-- A viscosity inequality tested at strict minima also holds at minima that are not strict. -/
theorem boundary_supersolution_of_strict {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
      (∀ y ∈ K, y ≠ x → u x - φ x < u y - φ y) → P (gradient φ x))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hmin : ∀ y ∈ K, u x - φ x ≤ u y - φ y) : P (gradient φ x) := by
  have hq := boundary_hasGradientAt_norm_sq (1 : ℝ) (-x) x
  have hg : gradient (fun z => φ z - ‖(1 : ℝ) • z + -x‖ ^ 2) x = gradient φ x := by
    have h1 := ((hφ.differentiable one_ne_zero) x).hasGradientAt.hasFDerivAt.sub hq.hasFDerivAt
    have h2 := (hasGradientAt_iff_hasFDerivAt.mpr
      (h1.congr_fderiv (map_sub _ _ _).symm)).gradient
    refine h2.trans ?_
    simp
  rw [← hg]
  refine h (fun z => φ z - ‖(1 : ℝ) • z + -x‖ ^ 2)
    (hφ.sub (boundary_contDiff_norm_sq 1 (-x))) fun y hy hyx => ?_
  have h1 := hmin y hy
  have h2 : 0 < ‖(1 : ℝ) • y + -x‖ ^ 2 := by
    have : (1 : ℝ) • y + -x ≠ 0 := by simpa [add_neg_eq_zero] using hyx
    positivity
  have h3 : ‖(1 : ℝ) • x + -x‖ ^ 2 = 0 := by simp
  simp only [h3]
  linarith

/-- **Soner's shifted doubling of variables at one maximum point.** Let `x₀` be a maximum point
of `u - v` over the compact set `K`, and let `α`, `β` be directions in which short displacements
of `x₀` stay in `K`. If `u` is tested as a subsolution at `x` and `v` as a supersolution at `y`
whenever `x`, `y` are close to `x₀` and `(x - y) / ε` is close to `α - β`, then
`u(x₀) ≤ v(x₀)`. -/
theorem boundary_le_of_shifted_doubling {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (K ×ˢ univ))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x ∈ K, ∀ p, R ≤ ‖p‖ → L * ‖p‖ ≤ H x p)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ K)
    (hmax : ∀ z ∈ K, u z - v z ≤ u x₀ - v x₀)
    {α β : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hα : ∀ t, 0 < t → t < r → x₀ + t • α ∈ K) (hβ : ∀ t, 0 < t → t < r → x₀ + t • β ∈ K)
    (hsub : ∀ x ∈ K, ∀ y ∈ K, ∀ t, 0 < t → t < r → ‖x - x₀‖ < r → ‖y - x₀‖ < r →
      ‖t⁻¹ • (x - y) - (α - β)‖ < r → ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
        (∀ z ∈ K, u z - φ z ≤ u x - φ x) → u x + H x (gradient φ x) ≤ 0)
    (hsuper : ∀ x ∈ K, ∀ y ∈ K, ∀ t, 0 < t → t < r → ‖x - x₀‖ < r → ‖y - x₀‖ < r →
      ‖t⁻¹ • (x - y) - (α - β)‖ < r → ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
        (∀ z ∈ K, v y - φ y ≤ v z - φ z) → 0 ≤ v y + H y (gradient φ y)) :
    u x₀ ≤ v x₀ := by
  by_contra hcon
  push Not at hcon
  set M := u x₀ - v x₀ with hM
  have hMpos : 0 < M := by rw [hM]; linarith
  set η := α - β with hη
  -- the penalty and the maximum points
  let pen : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun t x y =>
    ‖t⁻¹ • (x - y) - η‖ ^ 2 + ‖y - x₀‖ ^ 2
  have hex : ∀ t : ℝ, ∃ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      q ∈ K ×ˢ K ∧ ∀ q' ∈ K ×ˢ K, u q'.1 - v q'.2 - pen t q'.1 q'.2 ≤
        u q.1 - v q.2 - pen t q.1 q.2 := by
    intro t
    have hc : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        u q.1 - v q.2 - pen t q.1 q.2) (K ×ˢ K) := by
      refine ((hu.comp continuousOn_fst mapsTo_fst_prod).sub
        (hv.comp continuousOn_snd mapsTo_snd_prod)).sub ?_
      apply Continuous.continuousOn
      simp only [pen]
      fun_prop
    obtain ⟨q, hq, hqmax⟩ := (hK.prod hK).exists_isMaxOn ⟨(x₀, x₀), hx₀, hx₀⟩ hc
    exact ⟨q, hq, fun q' hq' => hqmax hq'⟩
  choose q hqK hqmax using hex
  let X := fun t => (q t).1
  let Y := fun t => (q t).2
  have hXK : ∀ t, X t ∈ K := fun t => (hqK t).1
  have hYK : ∀ t, Y t ∈ K := fun t => (hqK t).2
  have hpen0 : ∀ t, 0 ≤ pen t (X t) (Y t) := fun t => by simp only [pen]; positivity
  -- comparison with the points `x₀ + t α`, `x₀ + t β`
  let c : ℝ → ℝ := fun t => u (x₀ + t • α) - v (x₀ + t • β) - ‖t • β‖ ^ 2
  have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < r := by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht using ht
  have hline : ∀ w : EuclideanSpace ℝ (Fin n), (∀ t, 0 < t → t < r → x₀ + t • w ∈ K) →
      Tendsto (fun t : ℝ => x₀ + t • w) (𝓝[>] 0) (𝓝[K] x₀) := by
    intro w hw
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hIoo.mono fun t ht => hw t ht.1 ht.2⟩
    have : Continuous fun t : ℝ => x₀ + t • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hclim : Tendsto c (𝓝[>] 0) (𝓝 M) := by
    have h1 := (hu x₀ hx₀).tendsto.comp (hline α hα)
    have h2 := (hv x₀ hx₀).tendsto.comp (hline β hβ)
    have h3 : Tendsto (fun t : ℝ => ‖t • β‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => ‖t • β‖ ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (h1.sub h2).sub h3
  have hcle : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ≤ u (X t) - v (Y t) - pen t (X t) (Y t) := by
    filter_upwards [hIoo] with t ht
    have h := hqmax t (x₀ + t • α, x₀ + t • β) ⟨hα t ht.1 ht.2, hβ t ht.1 ht.2⟩
    have h1 : t⁻¹ • ((x₀ + t • α) - (x₀ + t • β)) - η = 0 := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul,
        sub_self]
    have h2 : pen t (x₀ + t • α) (x₀ + t • β) = ‖t • β‖ ^ 2 := by
      simp only [pen]; rw [h1]; simp
    simp only [h2] at h
    exact h
  -- bounds for `u` and `v`
  obtain ⟨Cu, hCu⟩ := hK.exists_bound_of_continuousOn hu
  obtain ⟨Cv, hCv⟩ := hK.exists_bound_of_continuousOn hv
  simp only [Real.norm_eq_abs] at hCu hCv
  have hCu0 : 0 ≤ Cu := (abs_nonneg _).trans (hCu x₀ hx₀)
  have hCv0 : 0 ≤ Cv := (abs_nonneg _).trans (hCv x₀ hx₀)
  -- the distance between the maximum points tends to zero
  have hXY : Tendsto (fun t => ‖X t - Y t‖) (𝓝[>] 0) (𝓝 0) := by
    have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖X t - Y t‖ ≤ t * (‖η‖ + (Cu + Cv + 1)) := by
      filter_upwards [hIoo, hcle, hclim.eventually_const_lt hMpos] with t ht h1 h2
      have h3 : ‖t⁻¹ • (X t - Y t) - η‖ ^ 2 ≤ Cu + Cv := by
        have h4 : pen t (X t) (Y t) ≤ Cu + Cv := by
          linarith [(abs_le.mp (hCu _ (hXK t))).2, (abs_le.mp (hCv _ (hYK t))).1]
        simp only [pen] at h4
        nlinarith [sq_nonneg ‖Y t - x₀‖]
      have h5 : ‖t⁻¹ • (X t - Y t) - η‖ ≤ Cu + Cv + 1 := by
        nlinarith [norm_nonneg (t⁻¹ • (X t - Y t) - η)]
      have h6 : ‖t⁻¹ • (X t - Y t)‖ ≤ ‖η‖ + (Cu + Cv + 1) := by
        have := norm_add_le (t⁻¹ • (X t - Y t) - η) η
        rw [sub_add_cancel] at this
        linarith
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, inv_mul_le_iff₀ ht.1] at h6
      exact h6
    have hz : Tendsto (fun t : ℝ => t * (‖η‖ + (Cu + Cv + 1))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t * (‖η‖ + (Cu + Cv + 1)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hb hz
  have huu := hK.uniformContinuousOn_of_continuous hu
  -- the penalty tends to zero
  have hpenlim : ∀ e > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), pen t (X t) (Y t) < e := by
    intro e he
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp huu (e / 2) (by linarith)
    filter_upwards [hcle, hclim.eventually_const_lt (show M - e / 2 < M by linarith),
      hXY.eventually_lt_const hδ] with t h1 h2 h3
    have h4 := hδu (X t) (hXK t) (Y t) (hYK t) (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at h4
    have h5 := hmax (Y t) (hYK t)
    linarith [(abs_lt.mp h4).2]
  have hYlim : ∀ e > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖Y t - x₀‖ < e ∧ ‖t⁻¹ • (X t - Y t) - η‖ < e := by
    intro e he
    filter_upwards [hpenlim (e ^ 2) (by positivity)] with t ht
    simp only [pen] at ht
    constructor
    · exact lt_of_pow_lt_pow_left₀ 2 he.le (by nlinarith [sq_nonneg ‖t⁻¹ • (X t - Y t) - η‖])
    · exact lt_of_pow_lt_pow_left₀ 2 he.le (by nlinarith [sq_nonneg ‖Y t - x₀‖])
  -- the momentum bound and the modulus of `H`
  obtain ⟨R₁, hR₁⟩ := hH_sup 1
  set R := max R₁ Cu with hR
  have hHc : UniformContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (K ×ˢ Metric.closedBall 0 (R + 1)) :=
    (hK.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
      (hH.mono (prod_mono_right (subset_univ _)))
  obtain ⟨δ, hδ, hδH⟩ := Metric.uniformContinuousOn_iff.mp hHc (M / 2) (by linarith)
  obtain ⟨t, ht, hct, hcM, hXYt, hYt⟩ := (hIoo.and (hcle.and
    ((hclim.eventually_const_lt (show M / 2 < M by linarith)).and
      ((hXY.eventually_lt_const (show 0 < min (r / 2) δ by positivity)).and
        (hYlim (min (min (r / 2) (δ / 2)) (1 / 2)) (by positivity)))))).exists
  have hYr : ‖Y t - x₀‖ < r / 2 :=
    hYt.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hYδ : ‖Y t - x₀‖ < δ / 2 :=
    hYt.1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hY1 : ‖Y t - x₀‖ < 1 / 2 := hYt.1.trans_le (min_le_right _ _)
  have hηr : ‖t⁻¹ • (X t - Y t) - η‖ < r := by
    linarith [hYt.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
  have hXr : ‖X t - x₀‖ < r := by
    have h1 := norm_add_le (X t - Y t) (Y t - x₀)
    rw [sub_add_sub_cancel] at h1
    linarith [hXYt.trans_le (min_le_left _ _)]
  -- test functions
  set p : EuclideanSpace ℝ (Fin n) := (2 * t⁻¹) • (t⁻¹ • (X t - Y t) - η) with hp
  have hφg := boundary_hasGradientAt_norm_sq t⁻¹ (-(t⁻¹ • Y t) - η) (X t)
  have e1 : ∀ x, t⁻¹ • x + (-(t⁻¹ • Y t) - η) = t⁻¹ • (x - Y t) - η := fun x => by
    rw [smul_sub]; abel
  simp only [e1] at hφg
  have hψg₁ := boundary_hasGradientAt_norm_sq (-t⁻¹) (t⁻¹ • X t - η) (Y t)
  have e2 : ∀ y, (-t⁻¹) • y + (t⁻¹ • X t - η) = t⁻¹ • (X t - y) - η := fun y => by
    rw [smul_sub, neg_smul]; abel
  simp only [e2] at hψg₁
  have hψg₂ := boundary_hasGradientAt_norm_sq (1 : ℝ) (-x₀) (Y t)
  simp only [one_smul, ← sub_eq_add_neg, mul_one] at hψg₂
  have hψg : HasGradientAt (fun y => -(‖t⁻¹ • (X t - y) - η‖ ^ 2 + ‖y - x₀‖ ^ 2))
      (p - (2 : ℝ) • (Y t - x₀)) (Y t) := by
    have h1 := (hψg₁.hasFDerivAt.add hψg₂.hasFDerivAt).neg
    refine hasGradientAt_iff_hasFDerivAt.mpr (h1.congr_fderiv ?_)
    rw [← map_add, ← map_neg]
    congr 1
    rw [hp]
    module
  have hS := hsub (X t) (hXK t) (Y t) (hYK t) t ht.1 ht.2 hXr (by linarith) hηr
    (fun x => ‖t⁻¹ • (x - Y t) - η‖ ^ 2)
    ((((contDiff_id.sub contDiff_const).const_smul t⁻¹).sub contDiff_const).norm_sq ℝ)
    (fun z hz => by
      have h := hqmax t (z, Y t) ⟨hz, hYK t⟩
      simp only [pen] at h
      change u z - _ ≤ u (q t).1 - ‖t⁻¹ • ((q t).1 - (q t).2) - η‖ ^ 2
      linarith)
  have hT := hsuper (X t) (hXK t) (Y t) (hYK t) t ht.1 ht.2 hXr (by linarith) hηr
    (fun y => -(‖t⁻¹ • (X t - y) - η‖ ^ 2 + ‖y - x₀‖ ^ 2))
    ((((((contDiff_const.sub contDiff_id).const_smul t⁻¹).sub contDiff_const).norm_sq ℝ).add
      ((contDiff_id.sub contDiff_const).norm_sq ℝ)).neg) (fun z hz => by
      have h := hqmax t (X t, z) ⟨hXK t, hz⟩
      simp only [pen] at h
      change v (q t).2 - -(‖t⁻¹ • ((q t).1 - (q t).2) - η‖ ^ 2 + ‖(q t).2 - x₀‖ ^ 2) ≤ _
      change u (q t).1 - _ - _ ≤ _ at h
      linarith)
  rw [hφg.gradient] at hS
  rw [hψg.gradient] at hT
  change u (X t) + H (X t) p ≤ 0 at hS
  -- the gradients are bounded
  have hpR : ‖p‖ ≤ R := by
    by_contra hcon'
    push Not at hcon'
    have h1 := hR₁ (X t) (hXK t) p ((le_max_left _ _).trans hcon'.le)
    linarith [(abs_le.mp (hCu _ (hXK t))).1, le_max_right R₁ Cu]
  have h2Y : ‖(2 : ℝ) • (Y t - x₀)‖ = 2 * ‖Y t - x₀‖ := by
    rw [norm_smul]; norm_num
  have hqR : ‖p - (2 : ℝ) • (Y t - x₀)‖ ≤ R + 1 := by
    have := norm_sub_le p ((2 : ℝ) • (Y t - x₀))
    linarith
  have hclose := hδH (Y t, p - (2 : ℝ) • (Y t - x₀)) ⟨hYK t, by simpa using hqR⟩
    (X t, p) ⟨hXK t, by simpa using hpR.trans (by linarith)⟩ (by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      constructor
      · rw [norm_sub_rev]; exact hXYt.trans_le (min_le_right _ _)
      · rw [sub_sub_cancel_left, norm_neg, h2Y]; linarith)
  rw [Real.dist_eq] at hclose
  have := (abs_lt.mp hclose).2
  simp only at this
  linarith [hpen0 t]

/-- **Comparison for the state-constraint problem.** A continuous subsolution of
`u + H(x, Du) = 0` in `U` lies below every continuous supersolution on `closure U`. -/
theorem stateConstraint_comparison {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure U)) (hv : ContinuousOn v (closure U))
    (hsub : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ U,
      (∀ y ∈ closure U, y ≠ x → u y - φ y < u x - φ x) → u x + H x (gradient φ x) ≤ 0)
    (hsuper : IsBoundaryViscositySupersolution U (fun x z p => z + H x p)
      (fun x z p => z + H x p) v) :
    ∀ x ∈ closure U, u x ≤ v x := by
  intro x hx
  have hK := boundaryDomain_isCompact_closure hU_bdd
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ (hu.sub hv)
  replace hmax : ∀ z ∈ closure U, u z - v z ≤ u x₀ - v x₀ := fun z hz => hmax hz
  suffices h : u x₀ ≤ v x₀ by linarith [hmax x hx]
  obtain ⟨ν, r, hr, hcone⟩ := boundaryDomain_inward_cone hρ hUρ hρ_grad hx₀
  refine boundary_le_of_shifted_doubling hK hu hv hH hH_sup hx₀ hmax (α := ν) (β := 0) hr
    (fun t ht htr => subset_closure (hcone x₀ hx₀ ν t (by simpa) (by simpa) ht htr))
    (fun t _ _ => by simpa using hx₀) ?_ ?_
  · intro x hx y hy t ht htr _ hyr hηr φ hφ hφmax
    have hxU : x ∈ U := by
      have h := hcone y hy (t⁻¹ • (x - y)) t hyr (by simpa using hηr) ht htr
      rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] at h
    exact boundary_subsolution_of_strict (P := fun p => u x + H x p ≤ 0)
      (fun φ hφ h => hsub φ hφ x hxU h) hφ hφmax
  · intro x _ y hy t _ _ _ _ _ φ hφ hφmin
    refine boundary_supersolution_of_strict (P := fun p => 0 ≤ v y + H y p)
      (fun φ hφ h => ?_) hφ hφmin
    obtain ⟨h1, h2⟩ := hsuper φ hφ y hy h
    by_cases hyU : y ∈ U
    · exact h1 hyU
    · have := h2 ⟨hy, fun hc => hyU (interior_subset hc)⟩
      rwa [max_self] at this

/-- **Comparison for the Dirichlet problem.** A continuous subsolution of `u + H(x, Du) = 0`,
`u = g` on `∂U`, in the generalized sense of Definition E.1, lies below every continuous
supersolution of the same problem. -/
theorem dirichlet_comparison {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier U))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure U)) (hv : ContinuousOn v (closure U))
    (hsub : IsBoundaryViscositySubsolution U (fun x z p => z + H x p) (fun x z _ => z - g x) u)
    (hsuper : IsBoundaryViscositySupersolution U (fun x z p => z + H x p)
      (fun x z _ => z - g x) v) :
    ∀ x ∈ closure U, u x ≤ v x := by
  intro x hx
  have hopen : IsOpen U := boundaryDomain_isOpen hρ.continuous hUρ
  have hK := boundaryDomain_isCompact_closure hU_bdd
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ (hu.sub hv)
  replace hmax : ∀ z ∈ closure U, u z - v z ≤ u x₀ - v x₀ := fun z hz => hmax hz
  suffices h : u x₀ ≤ v x₀ by linarith [hmax x hx]
  by_contra hcon
  push Not at hcon
  have hfr : frontier U ⊆ closure U := frontier_subset_closure
  have hfrU : ∀ z ∈ closure U, z ∉ U → z ∈ frontier U := fun z hz hzU =>
    ⟨hz, fun hc => hzU (interior_subset hc)⟩
  -- the interior tests
  have hsubU : ∀ z ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
      (∀ y ∈ closure U, u y - φ y ≤ u z - φ z) → u z + H z (gradient φ z) ≤ 0 :=
    fun z hz φ hφ h => boundary_subsolution_of_strict (P := fun p => u z + H z p ≤ 0)
      (fun φ hφ h => (hsub φ hφ z (subset_closure hz) h).1 hz) hφ h
  have hsuperU : ∀ z ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
      (∀ y ∈ closure U, v z - φ z ≤ v y - φ y) → 0 ≤ v z + H z (gradient φ z) :=
    fun z hz φ hφ h => boundary_supersolution_of_strict (P := fun p => 0 ≤ v z + H z p)
      (fun φ hφ h => (hsuper φ hφ z (subset_closure hz) h).1 hz) hφ h
  obtain ⟨ν, r, hr, hcone⟩ := boundaryDomain_inward_cone hρ hUρ hρ_grad hx₀
  have hinw : ∀ t, 0 < t → t < r → x₀ + t • ν ∈ closure U := fun t ht htr =>
    subset_closure (hcone x₀ hx₀ ν t (by simpa) (by simpa) ht htr)
  -- either the supersolution or the subsolution inequality holds up to the boundary near `x₀`
  have hcases : (∃ δ > 0, ∀ z ∈ frontier U, ‖z - x₀‖ < δ → v z < g z) ∨
      (∃ δ > 0, ∀ z ∈ frontier U, ‖z - x₀‖ < δ → g z < u z) := by
    by_cases hxU : x₀ ∈ U
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hxU
      refine Or.inl ⟨δ, hδ, fun z hz hzx => ?_⟩
      have hzU : z ∈ U := hball (by rwa [Metric.mem_ball, dist_eq_norm])
      rw [hopen.frontier_eq] at hz
      exact absurd hzU hz.2
    · have hx₀f := hfrU x₀ hx₀ hxU
      rcases lt_or_ge (v x₀) (g x₀) with h | h
      · left
        have hev := ((hv.mono hfr) x₀ hx₀f).tendsto.eventually_lt ((hg x₀ hx₀f).tendsto) h
        obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.mp hev
        exact ⟨δ, hδ, fun z hz hzx => hb ⟨by rwa [Metric.mem_ball, dist_eq_norm], hz⟩⟩
      · right
        have hev := ((hg x₀ hx₀f).tendsto).eventually_lt ((hu.mono hfr) x₀ hx₀f).tendsto
          (h.trans_lt hcon)
        obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.mp hev
        exact ⟨δ, hδ, fun z hz hzx => hb ⟨by rwa [Metric.mem_ball, dist_eq_norm], hz⟩⟩
  rcases hcases with ⟨δ, hδ, hlt⟩ | ⟨δ, hδ, hlt⟩
  · refine absurd (boundary_le_of_shifted_doubling hK hu hv hH hH_sup hx₀ hmax (α := ν) (β := 0)
      (r := min r δ) (by positivity)
      (fun t ht htr => hinw t ht (htr.trans_le (min_le_left _ _)))
      (fun t _ _ => by simpa using hx₀) ?_ ?_) (not_le.mpr hcon)
    · intro x hx y hy t ht htr _ hyr hηr φ hφ hφmax
      have hxU : x ∈ U := by
        have h := hcone y hy (t⁻¹ • (x - y)) t (hyr.trans_le (min_le_left _ _))
          (by simpa using hηr.trans_le (min_le_left _ _)) ht (htr.trans_le (min_le_left _ _))
        rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] at h
      exact hsubU x hxU φ hφ hφmax
    · intro x _ y hy t _ _ _ hyr _ φ hφ hφmin
      by_cases hyU : y ∈ U
      · exact hsuperU y hyU φ hφ hφmin
      · refine boundary_supersolution_of_strict (P := fun p => 0 ≤ v y + H y p)
          (fun φ hφ h => ?_) hφ hφmin
        have hyf := hfrU y hy hyU
        have h2 := (hsuper φ hφ y hy h).2 hyf
        have h3 := hlt y hyf (hyr.trans_le (min_le_right _ _))
        rcases le_max_iff.mp h2 with h4 | h4
        · exact h4
        · linarith
  · refine absurd (boundary_le_of_shifted_doubling hK hu hv hH hH_sup hx₀ hmax (α := 0) (β := ν)
      (r := min r δ) (by positivity) (fun t _ _ => by simpa using hx₀)
      (fun t ht htr => hinw t ht (htr.trans_le (min_le_left _ _))) ?_ ?_) (not_le.mpr hcon)
    · intro x hx y _ t _ _ hxr _ _ φ hφ hφmax
      by_cases hxU : x ∈ U
      · exact hsubU x hxU φ hφ hφmax
      · refine boundary_subsolution_of_strict (P := fun p => u x + H x p ≤ 0)
          (fun φ hφ h => ?_) hφ hφmax
        have hxf := hfrU x hx hxU
        have h2 := (hsub φ hφ x hx h).2 hxf
        have h3 := hlt x hxf (hxr.trans_le (min_le_right _ _))
        rcases min_le_iff.mp h2 with h4 | h4
        · exact h4
        · linarith
    · intro x hx y _ t ht htr hxr _ hηr φ hφ hφmin
      have hyU : y ∈ U := by
        have h := hcone x hx (t⁻¹ • (y - x)) t (hxr.trans_le (min_le_left _ _)) (by
          have h1 : t⁻¹ • (y - x) - ν = -(t⁻¹ • (x - y) - (0 - ν)) := by
            rw [← neg_sub x y, smul_neg]; abel
          rw [h1, norm_neg]
          exact hηr.trans_le (min_le_left _ _)) ht (htr.trans_le (min_le_left _ _))
        rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] at h
      exact hsuperU y hyU φ hφ hφmin

end PDEBase.HamiltonJacobi

end
