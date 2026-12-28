/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Partials

/-!
# Section 6.3: the square family

The computations in the proof of Proposition 6.3 of `main_lipschitz_final.tex`.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory

theorem differentiable_squareFamily (a : ℝ) : Differentiable ℝ (squareFamily a) := by
  unfold squareFamily; fun_prop

theorem dx_squareFamily (a : ℝ) :
    dx (squareFamily a) = fun p => p.2 + a * π * cos (π * p.1) * sin (π * p.2) := by
  funext p
  refine dx_eq ((differentiable_squareFamily a) p) ?_
  have h := ((hasDerivAt_id p.1).mul_const p.2).add
    ((((hasDerivAt_id p.1).const_mul π).sin.const_mul a).mul_const (sin (π * p.2)))
  exact h.congr_deriv (by simp only [id]; ring)

theorem dy_squareFamily (a : ℝ) :
    dy (squareFamily a) = fun p => p.1 + a * π * sin (π * p.1) * cos (π * p.2) := by
  funext p
  refine dy_eq ((differentiable_squareFamily a) p) ?_
  have h := ((hasDerivAt_id p.2).const_mul p.1).add
    (((hasDerivAt_id p.2).const_mul π).sin.const_mul (a * sin (π * p.1)))
  exact h.congr_deriv (by simp only [id]; ring)

/-- Proof of Proposition 6.3, line 2440: `TD²ψ_a = (2 + 2aπ² cos(πx) cos(πy), 0)`. -/
theorem TD2_squareFamily (a : ℝ) (p : ℝ × ℝ) :
    TD2 (squareFamily a) p = (2 + 2 * a * π ^ 2 * cos (π * p.1) * cos (π * p.2), 0) := by
  have hxy : dx (dy (squareFamily a)) p = 1 + a * π ^ 2 * cos (π * p.1) * cos (π * p.2) := by
    rw [dy_squareFamily]
    refine dx_eq (by fun_prop) ?_
    have h := (hasDerivAt_id p.1).add
      ((((hasDerivAt_id p.1).const_mul π).sin.const_mul (a * π)).mul_const (cos (π * p.2)))
    exact h.congr_deriv (by simp only [id]; ring)
  have hxx : dx (dx (squareFamily a)) p = -(a * π ^ 2 * sin (π * p.1) * sin (π * p.2)) := by
    rw [dx_squareFamily]
    refine dx_eq (by fun_prop) ?_
    have h := (hasDerivAt_const p.1 p.2).add
      ((((hasDerivAt_id p.1).const_mul π).cos.const_mul (a * π)).mul_const (sin (π * p.2)))
    exact h.congr_deriv (by simp only [id]; ring)
  have hyy : dy (dy (squareFamily a)) p = -(a * π ^ 2 * sin (π * p.1) * sin (π * p.2)) := by
    rw [dy_squareFamily]
    refine dy_eq (by fun_prop) ?_
    have h := (hasDerivAt_const p.2 p.1).add
      (((hasDerivAt_id p.2).const_mul π).cos.const_mul (a * π * sin (π * p.1)))
    exact h.congr_deriv (by simp only [id]; ring)
  simp only [TD2, hxy, hxx, hyy, sub_self, Prod.mk.injEq, and_true]; ring

/-- Proof of Proposition 6.3, line 2444: the first component of `TD²ψ_a` is positive in the open
square for `0 ≤ a ≤ π⁻²`. -/
theorem TD2_squareFamily_fst_pos {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (π ^ 2)⁻¹) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) : 0 < (TD2 (squareFamily a) p).1 := by
  rw [TD2_squareFamily]
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hp
  have hcx : |cos (π * p.1)| < 1 := by
    rw [abs_lt]; constructor
    · rw [← cos_pi]; apply cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl
      nlinarith [pi_pos]
    · rw [← cos_zero]; apply cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [pi_pos])
      positivity
  have hcy : |cos (π * p.2)| ≤ 1 := abs_cos_le_one _
  have hprod : |cos (π * p.1) * cos (π * p.2)| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (cos (π * p.1)), abs_nonneg (cos (π * p.2))]
  have hapi : a * π ^ 2 ≤ 1 := by
    have : 0 < π ^ 2 := by positivity
    calc a * π ^ 2 ≤ (π ^ 2)⁻¹ * π ^ 2 := by gcongr
      _ = 1 := inv_mul_cancel₀ this.ne'
  have hlow := neg_abs_le (cos (π * p.1) * cos (π * p.2))
  have hk : 0 ≤ a * π ^ 2 := by positivity
  change 0 < 2 + 2 * a * π ^ 2 * cos (π * p.1) * cos (π * p.2)
  have h1 := mul_le_mul_of_nonneg_left hlow hk
  have h2 := mul_le_of_le_one_left (abs_nonneg (cos (π * p.1) * cos (π * p.2))) hapi
  have e : 2 + 2 * a * π ^ 2 * cos (π * p.1) * cos (π * p.2) =
      2 + 2 * ((a * π ^ 2) * (cos (π * p.1) * cos (π * p.2))) := by ring
  rw [e]; linarith

theorem intensity_squareFamily_eq {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (π ^ 2)⁻¹) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    intensity (squareFamily a) p = 2 / π * (1 + a * π ^ 2 * cos (π * p.1) * cos (π * p.2)) := by
  have hpos := TD2_squareFamily_fst_pos ha₀ ha₁ hp
  rw [TD2_squareFamily] at hpos
  simp only [intensity, euclNorm, TD2_squareFamily]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hpos.le]
  ring

/-- Proposition 6.3, line 2455: `J[ψ_a] = 2/π` for `0 ≤ a ≤ π⁻²`. -/
theorem denseEnergy_squareFamily {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (π ^ 2)⁻¹) :
    denseEnergy unitSquare (squareFamily a) = 2 / π := by
  have hms : MeasurableSet unitSquare := measurableSet_Ioo.prod measurableSet_Ioo
  rw [denseEnergy, setIntegral_congr_fun hms (fun p hp => intensity_squareFamily_eq ha₀ ha₁ hp)]
  have hsplit : (fun p : ℝ × ℝ => 2 / π * (1 + a * π ^ 2 * cos (π * p.1) * cos (π * p.2))) =
      fun p => 2 / π + (2 / π * (a * π ^ 2)) * (cos (π * p.1) * cos (π * p.2)) := by
    funext p; ring
  rw [hsplit, unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hfin : IsFiniteMeasure ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by infer_instance
  have hint1 : Integrable (fun p : ℝ × ℝ => cos (π * p.1) * cos (π * p.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_cos_le_one (π * p.1), abs_cos_le_one (π * p.2), abs_nonneg (cos (π * p.1)),
      abs_nonneg (cos (π * p.2))]
  rw [integral_add (integrable_const _) (hint1.const_mul _), integral_const_mul,
    integral_prod_mul (f := fun x => cos (π * x)) (g := fun y => cos (π * y))]
  have hcos : ∫ x in Set.Ioo (0 : ℝ) 1, cos (π * x) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left (fun x => cos x) pi_ne_zero]
    simp
  rw [hcos]
  simp [Measure.real]
  rw [← Set.univ_prod_univ, Measure.prod_prod]; simp

/-- A continuous function bounded by `g x₀` on `S`, with `x₀ ∈ closure S`, has supremum `g x₀`
on `S`. -/
theorem isLUB_image_of_mem_closure {S : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ closure S) (hle : ∀ p ∈ S, g p ≤ g x₀) :
    IsLUB (g '' S) (g x₀) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hle p hp
  · have hS : S ⊆ {p | g p ≤ b} := fun p hp => hb ⟨p, hp, rfl⟩
    exact closure_minimal hS (isClosed_le hg continuous_const) hx₀

/-- Proposition 6.3, line 2461: `𝒞_a = (2/π)(1 + aπ² cos(πx) cos(πy))` on the square, and its
supremum there is `(2/π)(1 + aπ²)`. -/
theorem intensity_squareFamily {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (π ^ 2)⁻¹) :
    (∀ p ∈ unitSquare,
      intensity (squareFamily a) p = 2 / π * (1 + a * π ^ 2 * cos (π * p.1) * cos (π * p.2))) ∧
    IsLUB (intensity (squareFamily a) '' unitSquare) (2 / π * (1 + a * π ^ 2)) := by
  refine ⟨fun p hp => intensity_squareFamily_eq ha₀ ha₁ hp, ?_⟩
  set g : ℝ × ℝ → ℝ := fun p => 2 / π * (1 + a * π ^ 2 * cos (π * p.1) * cos (π * p.2))
  have himg : intensity (squareFamily a) '' unitSquare = g '' unitSquare :=
    Set.image_congr fun p hp => intensity_squareFamily_eq ha₀ ha₁ hp
  have hg0 : g (0, 0) = 2 / π * (1 + a * π ^ 2) := by simp [g]
  rw [himg, ← hg0]
  refine isLUB_image_of_mem_closure (by fun_prop) ?_ (fun p _ => ?_)
  · rw [unitSquare, closure_prod_eq, closure_Ioo zero_ne_one]
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  · simp only [g]
    have hc : cos (π * p.1) * cos (π * p.2) ≤ 1 := by
      have := abs_le.mp (show |cos (π * p.1) * cos (π * p.2)| ≤ 1 by
        rw [abs_mul]; nlinarith [abs_cos_le_one (π * p.1), abs_cos_le_one (π * p.2),
          abs_nonneg (cos (π * p.1)), abs_nonneg (cos (π * p.2))])
      exact this.2
    have hk : 0 ≤ a * π ^ 2 := by positivity
    have h2 : 0 < 2 / π := by positivity
    simp only [mul_zero, cos_zero, mul_one]
    have := mul_le_mul_of_nonneg_left hc hk
    apply mul_le_mul_of_nonneg_left _ h2.le
    linarith

/-- Proposition 6.3, last assertion: distinct `a` give distinct stream functions and distinct
local collision intensities on the square. -/
theorem squareFamily_injective {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (π ^ 2)⁻¹) (hb₀ : 0 ≤ b)
    (hb₁ : b ≤ (π ^ 2)⁻¹) (hab : a ≠ b) :
    (∃ p ∈ unitSquare, squareFamily a p ≠ squareFamily b p) ∧
    ∃ p ∈ unitSquare, intensity (squareFamily a) p ≠ intensity (squareFamily b) p := by
  have hmem : ((1 / 3 : ℝ), (1 / 3 : ℝ)) ∈ unitSquare := by
    constructor <;> constructor <;> norm_num
  refine ⟨⟨_, hmem, fun h => hab ?_⟩, ⟨_, hmem, fun h => hab ?_⟩⟩
  · simp only [squareFamily] at h
    have hs : sin (π * (1 / 3)) ≠ 0 := by
      rw [show π * (1 / 3) = π / 3 by ring, sin_pi_div_three]; positivity
    have := mul_right_cancel₀ hs (mul_right_cancel₀ hs (add_left_cancel h))
    exact this
  · rw [intensity_squareFamily_eq ha₀ ha₁ hmem, intensity_squareFamily_eq hb₀ hb₁ hmem] at h
    rw [show π * (1 / 3 : ℝ) = π / 3 by ring, cos_pi_div_three] at h
    have hπ : 0 < π := pi_pos
    have : a * π ^ 2 = b * π ^ 2 := by
      have h2 : (2 / π) ≠ 0 := by positivity
      have := mul_left_cancel₀ h2 h
      linarith
    exact mul_right_cancel₀ (by positivity) this

end CrowdCollision
