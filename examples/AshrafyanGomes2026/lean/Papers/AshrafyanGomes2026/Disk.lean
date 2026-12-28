/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Square

/-!
# Section 6.4: the saddle flow on a disk

The computations of Section 6.4 of `main_lipschitz_final.tex`.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory

/-- Line 2530: along the circle of radius `R`, the tangential derivative (per unit arclength) of
the trace `κxy` is `j = κR cos(2θ)`. -/
theorem hasDerivAt_saddle_trace (κ R θ : ℝ) :
    HasDerivAt (fun θ => κ * (R * cos θ) * (R * sin θ)) (R * (κ * R * cos (2 * θ))) θ := by
  have h := (((hasDerivAt_cos θ).const_mul R).const_mul κ).mul ((hasDerivAt_sin θ).const_mul R)
  exact h.congr_deriv (by rw [cos_two_mul']; ring)

theorem differentiable_diskFamily (κ R t : ℝ) : Differentiable ℝ (diskFamily κ R t) := by
  unfold diskFamily; fun_prop

theorem dx_diskFamily (κ R t : ℝ) :
    dx (diskFamily κ R t) = fun p => κ * p.2 + t * (R ^ 2 * p.2 - 3 * p.1 ^ 2 * p.2 - p.2 ^ 3) := by
  funext p
  refine dx_eq ((differentiable_diskFamily κ R t) p) ?_
  have e : (fun s => diskFamily κ R t (s, p.2)) =
      fun s => κ * s * p.2 + t * (R ^ 2 * s * p.2 - s ^ 3 * p.2 - s * p.2 ^ 3) := by
    funext s; simp only [diskFamily]; ring
  rw [e]
  have i := hasDerivAt_id p.1
  have h := ((i.const_mul κ).mul_const p.2).add
    (((((i.const_mul (R ^ 2)).mul_const p.2).sub ((hasDerivAt_pow 3 p.1).mul_const p.2)).sub
      (i.mul_const (p.2 ^ 3))).const_mul t)
  exact h.congr_deriv (by
    first
      | (simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      | ring
      | (norm_num; ring)
      | norm_num)

theorem dy_diskFamily (κ R t : ℝ) :
    dy (diskFamily κ R t) = fun p => κ * p.1 + t * (R ^ 2 * p.1 - p.1 ^ 3 - 3 * p.1 * p.2 ^ 2) := by
  funext p
  refine dy_eq ((differentiable_diskFamily κ R t) p) ?_
  have e : (fun s => diskFamily κ R t (p.1, s)) =
      fun s => κ * p.1 * s + t * (R ^ 2 * p.1 * s - p.1 ^ 3 * s - p.1 * s ^ 3) := by
    funext s; simp only [diskFamily]; ring
  rw [e]
  have j := hasDerivAt_id p.2
  have h := (j.const_mul (κ * p.1)).add
    ((((j.const_mul (R ^ 2 * p.1)).sub (j.const_mul (p.1 ^ 3))).sub
      ((hasDerivAt_pow 3 p.2).const_mul p.1)).const_mul t)
  exact h.congr_deriv (by
    first
      | (simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      | ring
      | (norm_num; ring)
      | norm_num)

/-- Line 2551: `TD²ψ_t = (2κ + 2t(R² - 3x² - 3y²), 0)`. -/
theorem TD2_diskFamily (κ R t : ℝ) (p : ℝ × ℝ) :
    TD2 (diskFamily κ R t) p = (2 * κ + 2 * t * (R ^ 2 - 3 * p.1 ^ 2 - 3 * p.2 ^ 2), 0) := by
  have hxy : dx (dy (diskFamily κ R t)) p = κ + t * (R ^ 2 - 3 * p.1 ^ 2 - 3 * p.2 ^ 2) := by
    rw [dy_diskFamily]
    refine dx_eq (by fun_prop) ?_
    have i := hasDerivAt_id p.1
    have h := (i.const_mul κ).add
      ((((i.const_mul (R ^ 2)).sub (hasDerivAt_pow 3 p.1)).sub
        ((i.const_mul 3).mul_const (p.2 ^ 2))).const_mul t)
    exact h.congr_deriv (by
      first
        | (simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
        | ring
        | (norm_num; ring)
        | norm_num)
  have hxx : dx (dx (diskFamily κ R t)) p = -(6 * t * p.1 * p.2) := by
    rw [dx_diskFamily]
    refine dx_eq (by fun_prop) ?_
    have h := (hasDerivAt_const p.1 (κ * p.2)).add
      ((((hasDerivAt_const p.1 (R ^ 2 * p.2)).sub
        (((hasDerivAt_pow 2 p.1).const_mul 3).mul_const p.2)).sub
        (hasDerivAt_const p.1 (p.2 ^ 3))).const_mul t)
    exact h.congr_deriv (by
      first
        | (simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
        | ring
        | (norm_num; ring)
        | norm_num)
  have hyy : dy (dy (diskFamily κ R t)) p = -(6 * t * p.1 * p.2) := by
    rw [dy_diskFamily]
    refine dy_eq (by fun_prop) ?_
    have h := (hasDerivAt_const p.2 (κ * p.1)).add
      ((((hasDerivAt_const p.2 (R ^ 2 * p.1)).sub (hasDerivAt_const p.2 (p.1 ^ 3))).sub
        ((hasDerivAt_pow 2 p.2).const_mul (3 * p.1))).const_mul t)
    exact h.congr_deriv (by
      first
        | (simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
        | ring
        | (norm_num; ring)
        | norm_num)
  simp only [TD2, hxy, hxx, hyy, sub_self, Prod.mk.injEq, and_true]; ring

theorem intensity_diskFamily (κ R t : ℝ) (p : ℝ × ℝ) :
    intensity (diskFamily κ R t) p = 2 / π * |κ + t * R ^ 2 - 3 * t * (p.1 ^ 2 + p.2 ^ 2)| := by
  simp only [intensity, euclNorm, TD2_diskFamily]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs,
    show 2 * κ + 2 * t * (R ^ 2 - 3 * p.1 ^ 2 - 3 * p.2 ^ 2) =
      2 * (κ + t * R ^ 2 - 3 * t * (p.1 ^ 2 + p.2 ^ 2)) by ring, abs_mul]
  norm_num; ring

theorem isOpen_disk (R : ℝ) : IsOpen (disk R) :=
  isOpen_lt (by fun_prop) continuous_const

/-- Polar integration of a radial integrand over the disk. -/
theorem integral_disk_radial {R : ℝ} (hR : 0 < R) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ p in disk R, F (p.1 ^ 2 + p.2 ^ 2) = 2 * π * ∫ r in (0 : ℝ)..R, r * F (r ^ 2) := by
  rw [← integral_indicator (isOpen_disk R).measurableSet,
    ← integral_comp_polarCoord_symm]
  have hcongr : Set.EqOn
      (fun q : ℝ × ℝ => q.1 • (disk R).indicator (fun p => F (p.1 ^ 2 + p.2 ^ 2))
        (polarCoord.symm q))
      (fun q => (Set.Iio R).indicator (fun r => r * F (r ^ 2)) q.1 * (fun _ => (1 : ℝ)) q.2)
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    simp only [Set.mem_Ioi] at hr
    have hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      have := sin_sq_add_cos_sq θ; nlinarith
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    by_cases hrR : r < R
    · have hmem : (r * cos θ, r * sin θ) ∈ disk R := by
        show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 < R ^ 2
        rw [hsq]; nlinarith
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show r ∈ Set.Iio R from hrR), hsq]
    · have hmem : (r * cos θ, r * sin θ) ∉ disk R := by
        show ¬ (r * cos θ) ^ 2 + (r * sin θ) ^ 2 < R ^ 2
        rw [hsq]; push_neg at hrR ⊢; nlinarith
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show r ∉ Set.Iio R from hrR)]
      simp
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod, setIntegral_prod_mul ((Set.Iio R).indicator fun r => r * F (r ^ 2))
      (fun _ : ℝ => (1 : ℝ))]
  simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
    Real.volume_Ioo, smul_eq_mul, mul_one]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  simp [Measure.real]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Line 2560: `J[ψ_t] = 4 ∫₀^R |κ + tR² - 3tr²| r dr`. -/
theorem denseEnergy_diskFamily (κ t : ℝ) {R : ℝ} (hR : 0 < R) :
    denseEnergy (disk R) (diskFamily κ R t) =
      4 * ∫ r in (0 : ℝ)..R, |κ + t * R ^ 2 - 3 * t * r ^ 2| * r := by
  rw [denseEnergy]
  simp_rw [intensity_diskFamily]
  rw [integral_disk_radial hR (fun u => 2 / π * |κ + t * R ^ 2 - 3 * t * u|) (by fun_prop)]
  rw [show (fun r => r * (2 / π * |κ + t * R ^ 2 - 3 * t * r ^ 2|)) =
      fun r => (2 / π) * (|κ + t * R ^ 2 - 3 * t * r ^ 2| * r) by funext r; ring,
    intervalIntegral.integral_const_mul]
  first | (field_simp; ring) | field_simp

/-- Line 2565: `J[ψ₀] = 2κR²`. -/
theorem denseEnergy_diskFamily_zero {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    denseEnergy (disk R) (diskFamily κ R 0) = 2 * κ * R ^ 2 := by
  rw [denseEnergy_diskFamily κ 0 hR]
  simp only [zero_mul, mul_zero, add_zero, sub_zero, abs_of_pos hκ]
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- `∫₀^R |7 - 9r²/R²| r dr = (53/36) R²`. -/
theorem integral_abs_seven_sub_nine {R : ℝ} (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, |7 - 9 * r ^ 2 / R ^ 2| * r = 53 / 36 * R ^ 2 := by
  set r₀ := √7 * R / 3
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7lt : √7 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀R : r₀ < R := by
    show √7 * R / 3 < R; nlinarith
  have hr₀sq : r₀ ^ 2 = 7 * R ^ 2 / 9 := by
    simp only [r₀]; rw [div_pow, mul_pow, h7]; ring
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun r => |7 - 9 * r ^ 2 / R ^ 2| * r)
      MeasureTheory.volume a b := fun a b => (by fun_prop : Continuous _).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 r₀) (hint r₀ R)]
  have hF : ∀ x, HasDerivAt (fun r => 7 * r ^ 2 / 2 - 9 * r ^ 4 / (4 * R ^ 2))
      ((7 - 9 * x ^ 2 / R ^ 2) * x) x := by
    intro x
    have h := (((hasDerivAt_pow 2 x).const_mul 7).div_const 2).sub
      (((hasDerivAt_pow 4 x).const_mul 9).div_const (4 * R ^ 2))
    convert h using 1; field_simp; ring
  have h1 : ∫ r in (0 : ℝ)..r₀, |7 - 9 * r ^ 2 / R ^ 2| * r =
      ∫ r in (0 : ℝ)..r₀, (7 - 9 * r ^ 2 / R ^ 2) * r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hr₀.le] at hr
    have : r ^ 2 ≤ r₀ ^ 2 := by nlinarith [hr.1, hr.2]
    have : 9 * r ^ 2 / R ^ 2 ≤ 7 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    simp only; rw [abs_of_nonneg (by linarith)]
  have h2 : ∫ r in r₀..R, |7 - 9 * r ^ 2 / R ^ 2| * r =
      -∫ r in r₀..R, (7 - 9 * r ^ 2 / R ^ 2) * r := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hr₀R.le] at hr
    have : r₀ ^ 2 ≤ r ^ 2 := by nlinarith [hr.1, hr.2]
    have : 7 ≤ 9 * r ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    simp only; rw [abs_of_nonpos (by linarith)]; ring
  rw [h1, h2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hr₀4 : r₀ ^ 4 = (7 * R ^ 2 / 9) ^ 2 := by rw [← hr₀sq]; ring
  rw [hr₀4, hr₀sq]
  field_simp; ring

/-- Lines 2567–2583: with `t_c = 3κ/(4R²)`, `J[ψ_{t_c}] = (53/36) κR² = (53/72) J[ψ₀]`. -/
theorem denseEnergy_diskFamily_tc {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    denseEnergy (disk R) (diskFamily κ R (3 * κ / (4 * R ^ 2))) = 53 / 36 * κ * R ^ 2 ∧
    denseEnergy (disk R) (diskFamily κ R (3 * κ / (4 * R ^ 2))) =
      53 / 72 * denseEnergy (disk R) (diskFamily κ R 0) := by
  have h : denseEnergy (disk R) (diskFamily κ R (3 * κ / (4 * R ^ 2))) = 53 / 36 * κ * R ^ 2 := by
    rw [denseEnergy_diskFamily _ _ hR]
    have hfun : (fun r => |κ + 3 * κ / (4 * R ^ 2) * R ^ 2 - 3 * (3 * κ / (4 * R ^ 2)) * r ^ 2| * r)
        = fun r => (κ / 4) * (|7 - 9 * r ^ 2 / R ^ 2| * r) := by
      funext r
      rw [show κ + 3 * κ / (4 * R ^ 2) * R ^ 2 - 3 * (3 * κ / (4 * R ^ 2)) * r ^ 2 =
        (κ / 4) * (7 - 9 * r ^ 2 / R ^ 2) by field_simp; ring, abs_mul,
        abs_of_pos (by positivity : 0 < κ / 4)]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_abs_seven_sub_nine hR]; ring
  refine ⟨h, ?_⟩
  rw [h, denseEnergy_diskFamily_zero hκ hR]; ring

/-- Lines 2573 and 2590–2594: `𝒞_{t_c} = (κ/2π)|7 - 9r²/R²|`, with supremum `7κ/(2π)` on the disk,
while `𝒞₀ ≡ 2κ/π`. -/
theorem intensity_diskFamily_tc {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    (∀ p ∈ disk R, intensity (diskFamily κ R (3 * κ / (4 * R ^ 2))) p =
      κ / (2 * π) * |7 - 9 * (p.1 ^ 2 + p.2 ^ 2) / R ^ 2|) ∧
    IsLUB (intensity (diskFamily κ R (3 * κ / (4 * R ^ 2))) '' disk R) (7 * κ / (2 * π)) ∧
    ∀ p, intensity (diskFamily κ R 0) p = 2 * κ / π := by
  have hR2 : 0 < R ^ 2 := by positivity
  have heq : ∀ p : ℝ × ℝ, intensity (diskFamily κ R (3 * κ / (4 * R ^ 2))) p =
      κ / (2 * π) * |7 - 9 * (p.1 ^ 2 + p.2 ^ 2) / R ^ 2| := by
    intro p
    rw [intensity_diskFamily,
      show κ + 3 * κ / (4 * R ^ 2) * R ^ 2 - 3 * (3 * κ / (4 * R ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) =
        (κ / 4) * (7 - 9 * (p.1 ^ 2 + p.2 ^ 2) / R ^ 2) by field_simp; ring, abs_mul,
      abs_of_pos (by positivity : 0 < κ / 4)]
    field_simp; ring
  refine ⟨fun p _ => heq p, ?_, fun p => ?_⟩
  · have h0 : intensity (diskFamily κ R (3 * κ / (4 * R ^ 2))) (0, 0) = 7 * κ / (2 * π) := by
      rw [heq]; norm_num; field_simp
    rw [← h0]
    refine isLUB_image_of_mem_closure ?_ (subset_closure (show ((0 : ℝ), (0 : ℝ)) ∈ disk R by
      show (0 : ℝ) ^ 2 + 0 ^ 2 < R ^ 2; simpa using hR2)) (fun p hp => ?_)
    · have : intensity (diskFamily κ R (3 * κ / (4 * R ^ 2))) =
          fun p => κ / (2 * π) * |7 - 9 * (p.1 ^ 2 + p.2 ^ 2) / R ^ 2| := funext heq
      rw [this]; fun_prop
    · rw [heq, heq]
      have hp' : (p.1 ^ 2 + p.2 ^ 2) / R ^ 2 < 1 := by rw [div_lt_one hR2]; exact hp
      have hnn : 0 ≤ (p.1 ^ 2 + p.2 ^ 2) / R ^ 2 := by positivity
      have hab : |7 - 9 * (p.1 ^ 2 + p.2 ^ 2) / R ^ 2| ≤ 7 := by
        rw [abs_le, mul_div_assoc]; constructor <;> nlinarith
      norm_num
      gcongr
  · rw [intensity_diskFamily]; simp only [zero_mul, mul_zero, add_zero, sub_zero, abs_of_pos hκ]
    ring

/-- Lines 2609–2617: every competitor is orthogonal to the kernel generator,
`∫_Ω ψ_t q₀ = 0`, so `P₀ψ_t = 0`. -/
theorem integral_diskFamily_mul_diskKernel (κ R t : ℝ) :
    ∫ p in disk R, diskFamily κ R t p * diskKernel R p = 0 := by
  -- the integrand is odd under `(x, y) ↦ (-x, y)`, which preserves the disk
  set f := fun p : ℝ × ℝ => diskFamily κ R t p * diskKernel R p
  have hodd : ∀ p : ℝ × ℝ, f (-p.1, p.2) = -f p := by
    intro p; simp only [f, diskFamily, diskKernel]; ring
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hpre : e ⁻¹' disk R = disk R := by
    ext p
    show (-p.1) ^ 2 + p.2 ^ 2 < R ^ 2 ↔ p.1 ^ 2 + p.2 ^ 2 < R ^ 2
    rw [neg_sq]
  have h := hmp.setIntegral_preimage_emb e.measurableEmbedding f (disk R)
  rw [hpre] at h
  have h2 : ∫ p in disk R, f (e p) = -∫ p in disk R, f p := by
    rw [← integral_neg]; congr 1; funext p; exact hodd p
  have := h.symm.trans h2
  show ∫ p in disk R, f p = 0
  linarith

end CrowdCollision
