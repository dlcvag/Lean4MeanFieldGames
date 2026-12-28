/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SmoothBD
import Papers.AshrafyanGomes2026.RelaxedRepresent
import Papers.AshrafyanGomes2026.Partials

/-!
# Auxiliary facts for Proposition 5.8

* a `C²` field on a neighbourhood of `Ω̄`, cut off to a `C²` field with compact support that
  agrees with it on `Ω̄`;
* the symmetry of the mixed second derivatives of a `C²` function;
* the interior term of the proof: the integral `∫_Ω h (2∂_y∂_x Y₁ + ∂_x∂_x Y₂ - ∂_y∂_y Y₂)`
  vanishes by the interior equation, so that `∫ w · ∇Y` has no interior contribution;
* the algebra of the boundary term: a vector `(a₀, a₁)` with `a · ν = 0` for a unit vector `ν`,
  and `2Z₁ν₀ν₁ + Z₂(ν₀² - ν₁²) = 0`, has `2Z₁a₀ν₀ - Z₂(a₀ν₁ + a₁ν₀) = 0`.
-/

noncomputable section

namespace CrowdCollision

namespace SmoothOpt

open MeasureTheory Set Filter Topology Coerc
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem contDiff_two_of_infty {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := by
  simpa using contDiff_infty.1 hf 2

/-- A `C²` function on an open `U`, multiplied by a smooth cutoff supported in `U`, is `C²` on the
plane. -/
theorem contDiff_cutoff_mul {χ Z : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hχ : ContDiff ℝ ∞ χ)
    (hU : IsOpen U) (hs : tsupport χ ⊆ U) (hZ : ContDiffOn ℝ 2 Z U) :
    ContDiff ℝ 2 (fun p => χ p * Z p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (contDiff_two_of_infty hχ).contDiffAt.mul (hZ.contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h => hx (hs h)
    have : (fun p => χ p * Z p) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem contDiff_dx_C2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dx f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_dy_C2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dy f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Mixed partial derivatives of a `C²` function commute. -/
theorem dx_dy_comm_C2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    dx (dy f) p = dy (dx f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) p
  have key : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun q => fderiv ℝ f q w) p v = fderiv ℝ (fderiv ℝ f) p v w := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [key, key]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- **The interior term vanishes.** For `Y₁`, `Y₂` of class `C²` with compact support that agree
with `Z₁`, `Z₂` on `Ω`, `Z` satisfying the interior equation in `Ω`, and `(g₁, g₂)` the weak
gradient of `h ∈ W^{1,1}_0(Ω)`, `∫_Ω (-2 g₂ ∂_xY₁ + g₂ ∂_yY₂ - g₁ ∂_xY₂) = 0`. -/
theorem interior_zero (hΩ : IsOpen Ω) {h g₁ g₂ : ℝ × ℝ → ℝ} (hg : WeakGrad Ω h g₁ g₂)
    {Y₁ Y₂ Z₁ Z₂ : ℝ × ℝ → ℝ} (hY₁ : ContDiff ℝ 2 Y₁) (hY₂ : ContDiff ℝ 2 Y₂)
    (k₁ : HasCompactSupport Y₁) (k₂ : HasCompactSupport Y₂)
    (hYZ₁ : EqOn Y₁ Z₁ Ω) (hYZ₂ : EqOn Y₂ Z₂ Ω)
    (hint : ∀ p ∈ Ω, 2 * dx (dy Z₁) p + (dx (dx Z₂) p - dy (dy Z₂) p) = 0) :
    -2 * (∫ p in Ω, g₂ p * dx Y₁ p) + (∫ p in Ω, g₂ p * dy Y₂ p) -
      (∫ p in Ω, g₁ p * dx Y₂ p) = 0 := by
  have a1 := hg.ibp_y (contDiff_dx_C2 hY₁) (hasCompactSupport_dx k₁)
  have a2 := hg.ibp_y (contDiff_dy_C2 hY₂) (hasCompactSupport_dy k₂)
  have a3 := hg.ibp_x (contDiff_dx_C2 hY₂) (hasCompactSupport_dx k₂)
  rw [a1, a2, a3]
  have c1 : Continuous (dy (dx Y₁)) := continuous_fderiv_apply_one (contDiff_dx_C2 hY₁) _
  have c2 : Continuous (dy (dy Y₂)) := continuous_fderiv_apply_one (contDiff_dy_C2 hY₂) _
  have c3 : Continuous (dx (dx Y₂)) := continuous_fderiv_apply_one (contDiff_dx_C2 hY₂) _
  have i1 :=
      integrableOn_mul_cs (Ω := Ω) hg.int_h c1 (hasCompactSupport_dy (hasCompactSupport_dx k₁))
  have i2 :=
      integrableOn_mul_cs (Ω := Ω) hg.int_h c2 (hasCompactSupport_dy (hasCompactSupport_dy k₂))
  have i3 :=
      integrableOn_mul_cs (Ω := Ω) hg.int_h c3 (hasCompactSupport_dx (hasCompactSupport_dx k₂))
  have hsum : ∫ p in Ω, h p * (2 * dy (dx Y₁) p - dy (dy Y₂) p + dx (dx Y₂) p) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    have e1 : dx (dy Y₁) p = dx (dy Z₁) p :=
      eqOn_dx hΩ (eqOn_dy hΩ hYZ₁) hp
    have e2 : dx (dx Y₂) p = dx (dx Z₂) p := eqOn_dx hΩ (eqOn_dx hΩ hYZ₂) hp
    have e3 : dy (dy Y₂) p = dy (dy Z₂) p := eqOn_dy hΩ (eqOn_dy hΩ hYZ₂) hp
    have := hint p hp
    rw [← e1, ← e2, ← e3, dx_dy_comm_C2 hY₁ p] at this
    rw [show 2 * dy (dx Y₁) p - dy (dy Y₂) p + dx (dx Y₂) p = 0 by linarith, mul_zero]
  have hlin : ∫ p in Ω, h p * (2 * dy (dx Y₁) p - dy (dy Y₂) p + dx (dx Y₂) p) =
      2 * (∫ p in Ω, h p * dy (dx Y₁) p) - (∫ p in Ω, h p * dy (dy Y₂) p) +
        ∫ p in Ω, h p * dx (dx Y₂) p := by
    rw [show (∫ p in Ω, h p * (2 * dy (dx Y₁) p - dy (dy Y₂) p + dx (dx Y₂) p)) =
        ∫ p in Ω, (2 * (h p * dy (dx Y₁) p) + (-1) * (h p * dy (dy Y₂) p) +
          1 * (h p * dx (dx Y₂) p)) from
      integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)]
    have j12 : IntegrableOn (fun p => 2 * (h p * dy (dx Y₁) p) +
        -1 * (h p * dy (dy Y₂) p)) Ω := (i1.const_mul 2).add (i2.const_mul (-1))
    rw [integral_add j12 (i3.const_mul 1),
      integral_add (i1.const_mul 2) (i2.const_mul (-1)), integral_const_mul, integral_const_mul,
      integral_const_mul]
    ring
  linarith

/-- **The boundary algebra.** If `a · ν = 0`, `|ν| = 1` and `2Z₁ν₀ν₁ + Z₂(ν₀² - ν₁²) = 0`, then
`2Z₁a₀ν₀ - Z₂(a₀ν₁ + a₁ν₀) = 0`. -/
theorem boundary_algebra {Z₁ Z₂ a₀ a₁ n₀ n₁ : ℝ} (hflux : a₀ * n₀ + a₁ * n₁ = 0)
    (hn : n₀ ^ 2 + n₁ ^ 2 = 1) (hbc : 2 * Z₁ * n₀ * n₁ + Z₂ * (n₀ ^ 2 - n₁ ^ 2) = 0) :
    2 * Z₁ * (a₀ * n₀) - Z₂ * (a₀ * n₁ + a₁ * n₀) = 0 := by
  have key : (2 * Z₁ * (a₀ * n₀) - Z₂ * (a₀ * n₁ + a₁ * n₀)) * (n₀ ^ 2 + n₁ ^ 2) = 0 := by
    linear_combination (2 * Z₁ * n₀ ^ 2 - 2 * Z₂ * n₀ * n₁) * hflux - (a₁ * n₀ - a₀ * n₁) * hbc
  rw [hn, mul_one] at key
  exact key

end SmoothOpt

end CrowdCollision
