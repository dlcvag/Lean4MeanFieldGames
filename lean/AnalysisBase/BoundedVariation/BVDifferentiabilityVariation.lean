/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDifferentiabilityL1

/-!
# The variation of the remainder of the affine approximation

Evans–Gariepy, revised edition, proof of Theorem 6.1, last paragraph (p. 260): for
`u = f - f(x) - Df(x) · (· - x)` the variation of `u` in `B(x, r)` is
`‖[Du]‖(B(x, r)) ≤ ∫_{B(x,r)} |Df - Df(x)| dy + |[Df]_s|(B(x, r))`, because
`[Du] = (Df - Df(x)) ℒⁿ + [Df]_s`.

## Main result

* `BVDecomp.variation_le`: `variation Ω u ≤ ∫_Ω ‖g - ℓ‖ + μ (Ω ∩ N)`, for every set `Ω`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

variable {d : ℕ} {f : E d → ℝ} {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}

theorem div_eq_zero_of_notMem_tsupport {Ψ : E d → E d} {x : E d} (hx : x ∉ tsupport Ψ) :
    div Ψ x = 0 := by
  unfold div coordDeriv
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : (fun y => Ψ y i) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport Ψ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  rw [h0.fderiv_eq]
  simp

/-- `∫ div φ = 0` for a `C¹` field with compact support. -/
theorem integral_div_eq_zero {Ψ : E d → E d} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    ∫ z, div Ψ z = 0 := by
  have := integral_fderiv_apply_eq_neg (u := fun _ : E d => (1 : ℝ)) contDiff_const hΨ hΨc
  simpa using this.symm

/-- `∫ ⟨ℓ, z - x⟩ div φ = -∫ ⟨ℓ, φ⟩`. -/
theorem integral_inner_sub_mul_div {Ψ : E d → E d} (hΨ : ContDiff ℝ 1 Ψ)
    (hΨc : HasCompactSupport Ψ) (ℓ x : E d) :
    ∫ z, inner ℝ ℓ (z - x) * div Ψ z = -∫ z, inner ℝ ℓ (Ψ z) := by
  have hu : ContDiff ℝ 1 (fun z : E d => inner ℝ ℓ (z - x)) :=
    contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have := integral_fderiv_apply_eq_neg hu hΨ hΨc
  have e : ∀ z, fderiv ℝ (fun z : E d => inner ℝ ℓ (z - x)) z (Ψ z) = inner ℝ ℓ (Ψ z) := fun z => by
    have h1 := fderiv_inner_apply (𝕜 := ℝ) (f := fun _ : E d => ℓ)
      (g := fun t : E d => t - x) (x := z) (y := Ψ z) (differentiableAt_const ℓ)
      (differentiableAt_id.sub_const x)
    rw [show (fun t : E d => t - x) = fun t => id t - x from rfl, fderiv_sub_const] at h1
    simpa [fderiv_id] using h1
  simp_rw [e] at this
  linarith

/-- **The variation of the remainder** (Evans–Gariepy, p. 260, last paragraph): in a measurable
set `Ω`, the variation of `f - c - ⟨ℓ, · - x⟩` is at most `∫_Ω ‖g - ℓ‖ + μ (Ω ∩ N)`. -/
theorem BVDecomp.variation_le (h : BVDecomp f μ σ g N) {Ω : Set (E d)} (hΩ : MeasurableSet Ω)
    (c : ℝ) (ℓ x : E d) :
    variation Ω (fun y => f y - c - inner ℝ ℓ (y - x)) ≤
      (∫⁻ y in Ω, ‖g y - ℓ‖ₑ) + μ (Ω ∩ N) := by
  refine iSup_le fun φ => ?_
  set Ψ := φ.val with hΨdef
  have hcont : Continuous (div Ψ) := continuous_div φ.regular
  have hcs : HasCompactSupport (div Ψ) := hasCompactSupport_div φ.compact
  have hΨ0 : ∀ y, y ∉ Ω → Ψ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h' => hy (φ.inside h'))
  have hdiv0 : ∀ y, y ∉ Ω → div Ψ y = 0 := fun y hy =>
    div_eq_zero_of_notMem_tsupport (fun h' => hy (φ.inside h'))
  have e1 : ∫ y in Ω, (f y - c - inner ℝ ℓ (y - x)) * div Ψ y =
      ∫ y, (f y - c - inner ℝ ℓ (y - x)) * div Ψ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hdiv0 y hy, mul_zero]
  have hint : Integrable (fun y => div Ψ y * f y) volume := by
    simpa [smul_eq_mul] using h.hfloc.integrable_smul_left_of_hasCompactSupport hcont hcs
  have hsplit := integral_mul_sub_split hcont hcs hint ℓ x c
  have e2 : ∫ y, (f y - c - inner ℝ ℓ (y - x)) * div Ψ y =
      ∫ y, div Ψ y * (f y - c - inner ℝ ℓ (y - x)) := integral_congr_ae
    (Eventually.of_forall fun y => mul_comm _ _)
  have e3 : ∫ y, div Ψ y * f y = -∫ y, inner ℝ (Ψ y) (σ y) ∂μ := by
    rw [← h.hrep Ψ φ.regular φ.compact]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have e4 : ∫ y, div Ψ y * inner ℝ ℓ (y - x) = -∫ y, inner ℝ ℓ (Ψ y) := by
    rw [← integral_inner_sub_mul_div φ.regular φ.compact ℓ x]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have e5 := h.integral_inner_eq φ.regular.continuous φ.compact
  have hI1 : Integrable (fun y => inner ℝ (Ψ y) (g y)) volume :=
    integrable_inner_of_locallyIntegrable φ.regular.continuous φ.compact h.hg
  have hI2 : Integrable (fun y => inner ℝ (Ψ y) ℓ) volume :=
    integrable_inner_of_locallyIntegrable (g := fun _ => ℓ) φ.regular.continuous φ.compact
      (locallyIntegrable_const ℓ)
  have e6 : ∫ y, inner ℝ (Ψ y) (g y - ℓ) = (∫ y, inner ℝ (Ψ y) (g y)) - ∫ y, inner ℝ (Ψ y) ℓ := by
    simp_rw [inner_sub_right]; exact integral_sub hI1 hI2
  have e7 : ∫ y, inner ℝ ℓ (Ψ y) = ∫ y, inner ℝ (Ψ y) ℓ :=
    integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)
  have e8 := integral_div_eq_zero φ.regular φ.compact
  set A := ∫ y, inner ℝ (Ψ y) (g y - ℓ) with hA
  set B := ∫ y in N, inner ℝ (Ψ y) (σ y) ∂μ with hB
  have hV : ∫ y in Ω, (f y - c - inner ℝ ℓ (y - x)) * div Ψ y = -(A + B) := by
    rw [e1, e2, hsplit, e3, e4, e8, e6, e7, e5]; ring
  -- the bounds
  have hAb : ‖A‖ₑ ≤ ∫⁻ y in Ω, ‖g y - ℓ‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_indicator hΩ]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right (φ.bound y) (norm_nonneg (g y - ℓ))))
    · rw [indicator_of_notMem hy, hΨ0 y hy]; simp
  have hBb : ‖B‖ₑ ≤ μ (Ω ∩ N) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ y in N, ‖inner ℝ (Ψ y) (σ y)‖ₑ ∂μ
        ≤ ∫⁻ y in N, Ω.indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae h.hσ] with y hy
          by_cases hyΩ : y ∈ Ω
          · rw [indicator_of_mem hyΩ, ← ofReal_norm]
            calc ENNReal.ofReal ‖inner ℝ (Ψ y) (σ y)‖ ≤ ENNReal.ofReal 1 :=
                  ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
                    (by rw [hy, mul_one]; exact φ.bound y))
              _ = 1 := by simp
          · rw [indicator_of_notMem hyΩ, hΨ0 y hyΩ]; simp
      _ = μ (Ω ∩ N) := by
          rw [lintegral_indicator_const hΩ, one_mul, Measure.restrict_apply hΩ]
  have hV' : ∫ y in Ω, (f y - c - inner ℝ ℓ (y - x)) * div Ψ y = -(A + B) := hV
  calc ENNReal.ofReal (∫ y in Ω, (f y - c - inner ℝ ℓ (y - x)) * div Ψ y)
      ≤ ‖∫ y in Ω, (f y - c - inner ℝ ℓ (y - x)) * div Ψ y‖ₑ := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = ‖A + B‖ₑ := by rw [hV', enorm_neg]
    _ ≤ ‖A‖ₑ + ‖B‖ₑ := enorm_add_le _ _
    _ ≤ _ := add_le_add hAb hBb

end AnalysisBase.BoundedVariation
