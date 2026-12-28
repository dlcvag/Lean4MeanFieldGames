/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Calculus of test fields for the relaxed problem

The linear structure of the pairing `⟨TD²ψ, Φ⟩` in the test field `Φ = (Φ₁, Φ₂)`, and the
bound of the pairing in terms of the `L¹` norm of `ψ`. Everything here depends only on the
definitions of the package (`Spec/Definitions.lean`), and lives in the namespace
`CrowdCollision.Relaxed`, so that it does not clash with the lemmas of the other files on test
functions.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem contDiff_dx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem contDiff_dy {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem isTestFn_dx {χ : ℝ × ℝ → ℝ} (h : IsTestFn Ω χ) : IsTestFn Ω (dx χ) :=
  ⟨contDiff_dx h.1, h.2.1.fderiv_apply (𝕜 := ℝ) (1, 0),
    (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

theorem isTestFn_dy {χ : ℝ × ℝ → ℝ} (h : IsTestFn Ω χ) : IsTestFn Ω (dy χ) :=
  ⟨contDiff_dy h.1, h.2.1.fderiv_apply (𝕜 := ℝ) (0, 1),
    (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

theorem isTestFn_zero : IsTestFn Ω (fun _ => (0 : ℝ)) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

theorem isTestFn_add {f g : ℝ × ℝ → ℝ} (hf : IsTestFn Ω f) (hg : IsTestFn Ω g) :
    IsTestFn Ω (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  refine (closure_minimal (fun x hx => ?_)
    ((isClosed_tsupport f).union (isClosed_tsupport g))).trans (union_subset hf.2.2 hg.2.2)
  by_contra h
  simp only [mem_union, not_or] at h
  apply hx
  simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]

theorem isTestFn_const_mul {φ : ℝ × ℝ → ℝ} (h : IsTestFn Ω φ) (t : ℝ) :
    IsTestFn Ω (fun x => t * φ x) := by
  refine ⟨contDiff_const.mul h.1, h.2.1.mul_left (f := fun _ => t), ?_⟩
  exact (closure_mono (Function.support_mul_subset_right (fun _ => t) φ)).trans h.2.2

theorem isTestFn_sub {f g : ℝ × ℝ → ℝ} (hf : IsTestFn Ω f) (hg : IsTestFn Ω g) :
    IsTestFn Ω (fun p => f p - g p) := by
  have := isTestFn_add hf (isTestFn_const_mul hg (-1))
  simpa [sub_eq_add_neg] using this

theorem tf_differentiable {f : ℝ × ℝ → ℝ} (h : IsTestFn Ω f) : Differentiable ℝ f :=
  h.1.differentiable (by simp)

theorem tf_integrable {φ : ℝ × ℝ → ℝ} (h : IsTestFn Ω φ) : Integrable φ :=
  h.1.continuous.integrable_of_hasCompactSupport h.2.1

theorem tf_bounded {φ : ℝ × ℝ → ℝ} (h : IsTestFn Ω φ) : ∃ C, ∀ p, |φ p| ≤ C := by
  obtain ⟨C, hC⟩ := h.1.continuous.bounded_above_of_compact_support h.2.1
  exact ⟨C, fun p => by simpa using hC p⟩

theorem tf_integrableOn_mul {φ u : ℝ × ℝ → ℝ} (h : IsTestFn Ω φ) (hu : IntegrableOn u Ω) :
    IntegrableOn (fun p => u p * φ p) Ω := by
  obtain ⟨C, hC⟩ := (tf_bounded h)
  exact hu.mul_bdd h.1.continuous.aestronglyMeasurable
    (ae_of_all _ fun p => by simpa using hC p)

/-! ### The derivatives are linear on smooth functions -/

theorem dx_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (fun q => f q + g q) = fun p => dx f p + dx g p := by
  funext p; simp [dx, fderiv_fun_add (hf p) (hg p)]

theorem dy_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (fun q => f q + g q) = fun p => dy f p + dy g p := by
  funext p; simp [dy, fderiv_fun_add (hf p) (hg p)]

theorem dx_sub {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (fun q => f q - g q) = fun p => dx f p - dx g p := by
  funext p; simp [dx, fderiv_fun_sub (hf p) (hg p)]

theorem dy_sub {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (fun q => f q - g q) = fun p => dy f p - dy g p := by
  funext p; simp [dy, fderiv_fun_sub (hf p) (hg p)]

theorem dx_cmul {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    dx (fun p => c * f p) = fun p => c * dx f p := by
  funext p; simp [dx, fderiv_const_mul (hf p)]

theorem dy_cmul {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    dy (fun p => c * f p) = fun p => c * dy f p := by
  funext p; simp [dy, fderiv_const_mul (hf p)]

/-! ### The pairing kernel -/

/-- The kernel `2∂_{xy}Φ₁ + (∂_{xx} - ∂_{yy})Φ₂` of the pairing `⟨TD²ψ, Φ⟩`. -/
def kern (Φ₁ Φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * dx (dy Φ₁) p + (dx (dx Φ₂) p - dy (dy Φ₂) p)

theorem TD2Pairing_eq_kern (ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ) :
    TD2Pairing Ω ψ Φ₁ Φ₂ = ∫ p in Ω, ψ p * kern Φ₁ Φ₂ p := rfl

theorem isTestFn_kern {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    IsTestFn Ω (kern Φ₁ Φ₂) :=
  isTestFn_add (isTestFn_const_mul (isTestFn_dx (isTestFn_dy h1)) 2)
    (isTestFn_sub (isTestFn_dx (isTestFn_dx h2)) (isTestFn_dy (isTestFn_dy h2)))

theorem dxdy_add {f g : ℝ × ℝ → ℝ} (hf : IsTestFn Ω f) (hg : IsTestFn Ω g) :
    dx (dy (fun p => f p + g p)) = fun p => dx (dy f) p + dx (dy g) p := by
  rw [dy_add (tf_differentiable hf) (tf_differentiable hg),
    dx_add (tf_differentiable (isTestFn_dy hf)) (tf_differentiable (isTestFn_dy hg))]

theorem dxdx_add {f g : ℝ × ℝ → ℝ} (hf : IsTestFn Ω f) (hg : IsTestFn Ω g) :
    dx (dx (fun p => f p + g p)) = fun p => dx (dx f) p + dx (dx g) p := by
  rw [dx_add (tf_differentiable hf) (tf_differentiable hg),
    dx_add (tf_differentiable (isTestFn_dx hf)) (tf_differentiable (isTestFn_dx hg))]

theorem dydy_add {f g : ℝ × ℝ → ℝ} (hf : IsTestFn Ω f) (hg : IsTestFn Ω g) :
    dy (dy (fun p => f p + g p)) = fun p => dy (dy f) p + dy (dy g) p := by
  rw [dy_add (tf_differentiable hf) (tf_differentiable hg),
    dy_add (tf_differentiable (isTestFn_dy hf)) (tf_differentiable (isTestFn_dy hg))]

theorem kern_add {Φ₁ Φ₂ Φ₁' Φ₂' : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂)
    (h1' : IsTestFn Ω Φ₁') (h2' : IsTestFn Ω Φ₂') :
    kern (fun p => Φ₁ p + Φ₁' p) (fun p => Φ₂ p + Φ₂' p) =
      fun p => kern Φ₁ Φ₂ p + kern Φ₁' Φ₂' p := by
  funext p
  simp only [kern]
  rw [dxdy_add h1 h1', dxdx_add h2 h2', dydy_add h2 h2']
  ring

theorem kern_cmul {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) (c : ℝ) :
    kern (fun p => c * Φ₁ p) (fun p => c * Φ₂ p) = fun p => c * kern Φ₁ Φ₂ p := by
  funext p
  simp only [kern]
  rw [dy_cmul (tf_differentiable h1), dx_cmul (tf_differentiable (isTestFn_dy h1)),
    dx_cmul (tf_differentiable h2), dx_cmul (tf_differentiable (isTestFn_dx h2)),
    dy_cmul (tf_differentiable h2), dy_cmul (tf_differentiable (isTestFn_dy h2))]
  ring

/-! ### The pairing is linear in the field and bounded in `L¹` -/

theorem TD2Pairing_add {ψ Φ₁ Φ₂ Φ₁' Φ₂' : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) (h1' : IsTestFn Ω Φ₁') (h2' : IsTestFn Ω Φ₂') :
    TD2Pairing Ω ψ (fun p => Φ₁ p + Φ₁' p) (fun p => Φ₂ p + Φ₂' p) =
      TD2Pairing Ω ψ Φ₁ Φ₂ + TD2Pairing Ω ψ Φ₁' Φ₂' := by
  simp only [TD2Pairing_eq_kern]
  rw [kern_add h1 h2 h1' h2', ← integral_add ((tf_integrableOn_mul (isTestFn_kern h1 h2)) hψ)
    ((tf_integrableOn_mul (isTestFn_kern h1' h2')) hψ)]
  simp only [mul_add]

theorem TD2Pairing_cmul {ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂)
    (c : ℝ) :
    TD2Pairing Ω ψ (fun p => c * Φ₁ p) (fun p => c * Φ₂ p) = c * TD2Pairing Ω ψ Φ₁ Φ₂ := by
  simp only [TD2Pairing_eq_kern]
  rw [kern_cmul h1 h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

/-- The pairing of `ψ` with a fixed test field is continuous for `L¹` convergence of `ψ`, with a
constant that depends only on the field. -/
theorem abs_TD2Pairing_sub_le {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ψ' : ℝ × ℝ → ℝ, IntegrableOn ψ Ω → IntegrableOn ψ' Ω →
      |TD2Pairing Ω ψ Φ₁ Φ₂ - TD2Pairing Ω ψ' Φ₁ Φ₂| ≤ C * ∫ p in Ω, |ψ p - ψ' p| := by
  have hk := isTestFn_kern h1 h2
  obtain ⟨C, hC⟩ := tf_bounded hk
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun ψ ψ' hψ hψ' => ?_⟩
  rw [TD2Pairing_eq_kern, TD2Pairing_eq_kern, ← integral_sub (tf_integrableOn_mul hk hψ)
    (tf_integrableOn_mul hk hψ')]
  calc |∫ p in Ω, (ψ p * kern Φ₁ Φ₂ p - ψ' p * kern Φ₁ Φ₂ p)|
      ≤ ∫ p in Ω, |ψ p * kern Φ₁ Φ₂ p - ψ' p * kern Φ₁ Φ₂ p| := abs_integral_le_integral_abs
    _ ≤ ∫ p in Ω, C * |ψ p - ψ' p| := by
        refine integral_mono ((tf_integrableOn_mul hk hψ).sub (tf_integrableOn_mul hk hψ')).abs
          ((hψ.sub hψ').abs.const_mul C) fun p => ?_
        simp only
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC p) (abs_nonneg _)
    _ = C * ∫ p in Ω, |ψ p - ψ' p| := integral_const_mul _ _

end Relaxed

end CrowdCollision
