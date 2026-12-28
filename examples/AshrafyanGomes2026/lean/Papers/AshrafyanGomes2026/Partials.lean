/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Partial derivatives on `ℝ × ℝ`

`dx f p` and `dy f p` as one-variable derivatives, for the computations of Section 6 of
`main_lipschitz_final.tex`.
-/

noncomputable section

namespace CrowdCollision

open Real

variable {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {g : ℝ}

/-- `∂_x f` is the derivative of `s ↦ f (s, y)`. -/
theorem dx_eq (hf : DifferentiableAt ℝ f p) (h : HasDerivAt (fun s => f (s, p.2)) g p.1) :
    dx f p = g := by
  have h' : HasDerivAt (fun s => f (s, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
    have hl : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have := hf.hasFDerivAt.comp_hasDerivAt (x := p.1) (by simpa using hl)
    simpa [Function.comp_def] using this
  exact h'.unique h

/-- `∂_y f` is the derivative of `s ↦ f (x, s)`. -/
theorem dy_eq (hf : DifferentiableAt ℝ f p) (h : HasDerivAt (fun s => f (p.1, s)) g p.2) :
    dy f p = g := by
  have h' : HasDerivAt (fun s => f (p.1, s)) (fderiv ℝ f p (0, 1)) p.2 := by
    have hl : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have := hf.hasFDerivAt.comp_hasDerivAt (x := p.2) (by simpa using hl)
    simpa [Function.comp_def] using this
  exact h'.unique h

/-- `∂_x` of a function that agrees with `f` near `p`. -/
theorem dx_congr {f₁ f₂ : ℝ × ℝ → ℝ} (h : f₁ =ᶠ[nhds p] f₂) : dx f₁ p = dx f₂ p := by
  simp only [dx, h.fderiv_eq]

/-- `∂_y` of a function that agrees with `f` near `p`. -/
theorem dy_congr {f₁ f₂ : ℝ × ℝ → ℝ} (h : f₁ =ᶠ[nhds p] f₂) : dy f₁ p = dy f₂ p := by
  simp only [dy, h.fderiv_eq]

/-- `∂_x` sees only the values of `f` on an open set. -/
theorem eqOn_dx {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₁ f₂ : ℝ × ℝ → ℝ} (h : Set.EqOn f₁ f₂ U) :
    Set.EqOn (dx f₁) (dx f₂) U := fun _ hq =>
  dx_congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hq) h)

/-- `∂_y` sees only the values of `f` on an open set. -/
theorem eqOn_dy {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₁ f₂ : ℝ × ℝ → ℝ} (h : Set.EqOn f₁ f₂ U) :
    Set.EqOn (dy f₁) (dy f₂) U := fun _ hq =>
  dy_congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hq) h)

theorem dx_const_mul {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (c : ℝ) :
    dx (fun q => c * f q) p = c * dx f p := by
  simp only [dx, fderiv_const_mul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem dy_const_mul {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (c : ℝ) :
    dy (fun q => c * f q) p = c * dy f p := by
  simp only [dy, fderiv_const_mul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]

end CrowdCollision
