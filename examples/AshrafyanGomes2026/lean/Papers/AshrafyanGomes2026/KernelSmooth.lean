/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.Partials

/-!
# The kernel of `TD²` for smooth functions

A smooth function with `∂_{xy}f = 0` and `∂_{xx}f = ∂_{yy}f` on a connected open set is a
polynomial `α/2 (x² + y²) + βx + γy + δ` there. This is the classical form of the proof of
Lemma 4.1 of `main_lipschitz_final.tex` (lines 791–833): the third derivatives vanish, so
`∂_{xx}f = ∂_{yy}f = α`, then `∂_x f = αx + β`, `∂_y f = αy + γ`, and `f` is the polynomial up
to a constant. The proof for `W^{1,1}` functions mollifies and applies this.
-/

noncomputable section

namespace CrowdCollision

open Real Set
open scoped ContDiff

variable {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

theorem contDiff_dx (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem contDiff_dy (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

/-- The directional derivative of `q ↦ Df(q) w` is the second derivative. -/
theorem fderiv_fderiv_apply (hf : ContDiff ℝ ∞ f) (v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ f q w) p v = fderiv ℝ (fderiv ℝ f) p v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)) p
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

/-- Mixed partial derivatives commute. -/
theorem dx_dy_comm (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) : dx (dy f) p = dy (dx f) p := by
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [fderiv_fderiv_apply hf, fderiv_fderiv_apply hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- A linear map on `ℝ × ℝ` is determined by its values at `(1, 0)` and `(0, 1)`. -/
theorem fderiv_eq_of_dx_dy (h₁ : dx f p = dx g p) (h₂ : dy f p = dy g p) :
    fderiv ℝ f p = fderiv ℝ g p := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  simp only [dx, dy] at h₁ h₂
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₁, h₂]

/-- Zero partial derivatives on a connected open set give a constant. -/
theorem exists_const_of_dx_dy {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : Differentiable ℝ f) (h₁ : EqOn (dx f) 0 U) (h₂ : EqOn (dy f) 0 U) :
    ∃ a, ∀ q ∈ U, f q = a := by
  refine hU.exists_is_const_of_fderiv_eq_zero hUc hf.differentiableOn fun q hq => ?_
  have e := fderiv_eq_of_dx_dy (f := f) (g := fun _ => (0 : ℝ)) (p := q)
    (by rw [show dx (fun _ => (0 : ℝ)) q = 0 by simp [dx]]; simpa using h₁ hq)
    (by rw [show dy (fun _ => (0 : ℝ)) q = 0 by simp [dy]]; simpa using h₂ hq)
  simpa using e

theorem dx_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    dx (fun q => f q - g q) p = dx f p - dx g p := by
  simp [dx, fderiv_fun_sub (hf p) (hg p)]

theorem dy_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    dy (fun q => f q - g q) p = dy f p - dy g p := by
  simp [dy, fderiv_fun_sub (hf p) (hg p)]

theorem dx_fst_mul (c : ℝ) (p : ℝ × ℝ) : dx (fun q => c * q.1) p = c := by
  refine dx_eq (by fun_prop) ?_
  exact ((hasDerivAt_id p.1).const_mul c).congr_deriv (by simp)

theorem dy_fst_mul (c : ℝ) (p : ℝ × ℝ) : dy (fun q => c * q.1) p = 0 := by
  refine dy_eq (by fun_prop) ?_
  exact hasDerivAt_const p.2 (c * p.1)

theorem dx_snd_mul (c : ℝ) (p : ℝ × ℝ) : dx (fun q => c * q.2) p = 0 := by
  refine dx_eq (by fun_prop) ?_
  exact hasDerivAt_const p.1 (c * p.2)

theorem dy_snd_mul (c : ℝ) (p : ℝ × ℝ) : dy (fun q => c * q.2) p = c := by
  refine dy_eq (by fun_prop) ?_
  exact ((hasDerivAt_id p.2).const_mul c).congr_deriv (by simp)

theorem differentiable_kernelPoly (α β γ δ : ℝ) : Differentiable ℝ (kernelPoly α β γ δ) := by
  unfold kernelPoly; fun_prop

theorem dx_kernelPoly (α β γ δ : ℝ) (p : ℝ × ℝ) : dx (kernelPoly α β γ δ) p = α * p.1 + β := by
  refine dx_eq (differentiable_kernelPoly α β γ δ p) ?_
  have i := hasDerivAt_id p.1
  have h := ((((i.pow 2).add_const (p.2 ^ 2)).const_mul (α / 2)).add (i.const_mul β)).add_const
    (γ * p.2 + δ)
  have e : (fun s => kernelPoly α β γ δ (s, p.2)) =
      fun s => α / 2 * (id s ^ 2 + p.2 ^ 2) + β * id s + (γ * p.2 + δ) := by
    funext s; simp only [kernelPoly, id]; ring
  rw [e]
  exact h.congr_deriv (by simp; ring)

theorem dy_kernelPoly (α β γ δ : ℝ) (p : ℝ × ℝ) : dy (kernelPoly α β γ δ) p = α * p.2 + γ := by
  refine dy_eq (differentiable_kernelPoly α β γ δ p) ?_
  have j := hasDerivAt_id p.2
  have h := ((((j.pow 2).const_add (p.1 ^ 2)).const_mul (α / 2)).add (j.const_mul γ)).add_const
    (β * p.1 + δ)
  have e : (fun s => kernelPoly α β γ δ (p.1, s)) =
      fun s => α / 2 * (p.1 ^ 2 + id s ^ 2) + γ * id s + (β * p.1 + δ) := by
    funext s; simp only [kernelPoly, id]; ring
  rw [e]
  exact h.congr_deriv (by simp; ring)

/-- **The classical kernel of `TD²`.** A smooth function with `∂_{xy}f = 0` and
`∂_{xx}f = ∂_{yy}f` on a connected open set `U` is a polynomial `α/2 (x² + y²) + βx + γy + δ`
on `U`. -/
theorem exists_eqOn_kernelPoly {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : ContDiff ℝ ∞ f) (h₁ : EqOn (dx (dy f)) 0 U)
    (h₂ : EqOn (fun q => dx (dx f) q - dy (dy f) q) 0 U) :
    ∃ α β γ δ, EqOn f (kernelPoly α β γ δ) U := by
  have hdx := contDiff_dx hf
  have hdy := contDiff_dy hf
  have hdxx := contDiff_dx hdx
  have hd1 : Differentiable ℝ (dx f) := hdx.differentiable (by simp)
  have hd2 : Differentiable ℝ (dy f) := hdy.differentiable (by simp)
  have hdd : Differentiable ℝ (dx (dx f)) := hdxx.differentiable (by simp)
  -- `∂_{yx} f = 0` on `U`, and `∂_{yy} f = ∂_{xx} f` on `U`
  have h₁' : EqOn (dy (dx f)) 0 U := fun q hq => by rw [← dx_dy_comm hf]; exact h₁ hq
  have hyy : EqOn (dy (dy f)) (dx (dx f)) U := fun q hq => by
    have := h₂ hq; simp only [Pi.zero_apply] at this; linarith
  -- the third derivatives of `f` vanish, so `∂_{xx} f = α` on `U`
  have hxxx : EqOn (dx (dx (dx f))) 0 U := fun q hq => by
    rw [← eqOn_dx hU hyy hq, dx_dy_comm hdy, eqOn_dy hU h₁ hq]
    simp [dy]
  have hxxy : EqOn (dy (dx (dx f))) 0 U := fun q hq => by
    rw [← dx_dy_comm hdx, eqOn_dx hU h₁' hq]
    simp [dx]
  obtain ⟨α, hα⟩ := exists_const_of_dx_dy hU hUc hdd hxxx hxxy
  -- `∂_x f - αx = β` and `∂_y f - αy = γ` on `U`
  obtain ⟨β, hβ⟩ := exists_const_of_dx_dy (f := fun q => dx f q - α * q.1) hU hUc
    (hd1.sub (by fun_prop))
    (fun q hq => by rw [dx_sub hd1 (by fun_prop), dx_fst_mul, hα q hq]; simp)
    (fun q hq => by rw [dy_sub hd1 (by fun_prop), dy_fst_mul, h₁' hq]; simp)
  obtain ⟨γ, hγ⟩ := exists_const_of_dx_dy (f := fun q => dy f q - α * q.2) hU hUc
    (hd2.sub (by fun_prop))
    (fun q hq => by rw [dx_sub hd2 (by fun_prop), dx_snd_mul, h₁ hq]; simp)
    (fun q hq => by rw [dy_sub hd2 (by fun_prop), dy_snd_mul, hyy hq, hα q hq]; simp)
  -- `f` and the polynomial have the same gradient on `U`
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨δ, hδ⟩ := hU.exists_eq_add_of_fderiv_eq hUc hfd.differentiableOn
    (differentiable_kernelPoly α β γ 0).differentiableOn fun q hq => by
      refine fderiv_eq_of_dx_dy ?_ ?_
      · rw [dx_kernelPoly]; have := hβ q hq; linarith
      · rw [dy_kernelPoly]; have := hγ q hq; linarith
  refine ⟨α, β, γ, δ, fun q hq => ?_⟩
  rw [hδ hq]
  simp only [kernelPoly]
  ring

end CrowdCollision
