/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# d'Alembert's formula for the one-dimensional wave equation

For `g ∈ C²(ℝ)` and `h ∈ C¹(ℝ)`, the function
`u(x, t) = ½ (g(x + t) + g(x - t)) + ½ ∫_{x-t}^{x+t} h(y) dy`
is `C²`, solves `u_tt - u_xx = 0`, and attains the initial data `u = g`, `u_t = h` at `t = 0`
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, Theorem 1, p. 68).

## Main declarations

* `PDEBase.Hyperbolic.dAlembert`: the function `u` of formula (8).
* `PDEBase.Hyperbolic.dAlembert_contDiff`: `u ∈ C²(ℝ × ℝ)`, hence in `C²(ℝ × [0, ∞))`.
* `PDEBase.Hyperbolic.dAlembert_wave`: `u_tt = u_xx` (everywhere, in particular on `ℝ × (0, ∞)`).
* `PDEBase.Hyperbolic.dAlembert_tendsto`, `PDEBase.Hyperbolic.dAlembert_tendsto_deriv`: the limits
  `u → g(x⁰)` and `u_t → h(x⁰)` as `(x, t) → (x⁰, 0)`, `t > 0`.
-/

open Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Hyperbolic

/-- d'Alembert's formula (Evans (8)). -/
def dAlembert (g h : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (g (x + t) + g (x - t)) / 2 + (∫ y in (x - t)..(x + t), h y) / 2

variable {g h : ℝ → ℝ}

/-- The antiderivative `s ↦ ∫₀ˢ h`. -/
private def prim (h : ℝ → ℝ) (s : ℝ) : ℝ := ∫ y in (0 : ℝ)..s, h y

private theorem hasDerivAt_prim (hh : Continuous h) (s : ℝ) : HasDerivAt (prim h) (h s) s :=
  hh.integral_hasStrictDerivAt 0 s |>.hasDerivAt

private theorem prim_contDiff (hh : ContDiff ℝ 1 h) : ContDiff ℝ 2 (prim h) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_prim hh.continuous s).differentiableAt, by simp, ?_⟩
  have : deriv (prim h) = h := funext fun s => (hasDerivAt_prim hh.continuous s).deriv
  rw [this]; simpa using hh

private theorem dAlembert_eq (hh : Continuous h) (x t : ℝ) :
    dAlembert g h x t =
      (g + prim h) (x + t) / 2 + (g - prim h) (x - t) / 2 := by
  have : ∫ y in (x - t)..(x + t), h y = prim h (x + t) - prim h (x - t) := by
    unfold prim
    rw [← integral_interval_sub_left (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  simp only [dAlembert, this, Pi.add_apply, Pi.sub_apply]
  ring

/-- **Evans §2.4.1, Theorem 1 (i).** `u ∈ C²(ℝ × ℝ)`; in particular `u ∈ C²(ℝ × [0, ∞))`. -/
theorem dAlembert_contDiff (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => dAlembert g h p.1 p.2) := by
  have hP := prim_contDiff hh
  have e : (fun p : ℝ × ℝ => dAlembert g h p.1 p.2) =
      fun p => (g + prim h) (p.1 + p.2) / 2 + (g - prim h) (p.1 - p.2) / 2 :=
    funext fun p => dAlembert_eq hh.continuous p.1 p.2
  rw [e]
  have h1 : ContDiff ℝ 2 (g + prim h) := hg.add hP
  have h2 : ContDiff ℝ 2 (g - prim h) := hg.sub hP
  exact ((h1.comp (contDiff_fst.add contDiff_snd)).div_const 2).add
    ((h2.comp (contDiff_fst.sub contDiff_snd)).div_const 2)

/-- First derivative in `x`. -/
theorem hasDerivAt_dAlembert_x (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (x t : ℝ) :
    HasDerivAt (fun x => dAlembert g h x t)
      ((deriv g (x + t) + deriv g (x - t)) / 2 + (h (x + t) - h (x - t)) / 2) x := by
  have hP := prim_contDiff hh
  have e : (fun x => dAlembert g h x t) =
      fun x => (g + prim h) (x + t) / 2 + (g - prim h) (x - t) / 2 :=
    funext fun x => dAlembert_eq hh.continuous x t
  rw [e]
  have hgd : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
    ((hg.differentiable (by simp)) s).hasDerivAt
  have hpd := hasDerivAt_prim hh.continuous
  have a := ((hgd (x + t)).add (hpd (x + t))).comp_add_const x t
  have b := ((hgd (x - t)).sub (hpd (x - t))).comp_sub_const x t
  convert (a.div_const 2).add (b.div_const 2) using 1
  ring

/-- First derivative in `t`. -/
theorem hasDerivAt_dAlembert_t (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (x t : ℝ) :
    HasDerivAt (fun t => dAlembert g h x t)
      ((deriv g (x + t) - deriv g (x - t)) / 2 + (h (x + t) + h (x - t)) / 2) t := by
  have hP := prim_contDiff hh
  have e : (fun t => dAlembert g h x t) =
      fun t => (g + prim h) (x + t) / 2 + (g - prim h) (x - t) / 2 :=
    funext fun t => dAlembert_eq hh.continuous x t
  rw [e]
  have hgd : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
    ((hg.differentiable (by simp)) s).hasDerivAt
  have hpd := hasDerivAt_prim hh.continuous
  have a := ((hgd (x + t)).add (hpd (x + t))).comp_const_add x t
  have b := ((hgd (x - t)).sub (hpd (x - t))).comp_const_sub x t
  convert (a.div_const 2).add (b.div_const 2) using 1
  ring

private theorem hasDerivAt_dg (hg : ContDiff ℝ 2 g) (s : ℝ) :
    HasDerivAt (deriv g) (deriv (deriv g) s) s := by
  have : Differentiable ℝ (deriv g) :=
    (hg.iterate_deriv' 1 1 |>.differentiable (by simp))
  exact (this s).hasDerivAt

private theorem hasDerivAt_h (hh : ContDiff ℝ 1 h) (s : ℝ) :
    HasDerivAt h (deriv h s) s :=
  ((hh.differentiable (by simp)) s).hasDerivAt

/-- **Evans §2.4.1, Theorem 1 (ii).** `u_tt = u_xx` on all of `ℝ × ℝ` (in particular on
`ℝ × (0, ∞)`); both sides are iterated derivatives of a `C²` function. -/
theorem dAlembert_wave (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (x t : ℝ) :
    deriv (fun s => deriv (fun r => dAlembert g h x r) s) t =
      deriv (fun y => deriv (fun z => dAlembert g h z t) y) x := by
  have ht : (fun s => deriv (fun r => dAlembert g h x r) s) =
      fun s => (deriv g (x + s) - deriv g (x - s)) / 2 + (h (x + s) + h (x - s)) / 2 :=
    funext fun s => (hasDerivAt_dAlembert_t hg hh x s).deriv
  have hx : (fun y => deriv (fun z => dAlembert g h z t) y) =
      fun y => (deriv g (y + t) + deriv g (y - t)) / 2 + (h (y + t) - h (y - t)) / 2 :=
    funext fun y => (hasDerivAt_dAlembert_x hg hh y t).deriv
  rw [ht, hx]
  have a := ((hasDerivAt_dg hg (x + t)).comp_const_add x t).sub
    ((hasDerivAt_dg hg (x - t)).comp_const_sub x t)
  have b := ((hasDerivAt_h hh (x + t)).comp_const_add x t).add
    ((hasDerivAt_h hh (x - t)).comp_const_sub x t)
  have c := ((hasDerivAt_dg hg (x + t)).comp_add_const x t).add
    ((hasDerivAt_dg hg (x - t)).comp_sub_const x t)
  have d := ((hasDerivAt_h hh (x + t)).comp_add_const x t).sub
    ((hasDerivAt_h hh (x - t)).comp_sub_const x t)
  have A : HasDerivAt
      (fun s => (deriv g (x + s) - deriv g (x - s)) / 2 + (h (x + s) + h (x - s)) / 2)
      ((deriv (deriv g) (x + t) + deriv (deriv g) (x - t)) / 2 +
        (deriv h (x + t) - deriv h (x - t)) / 2) t := by
    convert (a.div_const 2).add (b.div_const 2) using 1
    ring
  have B : HasDerivAt
      (fun y => (deriv g (y + t) + deriv g (y - t)) / 2 + (h (y + t) - h (y - t)) / 2)
      ((deriv (deriv g) (x + t) + deriv (deriv g) (x - t)) / 2 +
        (deriv h (x + t) - deriv h (x - t)) / 2) x := by
    convert (c.div_const 2).add (d.div_const 2) using 1
  rw [A.deriv, B.deriv]

/-- **Evans §2.4.1, Theorem 1 (iii), first limit.** `u(x, t) → g(x⁰)` as `(x, t) → (x⁰, 0)`,
`t > 0`. -/
theorem dAlembert_tendsto (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => dAlembert g h p.1 p.2) (𝓝[{p : ℝ × ℝ | 0 < p.2}] (x₀, 0))
      (𝓝 (g x₀)) := by
  have hc := (dAlembert_contDiff hg hh).continuous
  have := (hc.tendsto (x₀, 0)).mono_left (nhdsWithin_le_nhds (s := {p : ℝ × ℝ | 0 < p.2}))
  have v : dAlembert g h x₀ 0 = g x₀ := by simp [dAlembert]
  simpa [v] using this

/-- **Evans §2.4.1, Theorem 1 (iii), second limit.** `u_t(x, t) → h(x⁰)` as `(x, t) → (x⁰, 0)`,
`t > 0`, where `u_t` is the (everywhere existing) partial derivative in `t`. -/
theorem dAlembert_tendsto_deriv (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => deriv (fun r => dAlembert g h p.1 r) p.2)
      (𝓝[{p : ℝ × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 (h x₀)) := by
  have e : (fun p : ℝ × ℝ => deriv (fun r => dAlembert g h p.1 r) p.2) =
      fun p => (deriv g (p.1 + p.2) - deriv g (p.1 - p.2)) / 2 +
        (h (p.1 + p.2) + h (p.1 - p.2)) / 2 :=
    funext fun p => (hasDerivAt_dAlembert_t hg hh p.1 p.2).deriv
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hc : Continuous fun p : ℝ × ℝ =>
      (deriv g (p.1 + p.2) - deriv g (p.1 - p.2)) / 2 + (h (p.1 + p.2) + h (p.1 - p.2)) / 2 := by
    have := hh.continuous
    fun_prop
  rw [e]
  have := (hc.tendsto (x₀, 0)).mono_left (nhdsWithin_le_nhds (s := {p : ℝ × ℝ | 0 < p.2}))
  simpa [← two_mul, mul_div_cancel_left₀] using this

end PDEBase.Hyperbolic
