/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifier

/-!
# The terminal value of the half mollification

`main.tex` 2311: for `f` equal to `u_T(x)` for `t > T`, the half mollification with the half kernel
`K_{ξ,τ}` at `(T, x)` is the Euclidean mollification of the lift of `u_T`:
`∫ f̃((T,x) + v) K(v) dv = ∫ ũ_T(x + y) ξ^{-d} ζ̄(y/ξ) dy`, because `∫ ζ̂ = 1` and
`supp ζ̂ ⊆ (0,1)`.
Hence `υ_n(T, ·) = υ_{ξ,τ}(T, ·) + u_T - ζ̄_ξ * u_T = u_T`.

* `torusMollify`: `(ζ̄_ξ * a)(x) = ∫ ã(x + y) ξ^{-d} ζ̄(y/ξ) dy` for `a` on `𝕋ᵈ`;
* `halfMollify_halfKernel_terminal`: the formula;
* `terminal_value_corrected`: `υ_n(T,x) = u_T(x)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The mollification `ζ̄_ξ * a` of a function `a` on the torus, as the Euclidean integral of its
periodic lift: `x ↦ ∫ a([x + y]) ξ^{-d} ζ̄(y/ξ) dy`. -/
def torusMollify (ζx : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : ℝ) (a : UnitAddTorus (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, a (torusQuotient d (x + y)) * ((ξ ^ d)⁻¹ * ζx (ξ⁻¹ • y))

/-- **The terminal value.** -/
theorem halfMollify_halfKernel_terminal {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ}
    {τ ξ : ℝ} (hζt : Function.support ζt ⊆ Ioo 0 1) (hint : ∫ s, ζt s = 1) (hτ : 0 < τ)
    {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ} (uT : UnitAddTorus (Fin d) → ℝ)
    (hf : ∀ q : ℝ × UnitAddTorus (Fin d), T < q.1 → f q = uT q.2)
    (x : EuclideanSpace ℝ (Fin d)) :
    halfMollify (halfKernel ζt ζx τ ξ) f (T, x) = torusMollify ζx ξ uT x := by
  unfold halfMollify torusMollify
  have key : ∀ v : ℝ × EuclideanSpace ℝ (Fin d),
      periodicLift f ((T, x) + v) * halfKernel ζt ζx τ ξ v =
        (τ⁻¹ * ζt (v.1 / τ)) *
          (uT (torusQuotient d (x + v.2)) * ((ξ ^ d)⁻¹ * ζx (ξ⁻¹ • v.2))) := by
    intro v
    by_cases hv : 0 < v.1
    · simp only [periodicLift, Prod.fst_add, Prod.snd_add]
      rw [hf _ (by simp only; linarith)]
      unfold halfKernel
      ring
    · have h0 : ζt (v.1 / τ) = 0 := by
        by_contra h
        have := (hζt h).1
        exact hv ((div_pos_iff_of_pos_right hτ).1 this)
      simp [halfKernel, h0]
  rw [show (fun v : ℝ × EuclideanSpace ℝ (Fin d) =>
      periodicLift f ((T, x) + v) * halfKernel ζt ζx τ ξ v) = fun v => (τ⁻¹ * ζt (v.1 / τ)) *
        (uT (torusQuotient d (x + v.2)) * ((ξ ^ d)⁻¹ * ζx (ξ⁻¹ • v.2))) from funext key,
    Measure.volume_eq_prod,
    integral_prod_mul (fun s : ℝ => τ⁻¹ * ζt (s / τ))
      (fun y : EuclideanSpace ℝ (Fin d) =>
        uT (torusQuotient d (x + y)) * ((ξ ^ d)⁻¹ * ζx (ξ⁻¹ • y)))]
  have h1 : ∫ s : ℝ, τ⁻¹ * ζt (s / τ) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_div, hint, smul_eq_mul, mul_one,
      abs_of_pos hτ, inv_mul_cancel₀ hτ.ne']
  rw [h1, one_mul]

/-- `υ_n(T, x) = υ_{ξ,τ}(T, x) + u_T(x) - (ζ̄_ξ * u_T)(x) = u_T(x)` (`main.tex` 2311, 2315). -/
theorem terminal_value_corrected {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ}
    {τ ξ : ℝ} (hζt : Function.support ζt ⊆ Ioo 0 1) (hint : ∫ s, ζt s = 1) (hτ : 0 < τ)
    {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ} (uT : UnitAddTorus (Fin d) → ℝ)
    (hf : ∀ q : ℝ × UnitAddTorus (Fin d), T < q.1 → f q = uT q.2)
    (x : EuclideanSpace ℝ (Fin d)) :
    halfMollify (halfKernel ζt ζx τ ξ) f (T, x) + uT (torusQuotient d x) -
      torusMollify ζx ξ uT x = uT (torusQuotient d x) := by
  rw [halfMollify_halfKernel_terminal hζt hint hτ uT hf x]
  ring

end

end AnalysisBase.BoundedVariation
