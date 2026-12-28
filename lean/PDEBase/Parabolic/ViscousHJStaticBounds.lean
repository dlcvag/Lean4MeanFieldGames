/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJStaticDecay
import PDEBase.Parabolic.ViscousHJGlobalSmoothing

/-!
# The static viscous equation: bounds on `D²U` and `D³U` uniform in time

Third file of the packet `S5-EXIST` (plan in `ViscousHJStaticGlobal.lean`).  For the global
discounted solution `U` of `U_t + λ U + H(x, DU) = ε ΔU`, `U(·, 0) = 0`, with `‖DU‖ ≤ R` and
`|U| ≤ h₀ / λ` for all time:

* `‖D²U(x, t)‖ ≤ K₂` for `t ≥ t₁`, with `t₁ = smoothTime n ε C₁`, `K₂ = smoothConst …`
  (`hj_second_derivative_smoothing`: independent of `T`);
* `‖D²(∂_e U(·, t))(x)‖ ≤ K₃` for `t ≥ t₁ + 1`, `‖e‖ ≤ 1`: restart `U` at `t - 1`, re-label the
  qualitative constant of the closed class with `K₂` (`IsClosedHJSolution.rebound`), and apply
  `hj_regularity_positive_time` on a window of length `1`.  The constant `K₃` only depends on
  `n, ε, λ, R, K₂` and the `H`-bounds, not on `t`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- Re-labelling the qualitative bounds of a closed solution. -/
theorem IsClosedHJSolution.rebound {T A0 A1 A2 B0 B1 B2 : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (h0 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖u (x, t)‖ ≤ B0)
    (h1 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖dx1 u x t‖ ≤ B1)
    (h2 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖dx2 u x t‖ ≤ B2) :
    IsClosedHJSolution ε lam H T u B0 B1 B2 :=
  { hu with bound0 := h0, bound1 := h1, bound2 := h2 }

variable {U : Eucl n × ℝ → ℝ}

/-- **Uniform bounds on the second and third derivatives for `t ≥ t₁`.**  Let `U` be a global
solution of `U_t + λ U + H(x, DU) = ε ΔU` with `U(·, 0) = 0`, `λ > 0`, `|U| ≤ h₀ / λ` and
`‖DU‖ ≤ R` for all `t ≥ 0`, `H ∈ C³` bounded.  Then there are `t₁ > 0`, `K₂, K₃ ≥ 0` with
`‖D²U(x, t)‖ ≤ K₂` for `t ≥ t₁` and `‖D²(∂_e U(·, t))(x)‖ ≤ K₃` for `t ≥ t₁ + 1`, `‖e‖ ≤ 1`.
Not in the book. -/
theorem discounted_uniform_bounds (hn : 0 < n) (hε : 0 < ε) (hlam : 0 < lam)
    (hH : IsBoundedHamiltonian 3 H) (hU : IsGlobalHJSolution ε lam H (fun _ => 0) U) {h0 R : ℝ}
    (hbd0 : ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → |U (x, t)| ≤ h0 / lam) (hR : 0 ≤ R)
    (hgrad : ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → ‖gradient (fun y => U (y, t)) x‖ ≤ R) :
    ∃ t1 K2 K3 : ℝ, 0 < t1 ∧ 0 ≤ K2 ∧ 0 ≤ K3 ∧
      (∀ x : Eucl n, ∀ t : ℝ, t1 ≤ t → ‖dx2 U x t‖ ≤ K2) ∧
      (∀ x : Eucl n, ∀ t : ℝ, t1 + 1 ≤ t → ∀ e : Eucl n, ‖e‖ ≤ 1 →
        ‖fderiv ℝ (fderiv ℝ (fun y => dx1 U y t e)) x‖ ≤ K3) := by
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hb⟩ := hH.exists_hamBounds (k := 3) (by norm_num) hR
  have hH2 : ContDiff ℝ 2 (hamF H) := hH.contDiff.of_le (by norm_num)
  set t1 := smoothTime n ε C1 with ht1
  have ht1pos : 0 < t1 := smoothTime_pos hε hC1
  set K2 := smoothConst n ε lam R C1 with hK2
  have hdx1 : ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → ‖dx1 U x t‖ ≤ R := fun x t ht => by
    rw [norm_dx1_eq_gradient]; exact hgrad x t ht
  -- the second derivative
  have hD2 : ∀ x : Eucl n, ∀ t : ℝ, t1 ≤ t → ‖dx2 U x t‖ ≤ K2 := by
    intro x t ht
    have hT : 0 < t + 1 := by linarith
    obtain ⟨A0, A1, A2, hA⟩ := hU.closed (t + 1) hT
    exact hj_second_derivative_smoothing hn hε hlam.le hH2 hb hT hA
      (fun y s hs => hdx1 y s hs.1) x t ⟨ht, by linarith⟩
  have hK20 : 0 ≤ K2 := (norm_nonneg _).trans (hD2 0 t1 le_rfl)
  -- the third derivative
  have hreg : ∃ K3 : ℝ, ∀ w : Eucl n × ℝ → ℝ,
      IsRegularHJSolution ε lam H 1 w (h0 / lam) R K2 → ∀ e : Eucl n, ‖e‖ ≤ 1 →
        ∀ x : Eucl n, ‖dx2 (fun q : Eucl n × ℝ => dx1 w q.1 q.2 e) x 1‖ ≤ K3 := by
    refine ⟨2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * K2 *
        (min 1 (linTime n ε (|lam| + C1 + C2 * (K2 + 1))) / 2) ^ (-(1 / 2 : ℝ)) +
      linBound n ε lam R K2 (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * K2) C1 (C2 * (K2 + 1))
        C1 (C2 * (K2 + 1)) (linTime n ε (|lam| + C1 + C2 * (K2 + 1))), fun w hw e he x => ?_⟩
    exact (hj_regularity_positive_time hn hε hlam.le hH one_pos hw hb hC1 hC2 e he).2.1 1
      ⟨one_pos, le_rfl⟩ |>.2 x
  obtain ⟨K3, hK3⟩ := hreg
  have hD3 : ∀ x : Eucl n, ∀ t : ℝ, t1 + 1 ≤ t → ∀ e : Eucl n, ‖e‖ ≤ 1 →
      ‖fderiv ℝ (fderiv ℝ (fun y => dx1 U y t e)) x‖ ≤ K3 := by
    intro x t ht e he
    have ht0 : t1 ≤ t - 1 := by linarith
    have ht0' : 0 ≤ t - 1 := by linarith
    obtain ⟨A0, A1, A2, hA⟩ := hU.closed t (by linarith)
    have hs := hA.shift0 ht0' (by linarith)
    have hT1 : t - (t - 1) = 1 := by ring
    rw [hT1] at hs
    have hs' : IsClosedHJSolution ε lam H 1 (fun p => U (p.1, (t - 1) + p.2)) (h0 / lam) R K2 :=
      hs.rebound (fun y s hs => by
        rw [Real.norm_eq_abs]; exact hbd0 y (t - 1 + s) (by linarith [hs.1]))
        (fun y s hs => hdx1 y (t - 1 + s) (by linarith [hs.1]))
        (fun y s hs => hD2 y (t - 1 + s) (by linarith [hs.1]))
    have := hK3 (fun p => U (p.1, (t - 1) + p.2)) hs'.toRegular e he x
    have e1 : t - 1 + 1 = t := by ring
    have e2 : ‖fderiv ℝ (fderiv ℝ (fun y => dx1 U y (t - 1 + 1) e)) x‖ ≤ K3 := this
    rwa [e1] at e2
  have hK30 : 0 ≤ K3 := (norm_nonneg _).trans (hD3 0 (t1 + 1) le_rfl 0 (by simp))
  exact ⟨t1, K2, K3, ht1pos, hK20, hK30, hD2, hD3⟩

end PDEBase.Parabolic

end
