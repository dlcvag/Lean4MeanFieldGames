/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# One-sided time estimate for subsolutions along tent paths: the deterministic core

PROVISIONAL AND UNREVIEWED (see `docs/proposals/GR-RELAX-1.md`, section on `lem:holder`). The
one-sided Hölder estimate in time of Gomes–Ricciardi, `lem:holder` (`final_version.tex`
1676–1727; after Cardaliaguet, *Long time average of first order mean field games and weak KAM
theory*, Lemma 3.3): for a subsolution `-v_t + H(x,∇v) ≤ α` of the Hamilton–Jacobi equation,
`v(s,x) ≤ v(t,x) + C (t-s)^κ (‖α‖_{L^{q'}} + 1)`. The proof integrates the subsolution inequality
along a family of "tent" paths `x_σ(τ) = x + σ h(τ)`, `h(τ) = min(τ-s, t-τ)^ϖ`, and averages over
the parameter `σ`. This file has the parts of the argument that are independent of the measure
theory of the average and of the function class (smooth, or BV with traces):

* `holderVarpi`, `holderKappa`, and the exponent identities: `1/r < ϖ`, `N (q-1) ϖ < 1`,
  `κ = 1 + r'(ϖ - 1) = (1 - N ϖ (q-1))/q > 0` (the paper's `κ`, `ϖ` of 1685–1696);
* `hasDerivAt_path_ge`: the **pointwise path inequality**. If `v` is differentiable at `(τ, x(τ))`
  with `-v_t + H(x, ∇v) ≤ α` there, and `H(y,p) + p(ξ) ≥ -ℓ(y,ξ)` (Fenchel–Young for the
  Lagrangian `ℓ`), then `d/dτ v(τ, x(τ)) ≥ -ℓ(x, x') - α` (1709–1711 of the paper);
* `path_integral_ge`: its integration over `[c, d]`,
  `v(c, x(c)) ≤ v(d, x(d)) + ∫_c^d (ℓ(x, x') + α)`, assuming only continuity of `v ∘ path` on
  `[c,d]` and the differential inequality in the open interval (the tent path has an infinite slope
  at `τ = s` and a kink at the midpoint, so the half-intervals are used);
* `tent_path_ge`: the two halves `[s, m]`, `[m, t]` glued: the estimate
  `v(s,x) ≤ v(t,x) + ∫_s^t (ℓ + α)` along a path that leaves `x` at `s` and returns to it at `t`.

What is **not** here (stated in the proposal): the kinetic bound `∫ ℓ ≤ C (t-s)^κ` (the
integral of `min(τ-s,t-τ)^{(ϖ-1)r'}` and a growth bound `ℓ(x,ξ) ≤ C(1 + |ξ|^{r'})`), the
`α`-term (Hölder and the change of variables `y = x + σ h(τ)` with Jacobian `h(τ)^N`), the
choice of the parameter set so that the paths stay in the box up to the boundary, and the passage
from smooth to BV functions with traces.
-/

set_option autoImplicit false

open Set Filter MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### The exponents of `lem:holder` -/

/-- The path exponent `ϖ = (q + r - 1) / (N (q-1)(r-1) + r q)` (paper 1694). -/
def holderVarpi (N : ℕ) (q r : ℝ) : ℝ := (q + r - 1) / (N * (q - 1) * (r - 1) + r * q)

/-- The Hölder exponent `κ = (r - N (q-1)) / (N (q-1)(r-1) + r q)` (paper 1685). -/
def holderKappa (N : ℕ) (q r : ℝ) : ℝ := (r - N * (q - 1)) / (N * (q - 1) * (r - 1) + r * q)

section Exponents

variable {N : ℕ} {q r : ℝ}

theorem holderDenom_pos (hq : 1 < q) (hr : 1 < r) : 0 < N * (q - 1) * (r - 1) + r * q := by
  have : 0 ≤ (N : ℝ) * (q - 1) * (r - 1) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  nlinarith

/-- `ϖ > 1/r` (under `r > N (q-1)`, `item7`): the kinetic integral of the tent converges. -/
theorem inv_lt_holderVarpi (hq : 1 < q) (hr : 1 < r) (h7 : (N : ℝ) * (q - 1) < r) :
    1 / r < holderVarpi N q r := by
  have hd := holderDenom_pos (N := N) hq hr
  unfold holderVarpi
  rw [div_lt_div_iff₀ (by linarith) hd]
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr h7)]

/-- `N (q-1) ϖ < 1` under `r > N (q-1)` (`item7`): the `α`-term converges. -/
theorem holderVarpi_mul_lt_one (hq : 1 < q) (hr : 1 < r) (h7 : (N : ℝ) * (q - 1) < r) :
    N * (q - 1) * holderVarpi N q r < 1 := by
  have hd := holderDenom_pos (N := N) hq hr
  unfold holderVarpi
  rw [mul_div_assoc', div_lt_one hd]
  nlinarith [mul_pos (sub_pos.mpr hq) (sub_pos.mpr h7), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- `κ = 1 + r' (ϖ - 1)` with `r' = r/(r-1)` (paper 1724, first form). -/
theorem holderKappa_eq_one_add (hq : 1 < q) (hr : 1 < r) :
    holderKappa N q r = 1 + r / (r - 1) * (holderVarpi N q r - 1) := by
  have hd := holderDenom_pos (N := N) hq hr
  have hr1 : r - 1 ≠ 0 := by linarith
  unfold holderKappa holderVarpi
  field_simp
  ring

/-- `κ = (1 - N ϖ (q-1))/q` (paper 1724, second form). -/
theorem holderKappa_eq_div (hq : 1 < q) (hr : 1 < r) :
    holderKappa N q r = (1 - N * holderVarpi N q r * (q - 1)) / q := by
  have hd := holderDenom_pos (N := N) hq hr
  have hq0 : q ≠ 0 := by linarith
  unfold holderKappa holderVarpi
  field_simp
  ring

theorem holderKappa_pos (hq : 1 < q) (hr : 1 < r) (h7 : (N : ℝ) * (q - 1) < r) :
    0 < holderKappa N q r := by
  have hd := holderDenom_pos (N := N) hq hr
  unfold holderKappa
  exact div_pos (by linarith) hd

end Exponents

/-! ### The path inequality -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pointwise path inequality** (paper 1709–1711, after Cardaliaguet's Lemma 3.3). Let
`H(y,p) + p(ξ) ≥ -ℓ(y,ξ)` (Fenchel–Young for the Lagrangian `ℓ`). If `v` has Fréchet derivative
`v'` at `(τ, x τ)`, the path `x` has derivative `x'` at `τ`, and
`-v_t + H(x τ, ∇v) ≤ α` there (with `v_t = v'(1,0)` and `∇v = v' ∘ inr`), then the function
`s ↦ v(s, x s)` has a derivative at `τ` at least `-ℓ(x τ, x') - α`. -/
theorem hasDerivAt_path_ge {H : E → (E →L[ℝ] ℝ) → ℝ} {ℓ : E → E → ℝ}
    (hFY : ∀ y p ξ, -ℓ y ξ ≤ H y p + p ξ) {v : ℝ × E → ℝ} {v' : ℝ × E →L[ℝ] ℝ} {x : ℝ → E}
    {x' : E} {τ α : ℝ} (hv : HasFDerivAt v v' (τ, x τ)) (hx : HasDerivAt x x' τ)
    (hHJ : -(v' (1, 0)) + H (x τ) (v'.comp (ContinuousLinearMap.inr ℝ ℝ E)) ≤ α) :
    HasDerivAt (fun s => v (s, x s)) (v' (1, x')) τ ∧
      -ℓ (x τ) x' - α ≤ v' (1, x') := by
  refine ⟨hv.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk hx), ?_⟩
  have h1 := hFY (x τ) (v'.comp (ContinuousLinearMap.inr ℝ ℝ E)) x'
  have h2 : v' (1, x') = v' (1, 0) + v' (0, x') := by
    rw [← map_add]; simp
  have h3 : (v'.comp (ContinuousLinearMap.inr ℝ ℝ E)) x' = v' (0, x') := by simp
  rw [h3] at h1
  linarith

/-- **Integrated path inequality.** Along a path `x`, differentiable on `(c, d)` with `v ∘ path`
continuous on `[c, d]`, if the subsolution inequality holds at every point of the open interval and
`ℓ(x, x') + α` is integrable, then `v(c, x c) ≤ v(d, x d) + ∫_c^d (ℓ(x, x') + α)`. -/
theorem path_integral_ge {H : E → (E →L[ℝ] ℝ) → ℝ} {ℓ : E → E → ℝ}
    (hFY : ∀ y p ξ, -ℓ y ξ ≤ H y p + p ξ) {v : ℝ × E → ℝ} {x : ℝ → E} {x' : ℝ → E}
    {α : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hcont : ContinuousOn (fun s => v (s, x s)) (Icc c d))
    (hdiff : ∀ τ ∈ Ioo c d, ∃ v' : ℝ × E →L[ℝ] ℝ, HasFDerivAt v v' (τ, x τ) ∧
      HasDerivAt x (x' τ) τ ∧
      -(v' (1, 0)) + H (x τ) (v'.comp (ContinuousLinearMap.inr ℝ ℝ E)) ≤ α τ)
    (hint : IntegrableOn (fun τ => ℓ (x τ) (x' τ) + α τ) (Icc c d)) :
    v (c, x c) ≤ v (d, x d) + ∫ τ in c..d, (ℓ (x τ) (x' τ) + α τ) := by
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a := c) (b := d)
    (g := fun s => -v (s, x s)) (g' := fun τ => -deriv (fun s => v (s, x s)) τ)
    (φ := fun τ => ℓ (x τ) (x' τ) + α τ) hcd hcont.neg ?_ hint ?_
  · have := key; linarith
  · intro τ hτ
    obtain ⟨v', hv, hx, hHJ⟩ := hdiff τ hτ
    obtain ⟨h1, -⟩ := hasDerivAt_path_ge hFY hv hx hHJ
    have := h1.neg
    rw [← h1.deriv] at this
    exact this.hasDerivWithinAt
  · intro τ hτ
    obtain ⟨v', hv, hx, hHJ⟩ := hdiff τ hτ
    obtain ⟨h1, h2⟩ := hasDerivAt_path_ge hFY hv hx hHJ
    simp only [h1.deriv]
    linarith

/-- **The tent path, glued.** Let `v ∘ path` be continuous on `[s, t]`, the path differentiable in
`(s, m)` and `(m, t)` (`m` the midpoint, or any point; the tent has a kink at `m`), and let the
pointwise inequality hold there. Then `v(s, x s) ≤ v(t, x t) + ∫_s^t (ℓ(x, x') + α)`. -/
theorem tent_path_ge {H : E → (E →L[ℝ] ℝ) → ℝ} {ℓ : E → E → ℝ}
    (hFY : ∀ y p ξ, -ℓ y ξ ≤ H y p + p ξ) {v : ℝ × E → ℝ} {x : ℝ → E} {x' : ℝ → E}
    {α : ℝ → ℝ} {s m t : ℝ} (hsm : s ≤ m) (hmt : m ≤ t)
    (hcont : ContinuousOn (fun τ => v (τ, x τ)) (Icc s t))
    (hdiff : ∀ τ ∈ Ioo s t, τ ≠ m → ∃ v' : ℝ × E →L[ℝ] ℝ, HasFDerivAt v v' (τ, x τ) ∧
      HasDerivAt x (x' τ) τ ∧
      -(v' (1, 0)) + H (x τ) (v'.comp (ContinuousLinearMap.inr ℝ ℝ E)) ≤ α τ)
    (hint : IntegrableOn (fun τ => ℓ (x τ) (x' τ) + α τ) (Icc s t)) :
    v (s, x s) ≤ v (t, x t) + ∫ τ in s..t, (ℓ (x τ) (x' τ) + α τ) := by
  have h1 := path_integral_ge hFY hsm (hcont.mono (Icc_subset_Icc le_rfl hmt))
    (fun τ hτ => hdiff τ ⟨hτ.1, hτ.2.trans_le hmt⟩ hτ.2.ne)
    (hint.mono_set (Icc_subset_Icc le_rfl hmt))
  have h2 := path_integral_ge hFY hmt (hcont.mono (Icc_subset_Icc hsm le_rfl))
    (fun τ hτ => hdiff τ ⟨hsm.trans_lt hτ.1, hτ.2⟩ hτ.1.ne')
    (hint.mono_set (Icc_subset_Icc hsm le_rfl))
  have hI1 : IntervalIntegrable (fun τ => ℓ (x τ) (x' τ) + α τ) volume s m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsm).mpr
      (hint.mono_set (Icc_subset_Icc le_rfl hmt))
  have hI2 : IntervalIntegrable (fun τ => ℓ (x τ) (x' τ) + α τ) volume m t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hmt).mpr
      (hint.mono_set (Icc_subset_Icc hsm le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  linarith

end Path

/-! ### The integral of a power of the tent -/

section Tent

/-- **The kinetic integral of the tent.** For `-1 < e` and `s ≤ t`,
`∫_s^t min(τ-s, t-τ)^e dτ = 2 ((t-s)/2)^{e+1}/(e+1)`. With `e = (ϖ-1) r'` (so `e + 1 = κ`, and
`-1 < e` is `ϖ > 1/r`) this is the paper's `(t-s)^{1+r'(ϖ-1)}` (1717). -/
theorem integral_rpow_tent {s t e : ℝ} (hst : s ≤ t) (he : -1 < e) :
    ∫ τ in s..t, (min (τ - s) (t - τ)) ^ e = 2 * (((t - s) / 2) ^ (e + 1) / (e + 1)) := by
  set m : ℝ := (s + t) / 2 with hm
  have hsm : s ≤ m := by rw [hm]; linarith
  have hmt : m ≤ t := by rw [hm]; linarith
  have hpow : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => u ^ e) volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_rpow' he
  have h1 : ∫ τ in s..m, (min (τ - s) (t - τ)) ^ e = ∫ τ in s..m, (τ - s) ^ e := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hsm] at hτ
    rw [min_eq_left (by rw [hm] at hτ; linarith [hτ.2])]
  have h2 : ∫ τ in m..t, (min (τ - s) (t - τ)) ^ e = ∫ τ in m..t, (t - τ) ^ e := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hmt] at hτ
    rw [min_eq_right (by rw [hm] at hτ; linarith [hτ.1])]
  have hI1 : IntervalIntegrable (fun τ => (min (τ - s) (t - τ)) ^ e) volume s m := by
    have hA : IntervalIntegrable (fun τ => (τ - s) ^ e) volume s m := by
      have := (hpow 0 (m - s)).comp_sub_right s
      simpa using this
    refine hA.congr fun τ hτ => ?_
    rw [uIoc_of_le hsm] at hτ
    rw [min_eq_left (by rw [hm] at hτ; linarith [hτ.2])]
  have hI2 : IntervalIntegrable (fun τ => (min (τ - s) (t - τ)) ^ e) volume m t := by
    have hA : IntervalIntegrable (fun τ => (t - τ) ^ e) volume m t := by
      have := (hpow 0 (t - m)).comp_sub_left t
      simpa using this.symm
    refine hA.congr fun τ hτ => ?_
    rw [uIoc_of_le hmt] at hτ
    rw [min_eq_right (by rw [hm] at hτ; linarith [hτ.1])]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, h1, h2,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ e) s,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ e) t,
    integral_rpow (Or.inl he), integral_rpow (Or.inl he)]
  have hpos : 0 < e + 1 := by linarith
  have e1 : m - s = (t - s) / 2 := by rw [hm]; ring
  have e2 : t - m = (t - s) / 2 := by rw [hm]; ring
  rw [sub_self, sub_self, e1, e2, Real.zero_rpow hpos.ne']
  ring

end Tent

end PDEBase.HamiltonJacobi

end
