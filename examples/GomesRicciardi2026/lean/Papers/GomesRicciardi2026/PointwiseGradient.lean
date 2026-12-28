/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ConjugateFacts
import AnalysisBase.Convex.GradientGrowth

/-!
# Growth of `H_p` and of `H^*(x, H_p(x,p))` (`gap:gradient-growth`, 819–825, 2136, 2169)

Record: `docs/proposals/GR-POINTWISE.md`. For `Hypothesis` the paper
uses, without proof, the following consequences of the convexity and the `r`-growth of `H`
(Definition `defmfg` remark, 819–825, and 2169):

* `Hp_norm_le`: `|H_p(x,p)| ≤ C (2^r + 2) (1 + |p|)^{r-1}` (and the form `K (1 + |p|^{r-1})`);
* `Hstar_Hp`: `H^*(x, H_p(x,p)) = H_p(x,p) ⬝ p - H(x,p)` (the identity at 822–824);
* `Hstar_Hp_le`: `H^*(x, H_p(x,p)) ≤ K (1 + |p|^r)` (the bound at 822–825);
* `Hstar_Hp_ge`: `c |p|^r - K₀ ≤ H^*(x, H_p(x,p))` (the lower bound used at 2169 to pass from
  `m H^*(H_p(∇u)) ∈ L¹` to `m |∇u|^r ∈ L¹`).

All constants are independent of `x` in the open box.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- `(1 + y)^s ≤ 2^s (1 + y^s)` for `y, s ≥ 0`. -/
theorem one_add_rpow_le {y s : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (1 + y) ^ s ≤ 2 ^ s * (1 + y ^ s) := by
  have h1 : 1 + y ≤ 2 * max 1 y := by
    rcases le_total 1 y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (1 + y) ^ s ≤ (2 * max 1 y) ^ s :=
        Real.rpow_le_rpow (by linarith) h1 hs
    _ = 2 ^ s * max 1 y ^ s := Real.mul_rpow (by norm_num) (le_max_of_le_left zero_le_one)
    _ ≤ 2 ^ s * (1 + y ^ s) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) s)
        rcases le_total 1 y with h | h
        · rw [max_eq_right h]
          have := Real.rpow_nonneg (zero_le_one' ℝ) s
          linarith [Real.rpow_nonneg hy s]
        · rw [max_eq_left h, Real.one_rpow]
          linarith [Real.rpow_nonneg hy s]

/-- `⟪w, p⟫ ≤ |w| |p|` for the Euclidean norm `vnorm`. -/
theorem dotProduct_le_vnorm_mul (w p : Point N) : w ⬝ p ≤ vnorm w * vnorm p := by
  have := real_inner_le_norm (toE p) (toE w)
  rw [inner_toE, vnorm_eq_norm, vnorm_eq_norm] at *
  simpa [mul_comm] using this

theorem vnorm_nonneg (p : Point N) : 0 ≤ vnorm p := Real.sqrt_nonneg _

/-- The derivative of `H x` on `EuclideanSpace` is the inner product with `H_p`. -/
theorem HE_hasFDerivAt_inner (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (v : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (HE H x) (innerSL ℝ (toE (Hp x (WithLp.ofLp v)))) v := by
  have h := HE_hasFDerivAt hp hx v
  have e : (dotFunctional (Hp x (WithLp.ofLp v))).comp (ofLpCLM N) =
      innerSL ℝ (toE (Hp x (WithLp.ofLp v))) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ofLpCLM_apply, dotFunctional_apply,
      innerSL_apply_apply]
    have : w = toE (WithLp.ofLp w) := rfl
    conv_rhs => rw [this, inner_toE]
    exact dotProduct_comm _ _
  rwa [e] at h

/-- **Growth of the gradient** (`gap:gradient-growth`): `|H_p(x,p)| ≤ C (2^r + 2) (1 + |p|)^{r-1}`
for `x` in the open box. -/
theorem Hp_norm_le (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (p : Point N) :
    vnorm (Hp x p) ≤ C * (2 ^ r + 2) * (1 + vnorm p) ^ (r - 1) := by
  have h := norm_gradient_le_of_growth (HE_strictConvexOn hp hx).convexOn
    (HE_hasFDerivAt_inner hp hx (toE p)) hp.r_gt hp.C_pos
    (fun v => (HE_growth hp hx v).1) (fun v => (HE_growth hp hx v).2)
  rw [vnorm_eq_norm, vnorm_eq_norm]
  exact h

/-- The form `|H_p(x,p)| ≤ K (1 + |p|^{r-1})`. -/
theorem Hp_norm_le' (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (p : Point N) :
    vnorm (Hp x p) ≤ C * (2 ^ r + 2) * 2 ^ (r - 1) * (1 + vnorm p ^ (r - 1)) := by
  have h1 := Hp_norm_le hp hx p
  have h2 := one_add_rpow_le (vnorm_nonneg p) (show 0 ≤ r - 1 by linarith [hp.r_gt])
  have hK : 0 ≤ C * (2 ^ r + 2) := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) r
    have := hp.C_pos
    positivity
  calc vnorm (Hp x p) ≤ C * (2 ^ r + 2) * (1 + vnorm p) ^ (r - 1) := h1
    _ ≤ C * (2 ^ r + 2) * (2 ^ (r - 1) * (1 + vnorm p ^ (r - 1))) :=
        mul_le_mul_of_nonneg_left h2 hK
    _ = _ := by ring

/-- **The identity `H^*(x, H_p(x,p)) = H_p(x,p) ⬝ p - H(x,p)`** (822–824). -/
theorem Hstar_Hp (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (p : Point N) :
    Hstar H x (Hp x p) = Hp x p ⬝ p - H x p := by
  obtain ⟨y, ⟨hy1, hy2, -⟩, -⟩ := Hstar_inverse_gradient hp hx (Hp x p)
  have : y = p := Hp_injective hp hx hy1
  subst this
  rw [hy2, dotProduct_comm]

/-- **Upper bound for the Legendre integrand at the gradient** (822–825):
`H^*(x, H_p(x,p)) ≤ K (1 + |p|^r)`. -/
theorem Hstar_Hp_le (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ boxOpen a b, ∀ p : Point N,
      Hstar H x (Hp x p) ≤ K * (1 + vnorm p ^ r) := by
  have hr := hp.r_gt
  have hC := hp.C_pos
  set K₁ : ℝ := C * (2 ^ r + 2) with hK₁
  have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have hK₁p : 0 < K₁ := by positivity
  refine ⟨K₁ * 2 ^ r + C, by positivity, fun x hx p => ?_⟩
  rw [Hstar_Hp hp hx p]
  have hn := vnorm_nonneg p
  have h1 := dotProduct_le_vnorm_mul (Hp x p) p
  have h2 := Hp_norm_le hp hx p
  have h3 := (hp.H_growth x hx p).1
  have h4 : 0 ≤ C⁻¹ * vnorm p ^ r := mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hn r)
  have h5 : vnorm (Hp x p) * vnorm p ≤ K₁ * (1 + vnorm p) ^ r := by
    have e : (1 + vnorm p) ^ r = (1 + vnorm p) ^ (r - 1) * (1 + vnorm p) := by
      rw [Real.rpow_sub_one (by linarith), div_mul_cancel₀ _ (by linarith)]
    rw [e]
    calc vnorm (Hp x p) * vnorm p ≤ (K₁ * (1 + vnorm p) ^ (r - 1)) * (1 + vnorm p) := by
          refine mul_le_mul h2 (by linarith) hn ?_
          have := Real.rpow_nonneg (show (0 : ℝ) ≤ 1 + vnorm p by linarith) (r - 1)
          positivity
      _ = _ := by ring
  have h6 := one_add_rpow_le hn (show 0 ≤ r by linarith)
  have h7 : K₁ * (1 + vnorm p) ^ r ≤ K₁ * (2 ^ r * (1 + vnorm p ^ r)) :=
    mul_le_mul_of_nonneg_left h6 hK₁p.le
  have h8 := Real.rpow_nonneg hn r
  nlinarith

/-- **Lower bound for the Legendre integrand at the gradient** (2169):
`c |p|^r - K₀ ≤ H^*(x, H_p(x,p))`. -/
theorem Hstar_Hp_ge (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ c K₀ : ℝ, 0 < c ∧ 0 ≤ K₀ ∧ ∀ x ∈ boxOpen a b, ∀ p : Point N,
      c * vnorm p ^ r - K₀ ≤ Hstar H x (Hp x p) := by
  obtain ⟨c, K₀, hc, hK₀, h⟩ := exists_inner_sub_ge_of_growth (EuclideanSpace ℝ (Fin N))
    hp.r_gt hp.C_pos
  refine ⟨c, K₀, hc, hK₀, fun x hx p => ?_⟩
  rw [Hstar_Hp hp hx p]
  have := h (HE H x) (HE_strictConvexOn hp hx).convexOn (fun v => (HE_growth hp hx v).1)
    (fun v => (HE_growth hp hx v).2) (toE p) (toE (Hp x p)) (HE_hasFDerivAt_inner hp hx (toE p))
  rw [← vnorm_eq_norm, inner_toE] at this
  have e : HE H x (toE p) = H x p := rfl
  rw [e] at this
  rw [dotProduct_comm]
  exact this

end GomesRicciardiChallenge
end
