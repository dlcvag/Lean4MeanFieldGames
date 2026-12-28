/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BackwardCharacteristicsRateAux

/-!
# Rates for the large-time average of backward characteristics

Theorem 6.17 and Corollary 6.18 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-convextorus.tex`, lines 845–920), following the book's proofs. Both start
from the comparison of the cell constants at `p` and at a nearby `q`
(`compare_effectiveHamiltonian_of_backwardCharacteristic`, display `eq: compare H at different p`):
`H̄(q) - H̄(p) ≥ (q - p) · (ξ(t) - ξ(0)) / t - C / |t|`. Under a second-order expansion of `H̄` at
`p` the choice `q = p + |t|^{-1/2} w / |w|` gives the rate `|t|^{-1/2}` (Theorem 6.17), and when
`H̄` is affine near `p` the choice `q = p + r w / |w|` gives the rate `|t|^{-1}` (Corollary 6.18).
For `-1 ≤ t < 0`, and for the times where the choice of `q` leaves the ball of the expansion,
the bound follows from the bound of the average velocity
(`norm_sub_le_of_backwardCharacteristic`).

## Main results

* `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder`: Theorem 6.17.
* `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_affine`: Corollary 6.18.
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains Asymptotics
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Theorem 6.17** (Tran, `thm: quantitative large time average of backward characteristics`,
`chapter-convextorus.tex`, statement lines 845–854, proof lines 857–881). Let `H` be periodic,
coercive and Tonelli. Assume that `H̄` is twice differentiable at `p`, in the sense of a
second-order Taylor expansion `H̄(q) = H̄(p) + g · (q - p) + ½ A(q - p, q - p) + o(|q - p|²)`; then
`g = DH̄(p)`. Let `v` be a continuous periodic solution of the cell problem at `p` and `ξ` a
backward characteristic of `v`. Then there is `C` with
`|(ξ(t) - ξ(0))/t - DH̄(p)| ≤ C / |t|^{1/2}` for all `t < 0`. The book's `C` depends on `H`, `H̄`
and `p` only, so it is chosen before `v`, `x` and `ξ`; here it may also depend on the expansion
data `g` and `A`, which `H̄` and `p` determine.

The book prints `ξ(t)/t` in place of `(ξ(t) - ξ(0))/t`. That is false for `t` near `0` when
`ξ(0) ≠ 0`, since `|ξ(t)/t|` grows like `|ξ(0)|/|t|`; the proof bounds
`(ξ(t) - ξ(0))/t` (misprint 50 of `paper_registry/misprints/Tran2021.md`). Twice differentiable is
read in the sense of Alexandrov's theorem, which the book invokes (line 840): a second-order
expansion at `p`, weaker than Fréchet differentiability of `DH̄` at `p`. -/
theorem backwardCharacteristic_rate_of_secondOrder {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p g : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (h2 : (fun q => effectiveHamiltonian hH q - effectiveHamiltonian hH p - ⟪g, q - p⟫
      - (1 / 2) * A (q - p) (q - p)) =o[𝓝 p] (fun q => ‖q - p‖ ^ 2)) :
    ∃ C : ℝ, ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
      (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
      IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
      ∀ t : ℝ, t < 0 → ‖t⁻¹ • (ξ t - ξ 0) - g‖ ≤ C / Real.sqrt (-t) := by
  obtain ⟨C0, hC0, hkey⟩ := compare_effectiveHamiltonian_of_backwardCharacteristic hH hT p
  obtain ⟨V, hV⟩ := norm_sub_le_of_backwardCharacteristic hH hT p
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 (h2.def one_pos)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min r 1 / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; have := lt_min hr one_pos; linarith
  have hρr : ρ < r := by rw [hρ]; have := min_le_left r 1; linarith
  have hρ1 : ρ ≤ 1 := by rw [hρ]; have := min_le_right r 1; linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ‖A‖ / 2 + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  -- the expansion of `H̄` at `p`
  have htay : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ ρ →
      effectiveHamiltonian hH (p + e) - effectiveHamiltonian hH p ≤ ⟪g, e⟫ + B * ‖e‖ ^ 2 := by
    intro e he
    have h1 := hrb (y := p + e) (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
    rw [add_sub_cancel_left, Real.norm_eq_abs, one_mul, norm_pow, norm_norm,
      abs_le] at h1
    have h3 : A e e ≤ ‖A‖ * ‖e‖ * ‖e‖ := (le_abs_self _).trans (A.le_opNorm₂ e e)
    have h4 := h1.2
    rw [hB]
    nlinarith [h1.1, h1.2]
  refine ⟨(B + C0) + (max V 0 + ‖g‖) / ρ, fun v x ξ hv hvp hvs hξ t ht => ?_⟩
  have htpos : 0 < -t := by linarith
  have hsq : 0 < Real.sqrt (-t) := Real.sqrt_pos.2 htpos
  have hCnn : 0 ≤ (max V 0 + ‖g‖) / ρ := by positivity
  set w := t⁻¹ • (ξ t - ξ 0) - g with hwdef
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  by_cases hcase : 1 / ρ ^ 2 ≤ -t
  · -- the first case: the point `p + s w / |w|` lies in the ball of the expansion
    set s : ℝ := (Real.sqrt (-t))⁻¹ with hs
    have hspos : 0 < s := inv_pos.2 hsq
    have hs2 : s ^ 2 = (-t)⁻¹ := by
      rw [hs, inv_pow, Real.sq_sqrt htpos.le]
    have hsρ : s ≤ ρ := by
      have h1 : 1 / ρ ≤ Real.sqrt (-t) := by
        apply Real.le_sqrt_of_sq_le
        rw [div_pow, one_pow]; exact hcase
      rw [hs, inv_le_comm₀ hsq hρpos]
      simpa using h1
    set e : EuclideanSpace ℝ (Fin n) := (s / ‖w‖) • w with he
    have hen : ‖e‖ = s := by
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp
    have h1 := hkey v x ξ hv hvp hvs hξ (p + e) (by rw [add_sub_cancel_left, hen]; linarith) t ht
    have h3 := htay e (by rw [hen]; exact hsρ)
    have h4 : ⟪e, w⟫ = s * ‖w‖ := by
      rw [he, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp
    have h5 : ⟪e, w⟫ = ⟪e, t⁻¹ • (ξ t - ξ 0)⟫ - ⟪g, e⟫ := by
      rw [hwdef, inner_sub_right, real_inner_comm g e]
    rw [add_sub_cancel_left] at h1
    have h6 : s * ‖w‖ ≤ (B + C0) * s ^ 2 := by
      have : C0 / (-t) = C0 * s ^ 2 := by rw [hs2]; ring
      rw [hen] at h3
      nlinarith
    have h7 : ‖w‖ ≤ (B + C0) * s := by
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.1 hcon) hspos
      nlinarith
    have h8 : (B + C0) * s ≤ ((B + C0) + (max V 0 + ‖g‖) / ρ) / Real.sqrt (-t) := by
      rw [hs, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by linarith) hsq.le
    exact h7.trans h8
  · -- the second case: `|t|` is bounded, and so is the average velocity
    replace hcase := not_le.1 hcase
    have hsqle : Real.sqrt (-t) ≤ 1 / ρ := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_pow, one_pow]; exact hcase.le
    have hv1 : ‖t⁻¹ • (ξ t - ξ 0)‖ ≤ max V 0 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_neg ht]
      have := hV v x ξ hv hvp hvs hξ t ht
      calc (-t)⁻¹ * ‖ξ t - ξ 0‖ ≤ (-t)⁻¹ * (V * (-t)) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 htpos.le)
        _ = V := by
          have : t ≠ 0 := ht.ne
          field_simp
        _ ≤ max V 0 := le_max_left _ _
    have hw1 : ‖w‖ ≤ max V 0 + ‖g‖ := by
      rw [hwdef]
      exact (norm_sub_le _ _).trans (by linarith)
    have h9 : max V 0 + ‖g‖ ≤ ((max V 0 + ‖g‖) / ρ) / Real.sqrt (-t) := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have : Real.sqrt (-t) * ρ ≤ 1 := by
        calc Real.sqrt (-t) * ρ ≤ 1 / ρ * ρ := mul_le_mul_of_nonneg_right hsqle hρpos.le
          _ = 1 := by field_simp
      nlinarith [le_max_right V 0, norm_nonneg g]
    have h10 : ((max V 0 + ‖g‖) / ρ) / Real.sqrt (-t) ≤
        ((B + C0) + (max V 0 + ‖g‖) / ρ) / Real.sqrt (-t) :=
      div_le_div_of_nonneg_right (by linarith) hsq.le
    exact hw1.trans (h9.trans h10)

/-- **Corollary 6.18** (Tran, `cor: quantitative large time average of backward characteristics`,
`chapter-convextorus.tex`, statement lines 883–892, proof lines 895–918). Let `H` be periodic,
coercive and Tonelli, and assume that `H̄` is affine near `p`: `H̄(q) = H̄(p) + g · (q - p)` on a
ball around `p`, so that `g = DH̄(p)`. Let `v` be a continuous periodic solution of the cell
problem at `p` and `ξ` a backward characteristic of `v`. Then there is `C`, depending on `H`, `H̄`
and `p` only and so chosen before `v`, `x` and `ξ`, with `|(ξ(t) - ξ(0))/t - DH̄(p)| ≤ C / |t|` for
all `t < 0`. The book's "linear in a neighborhood" means affine, as its proof shows.

The book prints `ξ(t)/t` for `x ∈ 𝕋ⁿ`, that is for `x` in the unit cube `[0, 1]ⁿ`. Here `x ∈ ℝⁿ`
is any lift, and the uncentered quotient cannot have a constant independent of `x` over all lifts:
`ξ + k` is a backward characteristic from `x + k` for every `k ∈ ℤⁿ`. The two forms agree: for `x`
in the unit cube they differ by `|ξ(0)/t| ≤ √n/|t|`, and the centered quotient does not change
under integer translations. The proof bounds the centered quotient (lines 899–915). -/
theorem backwardCharacteristic_rate_of_affine {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p g : EuclideanSpace ℝ (Fin n)}
    (haff : ∃ r > 0, ∀ q ∈ ball p r,
      effectiveHamiltonian hH q = effectiveHamiltonian hH p + ⟪g, q - p⟫) :
    ∃ C : ℝ, ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
      (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
      IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
      ∀ t : ℝ, t < 0 → ‖t⁻¹ • (ξ t - ξ 0) - g‖ ≤ C / (-t) := by
  obtain ⟨C0, hC0, hkey⟩ := compare_effectiveHamiltonian_of_backwardCharacteristic hH hT p
  obtain ⟨r, hr, haff⟩ := haff
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min r 1 / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; have := lt_min hr one_pos; linarith
  have hρr : ρ < r := by rw [hρ]; have := min_le_left r 1; linarith
  have hρ1 : ρ ≤ 1 := by rw [hρ]; have := min_le_right r 1; linarith
  refine ⟨C0 / ρ, fun v x ξ hv hvp hvs hξ t ht => ?_⟩
  have htpos : 0 < -t := by linarith
  by_cases hw : t⁻¹ • (ξ t - ξ 0) - g = 0
  · rw [hw, norm_zero]; positivity
  set w := t⁻¹ • (ξ t - ξ 0) - g with hwdef
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set e : EuclideanSpace ℝ (Fin n) := (ρ / ‖w‖) • w with he
  have hen : ‖e‖ = ρ := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  have hq1 : ‖p + e - p‖ ≤ 1 := by rw [add_sub_cancel_left, hen]; exact hρ1
  have hqball : p + e ∈ ball p r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hen]
    exact hρr
  have h1 := hkey v x ξ hv hvp hvs hξ (p + e) hq1 t ht
  rw [haff _ hqball, add_sub_cancel_left] at h1
  have h2 : ⟪e, w⟫ = ρ * ‖w‖ := by
    rw [he, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
  have h3 : ⟪e, w⟫ = ⟪e, t⁻¹ • (ξ t - ξ 0)⟫ - ⟪g, e⟫ := by
    rw [hwdef, inner_sub_right, real_inner_comm g e]
  have h4 : ρ * ‖w‖ ≤ C0 / (-t) := by linarith
  rw [div_right_comm, le_div_iff₀ hρpos, mul_comm]
  exact (le_div_iff₀ htpos).2 (by
    have := h4
    rw [le_div_iff₀ htpos] at this
    nlinarith)

end PDEBase.HamiltonJacobi
