/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BoxHolderTimePath

/-!
# Exponent identities of Gomes–Ricciardi

Record: `docs/proposals/GR-P1.md`. The conjugate exponent `n' = n/(n-1)` (paper 540),
the flux exponent `β = qr/(qr-q+1)` of `prop_regM` and `duality` (917, 959, 1110), and the exponents
`κ`, `ϖ` of the one-sided Hölder estimate `lem:holder` (1685–1696), with the identities the paper
uses between them.

## Main results

* `conjExp`, `fluxExp`: the exponents; `holderKappa`, `holderVarpi` are the library's.
* `fluxExp_eq_conjExp_mul`: `β = r' q / (r' + q - 1)` (959).
* `one_lt_fluxExp`, `fluxExp_lt`: `1 < β < q`.
* `holderKappa_eq_one_add`, `holderKappa_eq_div`: the two expressions of `κ` (1724).
-/

namespace Papers.GomesRicciardi2026

/-- The conjugate exponent `n' = n/(n-1)` (paper 540), meaningful for `1 < n`. -/
noncomputable def conjExp (n : ℝ) : ℝ := n / (n - 1)

/-- The flux exponent `β = qr/(qr-q+1)` (paper 917, 1110). -/
noncomputable def fluxExp (q r : ℝ) : ℝ := q * r / (q * r - q + 1)

/-! The exponents `κ = (r - N(q-1)) / (N(q-1)(r-1) + rq)` and `ϖ = (q+r-1) / (N(q-1)(r-1) + rq)`
of `lem:holder` (1685, 1694) are the library's `PDEBase.HamiltonJacobi.holderKappa` and
`PDEBase.HamiltonJacobi.holderVarpi`, made available here under their short names, with the
library's facts `holderDenom_pos`, `holderKappa_eq_div` and `holderKappa_pos`. -/

export PDEBase.HamiltonJacobi (holderKappa holderVarpi holderDenom_pos holderKappa_eq_div
  holderKappa_pos)

section Exponents

variable {n q r : ℝ}

theorem conjExp_pos (hn : 1 < n) : 0 < conjExp n := div_pos (by linarith) (by linarith)

theorem one_lt_conjExp (hn : 1 < n) : 1 < conjExp n := by
  unfold conjExp
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- `1/n + 1/n' = 1`. -/
theorem inv_add_inv_conjExp (hn : 1 < n) : n⁻¹ + (conjExp n)⁻¹ = 1 := by
  have h : n - 1 ≠ 0 := by linarith
  have h0 : n ≠ 0 := by linarith
  unfold conjExp
  field_simp
  ring

/-- `n` and `n'` are Hölder conjugate in Mathlib's sense. -/
theorem holderConjugate_conjExp (hn : 1 < n) : Real.HolderConjugate n (conjExp n) :=
  Real.HolderConjugate.conjExponent hn

/-- `n'' = n`. -/
theorem conjExp_conjExp (hn : 1 < n) : conjExp (conjExp n) = n := by
  have h : n - 1 ≠ 0 := by linarith
  have h0 : n ≠ 0 := by linarith
  have h1 : conjExp n - 1 ≠ 0 := by
    have := one_lt_conjExp hn
    linarith
  unfold conjExp at *
  field_simp
  ring

/-- The denominator `qr - q + 1 = (q-1)(r-1) + r` is positive. -/
theorem fluxDenom_pos (hq : 1 < q) (hr : 1 < r) : 0 < q * r - q + 1 := by
  nlinarith

/-- `1 < β` (needs only `q > 1`). -/
theorem one_lt_fluxExp (hq : 1 < q) (hr : 1 < r) : 1 < fluxExp q r := by
  unfold fluxExp
  rw [lt_div_iff₀ (fluxDenom_pos hq hr)]
  linarith

/-- `β < q`: the paper's observation "we always have `q > β`" (1092). -/
theorem fluxExp_lt (hq : 1 < q) (hr : 1 < r) : fluxExp q r < q := by
  unfold fluxExp
  rw [div_lt_iff₀ (fluxDenom_pos hq hr)]
  have h0 : 0 < q := by linarith
  nlinarith [mul_pos (mul_pos h0 (sub_pos.2 hq)) (sub_pos.2 hr)]

/-- `β = r' q / (r' + q - 1)` (paper 959). -/
theorem fluxExp_eq_conjExp_mul (hq : 1 < q) (hr : 1 < r) :
    fluxExp q r = conjExp r * q / (conjExp r + q - 1) := by
  have h : r - 1 ≠ 0 := by linarith
  have h2 : r + (q - 1) * (r - 1) ≠ 0 := by nlinarith
  have h3 : q * r - q + 1 = r + (q - 1) * (r - 1) := by ring
  have h4 : conjExp r + q - 1 = (r + (q - 1) * (r - 1)) / (r - 1) := by
    unfold conjExp
    field_simp
    ring
  rw [h4]
  unfold fluxExp conjExp
  rw [h3]
  field_simp

/-- The conjugate of the flux exponent is `β' = q' r = qr/(q-1)`. -/
theorem conjExp_fluxExp (hq : 1 < q) (hr : 1 < r) : conjExp (fluxExp q r) = q * r / (q - 1) := by
  have hd := fluxDenom_pos hq hr
  have h : q - 1 ≠ 0 := by linarith
  have h1 : fluxExp q r - 1 = (q - 1) / (q * r - q + 1) := by
    unfold fluxExp
    field_simp
    ring
  unfold conjExp
  rw [h1]
  unfold fluxExp
  field_simp

end Exponents

section Holder

variable {N : ℕ} {q r : ℝ}

/-- `κ = 1 + r'(ϖ - 1)` (paper 1724), with the conjugate exponent written `r'`. -/
theorem holderKappa_eq_one_add (hq : 1 < q) (hr : 1 < r) :
    holderKappa N q r = 1 + conjExp r * (holderVarpi N q r - 1) :=
  PDEBase.HamiltonJacobi.holderKappa_eq_one_add hq hr

/-- `1/r < ϖ` when `r > N(q-1)` (the lower end of the interval at 1696). -/
theorem inv_lt_holderVarpi (hq : 1 < q) (hr : 1 < r) (h7 : (N : ℝ) * (q - 1) < r) :
    r⁻¹ < holderVarpi N q r := by
  simpa only [one_div] using PDEBase.HamiltonJacobi.inv_lt_holderVarpi (N := N) hq hr h7

end Holder

end Papers.GomesRicciardi2026
