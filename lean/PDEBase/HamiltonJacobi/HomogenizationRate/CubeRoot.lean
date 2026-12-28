/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.Glue
import PDEBase.HamiltonJacobi.HomogenizationRate.Discounted

/-!
# The rate `ε^{1/3}` of Capuzzo-Dolcetta and Ishii

Theorem 4.37 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 2386–2408 and 2460–2577), from the doubling estimate for the
discounted correctors `v^λ`, `λ = ε^{1/3}` (Lemma 4.38, with error `K λ`, `p`-Lipschitz constant
`C / λ`). The choice `λ = ρ = ε^{1/3}` makes `δ`, `ε M / ρ`, `ρ` and `ε B` all `O(ε^{1/3})`.

For `ε` larger than a constant the estimate is trivial, from the time Lipschitz bound of `u^ε`
and `u` and the common initial value. This replaces the book's modification of `H` outside the
ball of the gradients, and the assumption that `ε` is small.

## Main declarations

* `PDEBase.HamiltonJacobi.rate_cube_root`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma rpow_third_cube {ε : ℝ} (hε : 0 < ε) : (ε ^ ((1 : ℝ) / 3)) ^ 3 = ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  norm_num

/-- Boundedness of the range, as a bound on the absolute value. -/
lemma exists_abs_bound_of_isBounded_range {n : ℕ} {u₀ : Eu n → ℝ}
    (hu₀b : Bornology.IsBounded (Set.range u₀)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |u₀ x| ≤ M := by
  obtain ⟨M, hM⟩ := hu₀b.subset_closedBall (0 : ℝ)
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have := hM ⟨x, rfl⟩
  simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

-- The final assembly combines several long estimates in one proof, which needs more than
-- the default heartbeats to elaborate.
set_option maxHeartbeats 400000 in
/-- **Tran, Theorem 4.37**: the rate `ε^{1/3}`. -/
theorem rate_cube_root {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hC1 : ContDiff ℝ 1 (Function.uncurry H))
    {u₀ : Eu n → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    {uE : ℝ → ℝ × Eu n → ℝ} {u : ℝ × Eu n → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hstrip : ∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε))
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |uE ε (t, x) - u (t, x)| ≤ C * ε ^ ((1 : ℝ) / 3) := by
  obtain ⟨M0, hM00, hM0⟩ := exists_abs_bound_of_isBounded_range hu₀b
  obtain ⟨L, C, hL, hC, hlipE, hlipU⟩ :=
    exists_uniform_lipschitz_of_strips hH hu₀L ⟨M0, hM0⟩ hsol hinit hstrip hu hu_init hu_strip
  set R : ℝ := 2 * L + 2 * C + 4 with hR
  obtain ⟨K0, G, Cp, B0, hK0, hG, hCp, hB0, hfam⟩ := exists_discounted_corrector_family hH hC1 R
  obtain ⟨LH, Lc, hLH, hLc, hHL, hcL⟩ := exists_lipschitz_constants hH hC1 R (R + 2 * G + 3)
  set N0 : ℝ := Cp * R + G + 2 with hN0
  have hRpos : 0 ≤ R := by rw [hR]; positivity
  have hN0pos : 0 < N0 := by rw [hN0]; positivity
  set K1 : ℝ := K0 + LH * (2 * G + 4 * Cp + 1) + 4 * Lc * Cp + 1 with hK1
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  refine ⟨(L + C) * (2 * L + 2 * C + 2) + 2 * B0 + 2 * K1 * T + 2 * C * T * N0, ?_⟩
  intro ε hε t ht x
  have ht0 := ht.1
  have htT := ht.2
  set lam : ℝ := ε ^ ((1 : ℝ) / 3) with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hε _
  have hl3 : lam ^ 3 = ε := rpow_third_cube hε
  have hCfin : 0 ≤ (L + C) * (2 * L + 2 * C + 2) + 2 * B0 + 2 * K1 * T + 2 * C * T * N0 := by
    positivity
  by_cases hsm : lam ≤ 1 / N0
  · -- the main case
    have hlN : lam * N0 ≤ 1 := by
      have := (le_div_iff₀ hN0pos).mp hsm
      exact this
    have hN02 : 2 ≤ N0 := by rw [hN0]; nlinarith [mul_nonneg hCp hRpos]
    have hlam1 : lam ≤ 1 := by nlinarith
    have hε1 : ε ≤ 1 := by
      rw [← hl3]; exact pow_le_one₀ hlam0.le hlam1
    have hCpR : Cp * R ≤ N0 := by rw [hN0]; linarith
    have hsmall : ε * (Cp / lam) * R ≤ lam := by
      have e : ε * (Cp / lam) * R = Cp * R * lam ^ 2 := by rw [← hl3]; field_simp
      rw [e]
      have h1 : Cp * R * lam ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hCp hRpos]
    have hLξsmall : ε * G ^ 2 ≤ 1 := by
      have h1 : lam * G ≤ 1 := by
        have : G ≤ N0 := by rw [hN0]; nlinarith [mul_nonneg hCp hRpos]
        nlinarith
      have h2 : (lam * G) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hlam0.le hG]
      have e : ε * G ^ 2 = lam * (lam * G) ^ 2 := by rw [← hl3]; ring
      rw [e]
      calc lam * (lam * G) ^ 2 ≤ 1 * 1 :=
            mul_le_mul hlam1 h2 (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have key := rate_bound_of_family hH (uE := uE ε) (u := u) (ε := ε) (ρ := lam)
      (δ := K0 * lam) (Lξ := G) (M := Cp / lam) (B := B0 / lam) (R := R) (LH := LH) (Lc := Lc)
      (L := L) (C := C) (M0 := M0) hε hε1 hlam0 hlam1 (by positivity) hG (by positivity)
      (by positivity) hLH hLc hL hC hM00 (by rw [hR]; linarith) hsmall hLξsmall
      (hfam lam hlam0 hlam1) hHL hcL (hsol ε hε) hu (hlipE ε hε) hlipU
      (fun x => by rw [hinit ε hε x]; exact hM0 x)
      (fun x => by rw [hu_init x, hinit ε hε x]) t ht0 x
    have e1 : ε * (Cp / lam) / lam = Cp * lam := by rw [← hl3]; field_simp
    have e2 : 2 * ε * (B0 / lam) = 2 * B0 * lam ^ 2 := by rw [← hl3]; field_simp
    rw [e1, e2] at key
    have e3 : K0 * lam + LH * (2 * lam * G + 4 * (Cp * lam) + lam) + 4 * Lc * (Cp * lam) + lam =
        lam * K1 := by rw [hK1]; ring
    rw [e3] at key
    have hl2 : lam ^ 2 ≤ lam := by nlinarith
    have h1 : B0 * lam ^ 2 ≤ B0 * lam := mul_le_mul_of_nonneg_left hl2 hB0
    have h2 : K1 * t ≤ K1 * T := mul_le_mul_of_nonneg_left htT hK1pos
    have h3 : lam * (K1 * t) ≤ lam * (K1 * T) := mul_le_mul_of_nonneg_left h2 hlam0.le
    have h4 : 0 ≤ 2 * C * T * N0 * lam := by positivity
    calc |uE ε (t, x) - u (t, x)|
        ≤ (L + C) * (lam * (2 * L + 2 * C + 2)) + 2 * B0 * lam ^ 2 + 2 * (lam * K1) * t := key
      _ ≤ ((L + C) * (2 * L + 2 * C + 2) + 2 * B0 + 2 * K1 * T + 2 * C * T * N0) * lam := by
          linarith only [key, h1, h3, h4]
  · -- `ε` large: the trivial bound
    push_neg at hsm
    have hlN : 1 < lam * N0 := by
      have := (div_lt_iff₀ hN0pos).mp hsm
      exact this
    have hE := hlipE ε hε t ht0 0 le_rfl x x
    have hU := hlipU t ht0 0 le_rfl x x
    simp only [sub_self, norm_zero, mul_zero, zero_add, sub_zero] at hE hU
    rw [abs_of_nonneg ht0] at hE hU
    have hi : uE ε (0, x) = u (0, x) := by rw [hinit ε hε x, hu_init x]
    have h1 : |uE ε (t, x) - u (t, x)| ≤ C * t + C * t := by
      have h2 : |uE ε (t, x) - u (t, x)| ≤
          |uE ε (t, x) - uE ε (0, x)| + |u (0, x) - u (t, x)| := by
        have := abs_add_le (uE ε (t, x) - uE ε (0, x)) (u (0, x) - u (t, x))
        have e : uE ε (t, x) - uE ε (0, x) + (u (0, x) - u (t, x)) = uE ε (t, x) - u (t, x) := by
          rw [hi]; ring
        rwa [e] at this
      rw [abs_sub_comm (u (0, x)) (u (t, x))] at h2
      linarith
    have h5 : C * t ≤ C * T := mul_le_mul_of_nonneg_left htT hC
    have h6 : 2 * C * T ≤ 2 * C * T * (lam * N0) := by
      have : 0 ≤ 2 * C * T := by positivity
      nlinarith
    have h7 : 0 ≤ (L + C) * (2 * L + 2 * C + 2) + 2 * B0 + 2 * K1 * T := by positivity
    calc |uE ε (t, x) - u (t, x)| ≤ 2 * C * T := by linarith
      _ ≤ 2 * C * T * (lam * N0) := h6
      _ ≤ _ := by linarith only [mul_nonneg h7 hlam0.le]

end PDEBase.HamiltonJacobi

end
