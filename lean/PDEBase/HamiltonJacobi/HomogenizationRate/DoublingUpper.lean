/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.DoublingTests

/-!
# The one-sided doubling estimate

The proof of Theorem 4.37 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 2460–2577) in the form of one estimate for a corrector family:
if `v(ξ, p)` is a family of approximate correctors with error `δ`, `p`-Lipschitz constant `M` and
bound `B`, then `u^ε - u ≤ C (δ + ε^{1-β} M + ε^β + ε B)` on `[0, T]`, where `ρ = ε^β`.

At an interior maximum point of `Ψ` the three tests of `DoublingTests` contradict each other,
because `2K` is larger than the error they accumulate; so the maximum is on the time boundary,
where the initial values give the bound.

## Main declarations

* `PDEBase.HamiltonJacobi.RateData.Valid.upper_bound`
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma norm_inv_smul_le' {n : ℕ} {k m : ℝ} (hk : 0 < k) {v : Eu n} (h : ‖v‖ ≤ k * m) :
    ‖k⁻¹ • v‖ ≤ m := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk]
  exact h

namespace RateData

variable {n : ℕ} {D : RateData n} {γ η t s : ℝ} {x y ξ q : EuclideanSpace ℝ (Fin n)}

/-- At a maximum point with `t, s > 0` the three tests contradict each other. -/
lemma IsMaxPt.not_interior (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) (hη : 0 ≤ η)
    (hγ : 0 ≤ γ) (hγρ : γ ≤ D.ρ) (ht : 0 < t) (hs : 0 < s) : False := by
  have hρ := hD.hρ
  have hα := hD.α_pos
  have hε := hD.hε
  have hΘ0 := hD.Θ_nonneg
  have hΘ1 := hD.Θ_le_one
  have hE := hM.test_E hD ht
  have hC := hM.test_cell hD
  have hU := hM.test_U hD hs
  have he := hM.est_e hD
  have hab := (hM.est_ab hD hη).1
  have hDn := hM.est_D hD hη
  have hαε : D.α = D.ε * D.ρ := rfl
  have hRR := hD.hRR1
  have hρ1 := hD.hρ1
  -- the vectors
  have hv : ‖D.ρ⁻¹ • (x - y)‖ ≤ D.R1 := norm_inv_smul_le' hρ hab
  have hg : ‖D.α⁻¹ • (x - D.ε • ξ)‖ ≤ 2 * D.Lξ :=
    norm_inv_smul_le' hα (by linarith only [he])
  have hd : ‖D.α⁻¹ • (x - y - D.ρ • q)‖ ≤ 2 * D.Θ :=
    norm_inv_smul_le' hα (by linarith only [hDn])
  have hG : ‖γ • ((sqrtPen x)⁻¹ • x)‖ ≤ γ := by
    rw [norm_smul, Real.norm_of_nonneg hγ]
    have := norm_sqrtPen_grad_le x
    nlinarith only [this, hγ]
  set v : Eu n := D.ρ⁻¹ • (x - y) with hvdef
  set g : Eu n := D.α⁻¹ • (x - D.ε • ξ) with hgdef
  set d : Eu n := D.α⁻¹ • (x - y - D.ρ • q) with hddef
  set G : Eu n := γ • ((sqrtPen x)⁻¹ • x) with hGdef
  have hq : q = v - D.ε • d := by
    have h1 : D.ε • d = D.ρ⁻¹ • (x - y - D.ρ • q) := by
      rw [hddef, smul_smul]
      congr 1
      rw [hαε]; field_simp
    rw [h1, hvdef, ← smul_sub, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hεd : ‖(1 + D.ε) • d‖ ≤ 4 * D.Θ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1 : (1 + D.ε) * ‖d‖ ≤ 2 * (2 * D.Θ) :=
      mul_le_mul (by linarith [hD.hε1]) hd (norm_nonneg _) (by norm_num)
    linarith
  have hdiff1 : v + d - q = (1 + D.ε) • d := by
    conv_lhs => rw [hq]
    rw [add_smul, one_smul]; abel
  have hnormq : ‖q‖ ≤ D.R := hM.hq
  have hPy : ‖v + d‖ ≤ D.R := by
    have := norm_add_le v d
    linarith
  -- the cell inequality and the two tests
  have hcL := hD.hcL (v + d) q hPy hnormq
  rw [hdiff1] at hcL
  have hcL' : D.c (v + d) - D.c q ≤ 4 * D.Lc * D.Θ := by
    have := (abs_le.mp hcL).2
    have := mul_le_mul_of_nonneg_left hεd hD.hLc
    linarith
  have hqg : ‖q + g‖ ≤ D.R + 2 * D.Lξ + 3 := by
    have := norm_add_le q g
    linarith
  have hpx : ‖v + g + d + G‖ ≤ D.R + 2 * D.Lξ + 3 := by
    have h1 := norm_add_le (v + g + d) G
    have h2 := norm_add_le (v + g) d
    have h3 := norm_add_le v g
    linarith
  have hdiff2 : v + g + d + G - (q + g) = (1 + D.ε) • d + G := by
    conv_lhs => rw [hq]
    rw [add_smul, one_smul]; abel
  have hdiff2n : ‖v + g + d + G - (q + g)‖ ≤ 4 * D.Θ + γ := by
    rw [hdiff2]
    have := norm_add_le ((1 + D.ε) • d) G
    linarith
  have hξc : ‖ξ - D.ε⁻¹ • x‖ ≤ 2 * D.ρ * D.Lξ := by
    have h1 : x - D.ε • ξ = D.ε • (D.ε⁻¹ • x - ξ) := by
      rw [smul_sub, smul_inv_smul₀ hε.ne']
    have h2 : ‖x - D.ε • ξ‖ = D.ε * ‖ξ - D.ε⁻¹ • x‖ := by
      rw [h1, norm_smul, Real.norm_of_nonneg hε.le, norm_sub_rev]
    have h3 : D.ε * ‖ξ - D.ε⁻¹ • x‖ ≤ D.ε * (2 * D.ρ * D.Lξ) := by
      rw [← h2]; rw [hαε] at he; linarith only [he]
    exact le_of_mul_le_mul_left h3 hε
  have hHL := hD.hHL ξ (D.ε⁻¹ • x) (q + g) (v + g + d + G) hqg hpx
  have hHL' : D.H ξ (q + g) - D.H (D.ε⁻¹ • x) (v + g + d + G) ≤
      D.LH * (2 * D.ρ * D.Lξ + 4 * D.Θ + γ) := by
    have h1 := (abs_le.mp hHL).2
    have h2 : ‖ξ - D.ε⁻¹ • x‖ + ‖q + g - (v + g + d + G)‖ ≤ 2 * D.ρ * D.Lξ + 4 * D.Θ + γ := by
      rw [norm_sub_rev] at hdiff2n
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hD.hLH
    linarith
  -- the contradiction
  have hfinal : 2 * D.K ≤ D.δ + D.LH * (2 * D.ρ * D.Lξ + 4 * D.Θ + γ) + 4 * D.Lc * D.Θ := by
    have hηt : 0 ≤ 2 * η * t := by positivity
    have hηs : 0 ≤ 2 * η * s := by positivity
    linarith only [hE, hU, hC, hHL', hcL', hηt, hηs]
  have hLHγ : D.LH * γ ≤ D.LH * D.ρ := mul_le_mul_of_nonneg_left hγρ hD.hLH
  have hK : D.K = D.δ + D.LH * (2 * D.ρ * D.Lξ + 4 * D.Θ + D.ρ) + 4 * D.Lc * D.Θ + D.ρ := rfl
  have h5 : 0 ≤ D.LH * (2 * D.ρ * D.Lξ) :=
    mul_nonneg hD.hLH (mul_nonneg (by positivity) hD.hLξ)
  have h6 : 0 ≤ D.LH * (4 * D.Θ) := mul_nonneg hD.hLH (by linarith)
  have h7 : 0 ≤ D.Lc * D.Θ := mul_nonneg hD.hLc hΘ0
  have hδ := hD.hδ
  nlinarith only [hfinal, hLHγ, hK, h5, h6, h7, hδ, hρ, mul_nonneg hD.hLH hρ.le]

/-- **The maximum of `Ψ` is bounded by the boundary value.** -/
lemma Valid.max_le (hD : D.Valid) {γ η : ℝ} (hγ : 0 < γ) (hγρ : γ ≤ D.ρ) (hη : 0 < η) :
    ∃ (t s : ℝ) (x y ξ q : EuclideanSpace ℝ (Fin n)), D.IsMaxPt γ η t s x y ξ q ∧
      D.Ψ γ η t s x y ξ q ≤ (D.L + D.C) * (D.ρ * D.R1) + D.ε * D.B := by
  obtain ⟨t, s, x, y, ξ, q, ht, hs, hq, hmax⟩ := hD.exists_max hγ hη
  have hM : D.IsMaxPt γ η t s x y ξ q := ⟨ht, hs, hq, hmax⟩
  refine ⟨t, s, x, y, ξ, q, hM, ?_⟩
  by_cases h0 : t = 0 ∨ s = 0
  · exact hM.boundary_le hD hη.le hγ.le h0
  · exfalso
    push_neg at h0
    exact hM.not_interior hD hη.le hγ.le hγρ (lt_of_le_of_ne ht (Ne.symm h0.1))
      (lt_of_le_of_ne hs (Ne.symm h0.2))

/-- **The one-sided doubling estimate**: for `t₁ ≥ 0` and every `x₁`,
`u^ε(t₁, x₁) - u(t₁, x₁) ≤ (L + C) ρ R₁ + 2 ε B + 2 K t₁`, where `K = δ + L_H (2 ρ L_ξ + 4 Θ + ρ)
+ 4 L_c Θ + ρ` and `Θ = ε M / ρ`. -/
theorem Valid.upper_bound (hD : D.Valid) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (x₁ : EuclideanSpace ℝ (Fin n)) :
    D.uE (t₁, x₁) - D.uu (t₁, x₁) ≤
      (D.L + D.C) * (D.ρ * D.R1) + 2 * D.ε * D.B + 2 * D.K * t₁ := by
  have hρ := hD.hρ
  have hα := hD.α_pos
  have hε := hD.hε
  refine le_of_forall_pos_le_add (fun lam hlam => ?_)
  have hsp := sqrtPen_pos x₁
  set γ : ℝ := min D.ρ (lam / (2 * sqrtPen x₁)) with hγdef
  set η : ℝ := lam / (4 * (1 + t₁ ^ 2)) with hηdef
  have hγ : 0 < γ := lt_min hρ (by positivity)
  have hγρ : γ ≤ D.ρ := min_le_left _ _
  have hη : 0 < η := by positivity
  have hγs : γ * sqrtPen x₁ ≤ lam / 2 := by
    have h1 : γ ≤ lam / (2 * sqrtPen x₁) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hηt : 2 * η * t₁ ^ 2 ≤ lam / 2 := by
    have h1 : η * (1 + t₁ ^ 2) = lam / 4 := by rw [hηdef]; field_simp
    nlinarith [sq_nonneg t₁]
  obtain ⟨t, s, x, y, ξ, q, hM, hΨ⟩ := hD.max_le hγ hγρ hη
  have hε' : D.ε • (D.ε⁻¹ • x₁) = x₁ := smul_inv_smul₀ hε.ne' x₁
  have hcomp := hM.hmax t₁ t₁ x₁ x₁ (D.ε⁻¹ • x₁) 0 ht₁ ht₁ (by simpa using hD.R_pos)
  unfold Ψ Pen at hcomp
  have z1 : ‖x₁ - x₁‖ ^ 2 / (2 * D.ρ) = 0 := by simp
  have z2 : (t₁ - t₁) ^ 2 / (2 * D.ρ) = 0 := by simp
  have z3 : ‖x₁ - D.ε • (D.ε⁻¹ • x₁)‖ ^ 2 / (2 * D.α) = 0 := by rw [hε']; simp
  have z4 : ‖x₁ - x₁ - D.ρ • (0 : Eu n)‖ ^ 2 / (2 * D.α) = 0 := by simp
  have hwB : D.ε * D.w (D.ε⁻¹ • x₁) 0 ≤ D.ε * D.B := by
    have := (abs_le.mp (hD.hw.bdd (D.ε⁻¹ • x₁) 0 (by simpa using hD.R_pos))).2
    exact mul_le_mul_of_nonneg_left this hε.le
  unfold Ψ Pen at hΨ
  linarith only [hcomp, z1, z2, z3, z4, hwB, hΨ, hγs, hηt]

end RateData

end PDEBase.HamiltonJacobi

end
