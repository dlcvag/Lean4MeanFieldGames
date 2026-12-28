/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.DoublingSetup

/-!
# Estimates at the maximum of the doubled auxiliary function

At a maximum point `(t, s, x, y, ξ, q)` of `Ψ` (`RateData.IsMaxPt`) the penalties are small, as in
the proof of Theorem 4.37 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 2460–2577):

* `‖x - εξ‖ ≤ 2 α L_ξ`,
* `‖x - y‖, |t - s| ≤ ρ R₁` (the claim `|x̂ - ŷ| + |t̂ - ŝ| ≤ C ε^β`),
* `‖x - y - ρ q‖ ≤ 2 α Θ` with `Θ = ε M / ρ`,
* if `t = 0` or `s = 0` then `Ψ ≤ (L + C) ρ R₁ + ε B`.

## Main declarations

* `PDEBase.HamiltonJacobi.RateData.IsMaxPt`
* `PDEBase.HamiltonJacobi.RateData.IsMaxPt.est_e`, `est_ab`, `est_D`, `boundary_le`
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace RateData

variable {n : ℕ} {D : RateData n} {γ η t s : ℝ} {x y ξ q : EuclideanSpace ℝ (Fin n)}

/-- `(t, s, x, y, ξ, q)` is a maximum point of `Ψ` over `t, s ≥ 0`, `‖q‖ ≤ R`. -/
structure IsMaxPt (D : RateData n) (γ η t s : ℝ) (x y ξ q : EuclideanSpace ℝ (Fin n)) : Prop where
  ht : 0 ≤ t
  hs : 0 ≤ s
  hq : ‖q‖ ≤ D.R
  hmax : ∀ (t' s' : ℝ) (x' y' ξ' q' : EuclideanSpace ℝ (Fin n)), 0 ≤ t' → 0 ≤ s' → ‖q'‖ ≤ D.R →
    D.Ψ γ η t' s' x' y' ξ' q' ≤ D.Ψ γ η t s x y ξ q

/-- `‖x - εξ‖ ≤ 2 α L_ξ`. -/
lemma IsMaxPt.est_e (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) :
    ‖x - D.ε • ξ‖ ≤ 2 * D.α * D.Lξ := by
  have hε := hD.hε
  have hα := hD.α_pos
  set ξ' : Eu n := D.ε⁻¹ • x with hξ'
  have h1 := hM.hmax t s x y ξ' q hM.ht hM.hs hM.hq
  have hxξ' : D.ε • ξ' = x := by rw [hξ', smul_inv_smul₀ hε.ne']
  have z : ‖x - D.ε • ξ'‖ ^ 2 / (2 * D.α) = 0 := by rw [hxξ']; simp
  unfold Ψ Pen at h1
  have hw : |D.w ξ' q - D.w ξ q| ≤ D.Lξ * ‖ξ' - ξ‖ := by
    have := hD.hw.lip ξ' ξ q q hM.hq hM.hq
    simpa using this
  have hnorm : D.ε * ‖ξ' - ξ‖ = ‖x - D.ε • ξ‖ := by
    rw [← hxξ', ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]
  set e := ‖x - D.ε • ξ‖ with he
  have h2 : e ^ 2 / (2 * D.α) ≤ D.ε * (D.w ξ' q - D.w ξ q) := by linarith only [h1, z]
  have h3 : D.ε * (D.w ξ' q - D.w ξ q) ≤ D.Lξ * e := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hε.le
    have e1 : D.ε * (D.Lξ * ‖ξ' - ξ‖) = D.Lξ * e := by rw [← hnorm]; ring
    linarith only [this, e1]
  have h4 : e ^ 2 ≤ 2 * D.α * (D.Lξ * e) := by
    have := h2.trans h3
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  by_contra hcon
  push_neg at hcon
  have : 0 ≤ 2 * D.α * D.Lξ := by have := hD.hLξ; positivity
  nlinarith only [h4, hcon, this]

/-- The core inequality of the doubling: the penalties are bounded by the Lipschitz constants. -/
lemma IsMaxPt.est_core (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) (hη : 0 ≤ η) :
    ‖x - y‖ ^ 2 / (2 * D.ρ) + (t - s) ^ 2 / (2 * D.ρ) + ‖x - D.ε • ξ‖ ^ 2 / (2 * D.α) ≤
      D.C * |t - s| + D.L * ‖x - y‖ + D.Lξ * ‖x - D.ε • ξ‖ + D.ε * D.M * D.R := by
  have hε := hD.hε
  have hρ := hD.hρ
  have hα := hD.α_pos
  have hKn := hD.K_nonneg
  have hR := hD.R_pos
  set ξ' : Eu n := D.ε⁻¹ • x with hξ'
  have hxξ' : D.ε • ξ' = x := by rw [hξ', smul_inv_smul₀ hε.ne']
  have hnorm : D.ε * ‖ξ' - ξ‖ = ‖x - D.ε • ξ‖ := by
    rw [← hxξ', ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]
  have hw : |D.w ξ' 0 - D.w ξ q| ≤ D.Lξ * ‖ξ' - ξ‖ + D.M * ‖(0 : Eu n) - q‖ :=
    hD.hw.lip ξ' ξ 0 q (by simpa using hR) hM.hq
  have hwε : D.ε * (D.w ξ' 0 - D.w ξ q) ≤ D.Lξ * ‖x - D.ε • ξ‖ + D.ε * D.M * D.R := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hε.le
    have h2 : D.M * ‖(0 : Eu n) - q‖ ≤ D.M * D.R := by
      rw [zero_sub, norm_neg]; exact mul_le_mul_of_nonneg_left hM.hq hD.hM
    have h3 : D.ε * (D.M * ‖(0 : Eu n) - q‖) ≤ D.ε * (D.M * D.R) :=
      mul_le_mul_of_nonneg_left h2 hε.le
    have e1 : D.ε * (D.Lξ * ‖ξ' - ξ‖ + D.M * ‖(0 : Eu n) - q‖) =
        D.Lξ * ‖x - D.ε • ξ‖ + D.ε * (D.M * ‖(0 : Eu n) - q‖) := by rw [← hnorm]; ring
    linarith only [h1, h3, e1]
  -- the competitor with `τ = min t s`
  have key : ∀ τ : ℝ, 0 ≤ τ → τ ≤ t → τ ≤ s → (t - τ) + |τ - s| = |t - s| →
      ‖x - y‖ ^ 2 / (2 * D.ρ) + (t - s) ^ 2 / (2 * D.ρ) + ‖x - D.ε • ξ‖ ^ 2 / (2 * D.α) ≤
        D.C * |t - s| + D.L * ‖x - y‖ + D.Lξ * ‖x - D.ε • ξ‖ + D.ε * D.M * D.R := by
    intro τ hτ0 hτt hτs hsum
    have h1 := hM.hmax τ τ x x ξ' 0 hτ0 hτ0 (by simpa using hR)
    unfold Ψ Pen at h1
    have z1 : ‖x - x‖ ^ 2 / (2 * D.ρ) = 0 := by simp
    have z2 : (τ - τ) ^ 2 / (2 * D.ρ) = 0 := by simp
    have z3 : ‖x - D.ε • ξ'‖ ^ 2 / (2 * D.α) = 0 := by rw [hxξ']; simp
    have z4 : ‖x - x - D.ρ • (0 : Eu n)‖ ^ 2 / (2 * D.α) = 0 := by simp
    have hE := hD.hlipE t hM.ht τ hτ0 x x
    have hU := hD.hlipU τ hτ0 s hM.hs x y
    simp only [sub_self, norm_zero, mul_zero, zero_add] at hE
    rw [abs_of_nonneg (by linarith : 0 ≤ t - τ)] at hE
    have hK1 : D.K * (τ + τ) ≤ D.K * (t + s) :=
      mul_le_mul_of_nonneg_left (by linarith) hKn
    have hK2 : η * (τ ^ 2 + τ ^ 2) ≤ η * (t ^ 2 + s ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hη
      have a1 : τ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hτ0 hτt 2
      have a2 : τ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hτ0 hτs 2
      linarith
    have hEu := (abs_le.mp hE).2
    have hUu := (abs_le.mp hU).2
    have hCs : D.C * (t - τ) + D.C * |τ - s| = D.C * |t - s| := by rw [← hsum]; ring
    have hD0 : 0 ≤ ‖x - y - D.ρ • q‖ ^ 2 / (2 * D.α) := by positivity
    linarith only [h1, z1, z2, z3, z4, hK1, hK2, hEu, hUu, hwε, hCs, hD0]
  rcases le_total t s with h | h
  · exact key t hM.ht le_rfl h (by rw [sub_self, zero_add])
  · exact key s hM.hs h le_rfl
      (by rw [sub_self, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr h)])

/-- **The bound `|x̂ - ŷ| + |t̂ - ŝ| ≤ C ε^β`** of the book. -/
lemma IsMaxPt.est_ab (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) (hη : 0 ≤ η) :
    ‖x - y‖ ≤ D.ρ * D.R1 ∧ |t - s| ≤ D.ρ * D.R1 := by
  have hρ := hD.hρ
  have hα := hD.α_pos
  have hcore := hM.est_core hD hη
  set a := ‖x - y‖ with ha
  set b := |t - s| with hb
  set e := ‖x - D.ε • ξ‖ with he
  have hsq : (t - s) ^ 2 = b ^ 2 := (sq_abs _).symm
  have hLe : D.Lξ * e - e ^ 2 / (2 * D.α) ≤ D.α * D.Lξ ^ 2 / 2 := by
    rw [← sub_nonneg]
    have : D.α * D.Lξ ^ 2 / 2 - (D.Lξ * e - e ^ 2 / (2 * D.α)) = (e - D.α * D.Lξ) ^ 2 /
        (2 * D.α) := by
      field_simp; ring
    rw [this]; positivity
  have hαρ : D.α ≤ D.ρ := by
    unfold α; nlinarith [hD.hε1, hD.hρ]
  have hMR : D.ε * D.M * D.R ≤ D.ρ := hD.hsmall
  have hX : (a ^ 2 + b ^ 2) / (2 * D.ρ) ≤ D.C * b + D.L * a + D.ρ / 2 + D.ρ := by
    have e1 : a ^ 2 / (2 * D.ρ) + (t - s) ^ 2 / (2 * D.ρ) = (a ^ 2 + b ^ 2) / (2 * D.ρ) := by
      rw [hsq]; ring
    have : D.α * D.Lξ ^ 2 / 2 ≤ D.ρ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hD.hLξsmall hρ.le
      unfold α; nlinarith only [h1]
    linarith only [hcore, e1, hLe, this, hMR]
  rw [div_le_iff₀ (by positivity)] at hX
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have hLn := hD.hL; have hCn := hD.hC
  have hN : D.L ^ 2 + D.C ^ 2 + 3 ≤ (D.L + D.C + 2) ^ 2 := by nlinarith
  have hsum : (a - D.ρ * D.L) ^ 2 + (b - D.ρ * D.C) ^ 2 ≤ (D.ρ * (D.L + D.C + 2)) ^ 2 := by
    have h2 : (a - D.ρ * D.L) ^ 2 + (b - D.ρ * D.C) ^ 2 ≤ D.ρ ^ 2 * (D.L ^ 2 + D.C ^ 2 + 3) := by
      nlinarith only [hX, hρ]
    calc _ ≤ _ := h2
      _ ≤ D.ρ ^ 2 * (D.L + D.C + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by ring
  have hR1 : D.R1 = 2 * D.L + 2 * D.C + 2 := rfl
  have hρN : 0 ≤ D.ρ * (D.L + D.C + 2) := by positivity
  constructor
  · by_contra hcon
    push_neg at hcon
    have : D.ρ * (D.L + D.C + 2) < a - D.ρ * D.L := by
      rw [hR1] at hcon; nlinarith only [hcon, hρ, hCn]
    nlinarith only [hsum, this, hρN, sq_nonneg (b - D.ρ * D.C)]
  · by_contra hcon
    push_neg at hcon
    have : D.ρ * (D.L + D.C + 2) < b - D.ρ * D.C := by
      rw [hR1] at hcon; nlinarith only [hcon, hρ, hLn]
    nlinarith only [hsum, this, hρN, sq_nonneg (a - D.ρ * D.L)]

/-- `‖x - y - ρ q‖ ≤ 2 α Θ`. -/
lemma IsMaxPt.est_D (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) (hη : 0 ≤ η) :
    ‖x - y - D.ρ • q‖ ≤ 2 * D.α * D.Θ := by
  have hε := hD.hε
  have hρ := hD.hρ
  have hα := hD.α_pos
  have hab := (hM.est_ab hD hη).1
  set q' : Eu n := D.ρ⁻¹ • (x - y) with hq'
  have hρq : D.ρ • q' = x - y := by rw [hq', smul_inv_smul₀ hρ.ne']
  have hq'R : ‖q'‖ ≤ D.R := by
    rw [hq', norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
    have h1 : ‖x - y‖ / D.ρ ≤ D.R1 := by
      rw [div_le_iff₀ hρ]; linarith
    have h2 : D.R1 ≤ D.R := by linarith [hD.hRR1]
    calc D.ρ⁻¹ * ‖x - y‖ = ‖x - y‖ / D.ρ := by ring
      _ ≤ D.R := h1.trans h2
  have h1 := hM.hmax t s x y ξ q' hM.ht hM.hs hq'R
  have z : ‖x - y - D.ρ • q'‖ ^ 2 / (2 * D.α) = 0 := by rw [hρq]; simp
  unfold Ψ Pen at h1
  have hw : |D.w ξ q' - D.w ξ q| ≤ D.M * ‖q' - q‖ := by
    have := hD.hw.lip ξ ξ q' q hq'R hM.hq
    simpa using this
  have hnorm : D.ρ * ‖q' - q‖ = ‖x - y - D.ρ • q‖ := by
    rw [← hρq, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le]
  set Dn := ‖x - y - D.ρ • q‖ with hDn
  have h2 : Dn ^ 2 / (2 * D.α) ≤ D.ε * (D.w ξ q' - D.w ξ q) := by linarith only [h1, z]
  have h3 : D.ε * (D.w ξ q' - D.w ξ q) ≤ D.Θ * Dn := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hε.le
    have e : D.Θ * Dn = D.ε * (D.M * ‖q' - q‖) := by
      unfold Θ; rw [← hnorm]; field_simp
    linarith only [this, e]
  have h4 : Dn ^ 2 ≤ 2 * D.α * (D.Θ * Dn) := by
    have := h2.trans h3
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  by_contra hcon
  push_neg at hcon
  have : 0 ≤ 2 * D.α * D.Θ := by have := hD.Θ_nonneg; positivity
  nlinarith only [h4, hcon, this]

/-- On the time boundary the maximum is small: if `t = 0` or `s = 0`, then
`Ψ ≤ (L + C) ρ R₁ + ε B`. -/
lemma IsMaxPt.boundary_le (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) (hη : 0 ≤ η)
    (hγ : 0 ≤ γ) (h0 : t = 0 ∨ s = 0) :
    D.Ψ γ η t s x y ξ q ≤ (D.L + D.C) * (D.ρ * D.R1) + D.ε * D.B := by
  have hε := hD.hε
  obtain ⟨hab, hb⟩ := hM.est_ab hD hη
  have hPen := Pen_nonneg hD hγ hη hM.ht hM.hs x y ξ q
  have hwB : -(D.ε * D.B) ≤ D.ε * D.w ξ q := by
    have := (abs_le.mp (hD.hw.bdd ξ q hM.hq)).1
    nlinarith
  have hLa : D.L * ‖x - y‖ ≤ D.L * (D.ρ * D.R1) := mul_le_mul_of_nonneg_left hab hD.hL
  have hCb : D.C * |t - s| ≤ D.C * (D.ρ * D.R1) := mul_le_mul_of_nonneg_left hb hD.hC
  unfold Ψ
  rcases h0 with h0 | h0
  · subst h0
    have h1 := hD.hlipE 0 le_rfl 0 le_rfl x y
    rw [sub_self, abs_zero, mul_zero, add_zero] at h1
    have h4 := hD.hlipU 0 le_rfl s hM.hs y y
    rw [hD.hinit y, sub_self, norm_zero, mul_zero, zero_add] at h4
    have := (abs_le.mp h1).2
    have := (abs_le.mp h4).2
    linarith
  · subst h0
    have h1 := hD.hlipE 0 le_rfl 0 le_rfl x y
    rw [sub_self, abs_zero, mul_zero, add_zero] at h1
    have h2 := hD.hlipE t hM.ht 0 le_rfl x x
    rw [sub_self, norm_zero, mul_zero, zero_add] at h2
    have := (abs_le.mp h1).2
    have := (abs_le.mp h2).2
    rw [hD.hinit y]
    linarith

end RateData

end PDEBase.HamiltonJacobi

end
