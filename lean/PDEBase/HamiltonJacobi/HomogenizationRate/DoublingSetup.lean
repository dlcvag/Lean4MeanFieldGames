/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.Family
import PDEBase.HamiltonJacobi.HomogenizationRate.DoublingTools

/-!
# The auxiliary function of the doubling argument

Theorems 4.37 and 4.40 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 2375–2700) maximise
`u^ε(x,t) - u(y,s) - ε v(x/ε, (x-y)/ε^β) - (|x-y|² + |t-s|²)/(2 ε^β) - K(t+s)`, and double the
variables again in `x` to test the cell problem. Here both steps are one maximisation over
`(t, s, x, y, ξ, q)`, where `ξ` stands for `x/ε` and `q` for `(x-y)/ρ`, with `ρ = ε^β`: the
penalties `‖x - εξ‖²/(2α)` and `‖x - y - ρ q‖²/(2α)` with the small fixed `α = ερ` replace the
limit `α → 0` of the book. The terms `γ √(1+‖x‖²)` and `η (t² + s²)` give a maximum.

This file defines the data, the function `Ψ` and shows that `Ψ` has a maximum over
`t, s ≥ 0`, `‖q‖ ≤ R`.

## Main declarations

* `PDEBase.HamiltonJacobi.RateData`, `PDEBase.HamiltonJacobi.RateData.Valid`
* `PDEBase.HamiltonJacobi.RateData.Ψ`
* `PDEBase.HamiltonJacobi.RateData.exists_max`
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The data of the doubling argument: a Hamiltonian `H`, an effective Hamiltonian `c`, a corrector
family `w`, the solutions `uE` of the oscillating and `uu` of the effective equation, the
parameters `ε` and `ρ`, and the constants. -/
structure RateData (n : ℕ) where
  /-- The Hamiltonian. -/
  H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  /-- The effective Hamiltonian. -/
  c : EuclideanSpace ℝ (Fin n) → ℝ
  /-- The corrector family `w(ξ, p)`. -/
  w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  /-- The solution of the oscillating equation. -/
  uE : ℝ × EuclideanSpace ℝ (Fin n) → ℝ
  /-- The solution of the effective equation. -/
  uu : ℝ × EuclideanSpace ℝ (Fin n) → ℝ
  /-- The oscillation parameter. -/
  ε : ℝ
  /-- The doubling parameter, `ε^β` in the book. -/
  ρ : ℝ
  /-- The error of the correctors. -/
  δ : ℝ
  /-- The Lipschitz constant of the correctors in `ξ`. -/
  Lξ : ℝ
  /-- The Lipschitz constant of the correctors in `p`. -/
  M : ℝ
  /-- The bound of the correctors. -/
  B : ℝ
  /-- The radius of the ball of the gradients. -/
  R : ℝ
  /-- The Lipschitz constant of `H`. -/
  LH : ℝ
  /-- The Lipschitz constant of `c`. -/
  Lc : ℝ
  /-- The space Lipschitz constant of `uE` and `uu`. -/
  L : ℝ
  /-- The time Lipschitz constant of `uE` and `uu`. -/
  C : ℝ
  /-- The bound of the initial value. -/
  M0 : ℝ

/-- The space of the variables `(t, s, x, y, ξ, q)`. -/
abbrev RateX (n : ℕ) := ℝ × ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

namespace RateData

variable {n : ℕ} (D : RateData n)

/-- The small parameter `α = ε ρ` of the second doubling. -/
def α : ℝ := D.ε * D.ρ

/-- The ratio `Θ = ε M / ρ`, the book's `ε^{1-β} M`. -/
def Θ : ℝ := D.ε * D.M / D.ρ

/-- The bound `R₁` of `‖x - y‖ / ρ` and `|t - s| / ρ` at a maximum. -/
def R1 : ℝ := 2 * D.L + 2 * D.C + 2

/-- The constant `K` of the term `K (t + s)`. -/
def K : ℝ := D.δ + D.LH * (2 * D.ρ * D.Lξ + 4 * D.Θ + D.ρ) + 4 * D.Lc * D.Θ + D.ρ

/-- The penalty of `Ψ`. -/
def Pen (γ η t s : ℝ) (x y ξ q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - y‖ ^ 2 / (2 * D.ρ) + (t - s) ^ 2 / (2 * D.ρ) + ‖x - D.ε • ξ‖ ^ 2 / (2 * D.α) +
    ‖x - y - D.ρ • q‖ ^ 2 / (2 * D.α) + D.K * (t + s) + γ * sqrtPen x + η * (t ^ 2 + s ^ 2)

/-- **The auxiliary function** of the doubling argument. -/
def Ψ (γ η t s : ℝ) (x y ξ q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  D.uE (t, x) - D.uu (s, y) - D.ε * D.w ξ q - D.Pen γ η t s x y ξ q

/-- The hypotheses of the doubling argument. -/
structure Valid : Prop where
  hε : 0 < D.ε
  hε1 : D.ε ≤ 1
  hρ : 0 < D.ρ
  hρ1 : D.ρ ≤ 1
  hδ : 0 ≤ D.δ
  hLξ : 0 ≤ D.Lξ
  hM : 0 ≤ D.M
  hB : 0 ≤ D.B
  hLH : 0 ≤ D.LH
  hLc : 0 ≤ D.Lc
  hL : 0 ≤ D.L
  hC : 0 ≤ D.C
  hM0 : 0 ≤ D.M0
  hRR1 : D.R1 + 2 ≤ D.R
  hsmall : D.ε * D.M * D.R ≤ D.ρ
  hLξsmall : D.ε * D.Lξ ^ 2 ≤ 1
  hw : IsCorrectorFamily D.H D.c D.R D.δ D.Lξ D.M D.B D.w
  hHL : ∀ y y' A A' : EuclideanSpace ℝ (Fin n),
    ‖A‖ ≤ D.R + 2 * D.Lξ + 3 → ‖A'‖ ≤ D.R + 2 * D.Lξ + 3 →
      |D.H y A - D.H y' A'| ≤ D.LH * (‖y - y'‖ + ‖A - A'‖)
  hcL : ∀ A A' : EuclideanSpace ℝ (Fin n), ‖A‖ ≤ D.R → ‖A'‖ ≤ D.R →
    |D.c A - D.c A'| ≤ D.Lc * ‖A - A'‖
  hsub : IsViscositySubsolution (Ioi (0 : ℝ))
    (fun _ x ℓ => D.H (D.ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
    D.uE
  hsup : IsViscositySupersolution (Ioi (0 : ℝ))
    (fun _ _ ℓ => D.c ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) D.uu
  hlipE : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin n),
    |D.uE (t, x) - D.uE (s, y)| ≤ D.L * ‖x - y‖ + D.C * |t - s|
  hlipU : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin n),
    |D.uu (t, x) - D.uu (s, y)| ≤ D.L * ‖x - y‖ + D.C * |t - s|
  hbd : ∀ x : EuclideanSpace ℝ (Fin n), |D.uE (0, x)| ≤ D.M0
  hinit : ∀ x : EuclideanSpace ℝ (Fin n), D.uu (0, x) = D.uE (0, x)

variable {D}

lemma Valid.α_pos (hD : D.Valid) : 0 < D.α := mul_pos hD.hε hD.hρ

lemma Valid.Θ_nonneg (hD : D.Valid) : 0 ≤ D.Θ :=
  div_nonneg (mul_nonneg hD.hε.le hD.hM) hD.hρ.le

lemma Valid.K_nonneg (hD : D.Valid) : 0 ≤ D.K := by
  have h1 := hD.Θ_nonneg
  unfold K
  have := hD.hδ; have := hD.hLH; have := hD.hLc; have := hD.hρ; have := hD.hLξ
  positivity

lemma Valid.K_pos (hD : D.Valid) : 0 < D.K := by
  have h1 := hD.Θ_nonneg
  unfold K
  have := hD.hδ; have := hD.hLH; have := hD.hLc; have := hD.hρ; have := hD.hLξ
  positivity

lemma Valid.Θ_le_one (hD : D.Valid) : D.Θ ≤ 1 := by
  unfold Θ
  rw [div_le_one hD.hρ]
  have h1 : 0 ≤ D.ε * D.M := mul_nonneg hD.hε.le hD.hM
  have h2 : 2 ≤ D.R := by
    have : 0 ≤ D.R1 := by unfold R1; have := hD.hL; have := hD.hC; positivity
    linarith [hD.hRR1]
  nlinarith [hD.hsmall]

lemma Valid.R1_nonneg (hD : D.Valid) : 0 ≤ D.R1 := by
  unfold R1; have := hD.hL; have := hD.hC; positivity

lemma Valid.R_pos (hD : D.Valid) : 0 ≤ D.R := by
  have := hD.R1_nonneg; linarith [hD.hRR1]

lemma Pen_nonneg (hD : D.Valid) {γ η t s : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (x y ξ q : EuclideanSpace ℝ (Fin n)) : 0 ≤ D.Pen γ η t s x y ξ q := by
  have hα := hD.α_pos
  have hρ := hD.hρ
  have hK := hD.K_nonneg
  unfold Pen
  have := sqrtPen_pos x
  positivity

lemma continuousOn_of_lip {n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin n),
      |f (t, x) - f (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) :
    ContinuousOn f {z | 0 ≤ z.1} := by
  rw [Metric.continuousOn_iff]
  intro b hb e he
  refine ⟨e / (L + C + 1), by positivity, fun a ha hab => ?_⟩
  have h1 : |f a - f b| ≤ L * ‖a.2 - b.2‖ + C * |a.1 - b.1| := by
    simpa using h a.1 ha b.1 hb a.2 b.2
  have hd1 : |a.1 - b.1| ≤ dist a b := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : ‖a.2 - b.2‖ ≤ dist a b := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have h3 : (L + C + 1) * dist a b < e := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hab
  rw [Real.dist_eq]
  have := dist_nonneg (x := a) (y := b)
  nlinarith [mul_le_mul_of_nonneg_left hd1 hC, mul_le_mul_of_nonneg_left hd2 hL]

lemma continuousOn_corrector {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {R δ Lξ M B : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsCorrectorFamily H c R δ Lξ M B w) (hL : 0 ≤ Lξ) (hM : 0 ≤ M) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => w z.1 z.2)
      {z | ‖z.2‖ ≤ R} := by
  rw [Metric.continuousOn_iff]
  intro b hb e he
  refine ⟨e / (Lξ + M + 1), by positivity, fun a ha hab => ?_⟩
  have h1 : |w a.1 a.2 - w b.1 b.2| ≤ Lξ * ‖a.1 - b.1‖ + M * ‖a.2 - b.2‖ :=
    hw.lip a.1 b.1 a.2 b.2 ha hb
  have hd1 : ‖a.1 - b.1‖ ≤ dist a b := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : ‖a.2 - b.2‖ ≤ dist a b := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have h3 : (Lξ + M + 1) * dist a b < e := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hab
  rw [Real.dist_eq]
  have := dist_nonneg (x := a) (y := b)
  nlinarith [mul_le_mul_of_nonneg_left hd1 hL, mul_le_mul_of_nonneg_left hd2 hM]

lemma abs_le_one_add_of_sq_div {v k A : ℝ} (hk : 0 < k) (h : v ^ 2 / (2 * k) ≤ A) :
    v ≤ 1 + 2 * k * A := by
  rw [div_le_iff₀ (by positivity)] at h
  nlinarith [sq_nonneg (v - 1)]

/-- The superlevel sets of `Ψ` over `t, s ≥ 0`, `‖q‖ ≤ R` are bounded. -/
lemma Valid.bounded_superlevel (hD : D.Valid) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ r : ℝ, ∀ (t s : ℝ) (x y ξ q : EuclideanSpace ℝ (Fin n)), 0 ≤ t → 0 ≤ s → ‖q‖ ≤ D.R →
      D.Ψ γ η 0 0 0 0 0 0 ≤ D.Ψ γ η t s x y ξ q →
        t ≤ r ∧ s ≤ r ∧ ‖x‖ ≤ r ∧ ‖y‖ ≤ r ∧ ‖ξ‖ ≤ r ∧ ‖q‖ ≤ r := by
  have hε := hD.hε
  have hρ := hD.hρ
  have hα := hD.α_pos
  have hC := hD.hC
  have hB := hD.hB
  have hM0 := hD.hM0
  have hR := hD.R_pos
  set A : ℝ := 2 * D.M0 + 2 * D.ε * D.B + γ with hA
  have hA0 : 0 ≤ A := by positivity
  set T1 : ℝ := 1 + 4 * (A + D.C ^ 2 / η) / η with hT1
  have hT10 : 1 ≤ T1 := by
    have : 0 ≤ 4 * (A + D.C ^ 2 / η) / η := by positivity
    linarith
  set A2 : ℝ := A + D.C * T1 with hA2
  have hA20 : 0 ≤ A2 := by positivity
  refine ⟨T1 + A2 / γ + (A2 / γ + 1 + 2 * D.ρ * A2) + (A2 / γ + 1 + 2 * D.α * A2) / D.ε + D.R,
    ?_⟩
  intro t s x y ξ q ht hs hq hle
  -- bounds on the pieces of `Ψ`
  have hEup : D.uE (t, x) ≤ D.M0 + D.C * t := by
    have h1 := hD.hlipE t ht 0 le_rfl x x
    have h2 := hD.hbd x
    simp only [sub_self, norm_zero, mul_zero, zero_add, sub_zero] at h1
    rw [abs_of_nonneg ht] at h1
    have := (abs_le.mp h1).2
    have := (abs_le.mp h2).2
    linarith
  have hUlow : -D.M0 - D.C * s ≤ D.uu (s, y) := by
    have h1 := hD.hlipU s hs 0 le_rfl y y
    have h2 := hD.hbd y
    rw [hD.hinit y] at h1
    simp only [sub_self, norm_zero, mul_zero, zero_add, sub_zero] at h1
    rw [abs_of_nonneg hs] at h1
    have := (abs_le.mp h1).1
    have := (abs_le.mp h2).1
    linarith
  have hwB : -(D.ε * D.B) ≤ D.ε * D.w ξ q := by
    have := (abs_le.mp (hD.hw.bdd ξ q hq)).1
    nlinarith
  have hwB0 : D.ε * D.w 0 0 ≤ D.ε * D.B := by
    have := (abs_le.mp (hD.hw.bdd 0 0 (by simpa using hR))).2
    exact mul_le_mul_of_nonneg_left this hε.le
  have hΨ0 : D.Ψ γ η 0 0 0 0 0 0 = D.uE (0, 0) - D.uu (0, 0) - D.ε * D.w 0 0 - γ := by
    unfold Ψ Pen
    have h1 : sqrtPen (0 : EuclideanSpace ℝ (Fin n)) = 1 := by simp [sqrtPen]
    simp [h1]
  have hdiff : D.uE (0, 0) - D.uu (0, 0) = 0 := by rw [hD.hinit]; ring
  have hPen : D.Pen γ η t s x y ξ q ≤ A + D.C * (t + s) := by
    have h := hle
    rw [hΨ0] at h
    unfold Ψ at h
    linarith
  -- each term of the penalty is nonnegative
  have p1 : 0 ≤ ‖x - y‖ ^ 2 / (2 * D.ρ) := by positivity
  have p2 : 0 ≤ (t - s) ^ 2 / (2 * D.ρ) := by positivity
  have p3 : 0 ≤ ‖x - D.ε • ξ‖ ^ 2 / (2 * D.α) := by positivity
  have p4 : 0 ≤ ‖x - y - D.ρ • q‖ ^ 2 / (2 * D.α) := by positivity
  have p5 : 0 ≤ D.K * (t + s) := mul_nonneg hD.K_nonneg (by linarith)
  have hsp := sqrtPen_pos x
  have p6 : 0 ≤ γ * sqrtPen x := by positivity
  have p7 : 0 ≤ η * (t ^ 2 + s ^ 2) := by positivity
  have hPenEq : D.Pen γ η t s x y ξ q = ‖x - y‖ ^ 2 / (2 * D.ρ) + (t - s) ^ 2 / (2 * D.ρ) +
      ‖x - D.ε • ξ‖ ^ 2 / (2 * D.α) + ‖x - y - D.ρ • q‖ ^ 2 / (2 * D.α) + D.K * (t + s) +
      γ * sqrtPen x + η * (t ^ 2 + s ^ 2) := rfl
  -- the time bound
  have hτ : t + s ≤ T1 := by
    have h7 : η * (t ^ 2 + s ^ 2) ≤ A + D.C * (t + s) := by
      linarith only [hPen, hPenEq, p1, p2, p3, p4, p5, p6]
    have hτ2 : η * (t + s) ^ 2 / 2 ≤ A + D.C * (t + s) := by
      nlinarith only [h7, mul_nonneg hη.le (sq_nonneg (t - s))]
    have hamgm : D.C * (t + s) ≤ η * (t + s) ^ 2 / 4 + D.C ^ 2 / η := by
      rw [← sub_nonneg]
      have : η * (t + s) ^ 2 / 4 + D.C ^ 2 / η - D.C * (t + s) =
          (η * (t + s) / 2 - D.C) ^ 2 / η := by
        field_simp; ring
      rw [this]; positivity
    have h4 : (t + s) ^ 2 ≤ 4 * (A + D.C ^ 2 / η) / η := by
      rw [le_div_iff₀ hη]; linarith only [hτ2, hamgm]
    nlinarith only [sq_nonneg (t + s - 1), h4, hT1]
  have hPen2 : D.Pen γ η t s x y ξ q ≤ A2 := by
    have : D.C * (t + s) ≤ D.C * T1 := mul_le_mul_of_nonneg_left hτ hC
    linarith
  have hx : ‖x‖ ≤ A2 / γ := by
    have h6 : γ * sqrtPen x ≤ A2 := by linarith
    have := norm_le_sqrtPen x
    rw [le_div_iff₀ hγ]
    nlinarith
  have hxy : ‖x - y‖ ≤ 1 + 2 * D.ρ * A2 :=
    abs_le_one_add_of_sq_div hρ (by linarith)
  have hxξ : ‖x - D.ε • ξ‖ ≤ 1 + 2 * D.α * A2 :=
    abs_le_one_add_of_sq_div hα (by linarith)
  have hy : ‖y‖ ≤ A2 / γ + (1 + 2 * D.ρ * A2) := by
    have : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have := norm_sub_le x (x - y)
      simpa using this
    linarith
  have hξ : ‖ξ‖ ≤ (A2 / γ + 1 + 2 * D.α * A2) / D.ε := by
    rw [le_div_iff₀ hε]
    have h1 : ‖D.ε • ξ‖ ≤ ‖x‖ + ‖x - D.ε • ξ‖ := by
      have := norm_sub_le x (x - D.ε • ξ)
      simpa using this
    rw [norm_smul, Real.norm_of_nonneg hε.le] at h1
    linarith only [h1, hx, hxξ, mul_comm D.ε ‖ξ‖]
  have hAγ : 0 ≤ A2 / γ := by positivity
  have hρA : 0 ≤ 2 * D.ρ * A2 := by positivity
  have hαA : 0 ≤ 2 * D.α * A2 := by positivity
  have hξ0 : 0 ≤ (A2 / γ + 1 + 2 * D.α * A2) / D.ε := by positivity
  have hy0 : 0 ≤ A2 / γ + 1 + 2 * D.ρ * A2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hτ, hs, hAγ, hy0, hξ0, hR, hT10]
  · linarith only [hτ, ht, hAγ, hy0, hξ0, hR, hT10]
  · linarith only [hx, hAγ, hy0, hξ0, hR, hT10]
  · linarith only [hy, hAγ, hy0, hξ0, hR, hT10]
  · linarith only [hξ, hAγ, hy0, hξ0, hR, hT10]
  · linarith only [hq, hAγ, hy0, hξ0, hR, hT10]

/-- **The maximum of `Ψ`**: for every `γ, η > 0`, `Ψ` has a maximum over `t, s ≥ 0`,
`‖q‖ ≤ R`. -/
theorem Valid.exists_max (hD : D.Valid) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ (t s : ℝ) (x y ξ q : EuclideanSpace ℝ (Fin n)), 0 ≤ t ∧ 0 ≤ s ∧ ‖q‖ ≤ D.R ∧
      ∀ (t' s' : ℝ) (x' y' ξ' q' : EuclideanSpace ℝ (Fin n)), 0 ≤ t' → 0 ≤ s' → ‖q'‖ ≤ D.R →
        D.Ψ γ η t' s' x' y' ξ' q' ≤ D.Ψ γ η t s x y ξ q := by
  obtain ⟨r, hr⟩ := hD.bounded_superlevel hγ hη
  set f : RateX n → ℝ := fun z =>
    D.Ψ γ η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 with hf
  set S : Set (RateX n) := {z | 0 ≤ z.1} ∩ ({z | 0 ≤ z.2.1} ∩ {z | ‖z.2.2.2.2.2‖ ≤ D.R}) with hS
  have hSc : IsClosed S :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le (by fun_prop) continuous_const))
  have hEc : ContinuousOn (fun z : RateX n => D.uE (z.1, z.2.2.1)) S := by
    have h := continuousOn_of_lip hD.hL hD.hC hD.hlipE
    exact h.comp (by fun_prop : Continuous fun z : RateX n => (z.1, z.2.2.1)).continuousOn
      (fun z hz => hz.1)
  have hUc : ContinuousOn (fun z : RateX n => D.uu (z.2.1, z.2.2.2.1)) S := by
    have h := continuousOn_of_lip hD.hL hD.hC hD.hlipU
    exact h.comp (by fun_prop : Continuous fun z : RateX n => (z.2.1, z.2.2.2.1)).continuousOn
      (fun z hz => hz.2.1)
  have hWc : ContinuousOn (fun z : RateX n => D.w z.2.2.2.2.1 z.2.2.2.2.2) S := by
    have h := continuousOn_corrector hD.hw hD.hLξ hD.hM
    exact h.comp
        (by fun_prop : Continuous fun z : RateX n => (z.2.2.2.2.1, z.2.2.2.2.2)).continuousOn
      (fun z hz => hz.2.2)
  have hPc : Continuous (fun z : RateX n => D.Pen γ η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
      z.2.2.2.2.2) := by
    have hs : Continuous (fun x : EuclideanSpace ℝ (Fin n) => sqrtPen x) :=
      contDiff_sqrtPen.continuous
    unfold Pen
    fun_prop
  have hfc : ContinuousOn f S := by
    exact ((hEc.sub hUc).sub (continuousOn_const.mul hWc)).sub hPc.continuousOn
  set z0 : RateX n := (0, 0, 0, 0, 0, 0) with hz0
  have hz0S : z0 ∈ S :=
    ⟨by simp [hz0], by simp [hz0], by simpa [hz0] using hD.R_pos⟩
  set S' : Set (RateX n) := S ∩ f ⁻¹' Ici (f z0) with hS'
  have hS'c : IsClosed S' := hfc.preimage_isClosed_of_isClosed hSc isClosed_Ici
  have hS'sub : S' ⊆ closedBall (0 : RateX n) r := by
    rintro ⟨t, s, x, y, ξ, q⟩ ⟨⟨ht, hs, hq⟩, hle⟩
    have := hr t s x y ξ q ht hs hq hle
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg ht]; exact this.1
    · rw [abs_of_nonneg hs]; exact this.2.1
    · exact this.2.2.1
    · exact this.2.2.2.1
    · exact this.2.2.2.2.1
    · exact this.2.2.2.2.2
  have hcomp : IsCompact S' := (isCompact_closedBall (0 : RateX n) r).of_isClosed_subset hS'c hS'sub
  have hz0S' : z0 ∈ S' := ⟨hz0S, (show f z0 ∈ Ici (f z0) from Set.mem_Ici.mpr le_rfl)⟩
  obtain ⟨z, hzS', hzmax⟩ := hcomp.exists_isMaxOn ⟨z0, hz0S'⟩ (hfc.mono inter_subset_left)
  have hzmax' : ∀ z' ∈ S', f z' ≤ f z := fun z' hz' => isMaxOn_iff.mp hzmax z' hz'
  obtain ⟨t, s, x, y, ξ, q⟩ := z
  refine ⟨t, s, x, y, ξ, q, hzS'.1.1, hzS'.1.2.1, hzS'.1.2.2, ?_⟩
  intro t' s' x' y' ξ' q' ht' hs' hq'
  show f (t', s', x', y', ξ', q') ≤ f (t, s, x, y, ξ, q)
  by_cases hle : f z0 ≤ f (t', s', x', y', ξ', q')
  · exact hzmax' _ ⟨⟨ht', hs', hq'⟩, hle⟩
  · push_neg at hle
    exact hle.le.trans (hzmax' z0 hz0S')

end RateData

end PDEBase.HamiltonJacobi

end
