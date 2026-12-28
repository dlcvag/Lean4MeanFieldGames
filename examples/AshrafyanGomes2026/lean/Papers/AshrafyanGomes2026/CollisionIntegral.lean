/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# The collision integral: proofs

Proposition 3.2 and Remark 3.3 of `main_lipschitz_final.tex`, and the pointwise identities
of Section 4.2. The paper diagonalizes `A` by an orthogonal `Q` and changes variables; here the
same rotation appears as the phase `φ` in `eᵀAe = c + d cos (2θ - φ)`, and the three cases are
those of the paper for `∫₀^{2π} (c + d cos t)⁻ dt`.
-/

noncomputable section

namespace CrowdCollision

open Real Matrix Polynomial intervalIntegral

/-- The negative part of `c + d cos t`. -/
def negCos (c d t : ℝ) : ℝ := max (-(c + d * cos t)) 0

theorem continuous_negCos (c d : ℝ) : Continuous (negCos c d) := by
  unfold negCos; fun_prop

theorem periodic_negCos (c d : ℝ) : Function.Periodic (negCos c d) (2 * π) := by
  intro t; simp [negCos, cos_add_two_pi]

/-- Case i of the paper: `c - d ≥ 0`. -/
theorem integral_negCos_of_le {c d : ℝ} (hd : 0 ≤ d) (h : d ≤ c) :
    ∫ t in (0 : ℝ)..2 * π, negCos c d t = 0 := by
  have : ∀ t, negCos c d t = 0 := by
    intro t
    have := neg_one_le_cos t
    have : 0 ≤ c + d * cos t := by nlinarith
    simp [negCos]; linarith
  simp [this]

/-- Case ii of the paper: `c + d ≤ 0`. -/
theorem integral_negCos_of_add_nonpos {c d : ℝ} (hd : 0 ≤ d) (h : c + d ≤ 0) :
    ∫ t in (0 : ℝ)..2 * π, negCos c d t = -(2 * π * c) := by
  have : ∀ t, negCos c d t = -(c + d * cos t) := by
    intro t
    have := cos_le_one t
    have : c + d * cos t ≤ 0 := by nlinarith
    simp only [negCos]; exact max_eq_left (by linarith)
  simp only [this]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (f := fun _ => c)
    (g := fun t => d * cos t) intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ => d * cos t).intervalIntegrable _ _)]
  simp [integral_const_mul]

/-- Case iii of the paper: `|c| < d`. -/
theorem integral_negCos_of_abs_lt {c d : ℝ} (h : |c| < d) :
    ∫ t in (0 : ℝ)..2 * π, negCos c d t = 2 * √(d ^ 2 - c ^ 2) - 2 * c * arccos (c / d) := by
  have hd : 0 < d := lt_of_le_of_lt (abs_nonneg c) h
  obtain ⟨hc1, hc2⟩ := abs_lt.mp h
  have hx1 : -1 < -c / d := by rw [lt_div_iff₀ hd]; linarith
  have hx2 : -c / d < 1 := by rw [div_lt_iff₀ hd]; linarith
  set θ₀ := arccos (-c / d) with hθ₀
  have hθpos : 0 < θ₀ := arccos_pos.mpr hx2
  have hθpi : θ₀ < π := arccos_lt_pi.mpr hx1
  have hcosθ : cos θ₀ = -c / d := cos_arccos hx1.le hx2.le
  have hdc : d * cos θ₀ = -c := by rw [hcosθ]; field_simp
  -- outside `(θ₀, 2π - θ₀)` the integrand vanishes, inside it is `-(c + d cos t)`
  have hzero : ∀ t, cos θ₀ ≤ cos t → negCos c d t = 0 := by
    intro t ht
    have : 0 ≤ c + d * cos t := by nlinarith
    simp only [negCos]; exact max_eq_right (by linarith)
  have hneg : ∀ t, cos t ≤ cos θ₀ → negCos c d t = -(c + d * cos t) := by
    intro t ht
    have : c + d * cos t ≤ 0 := by nlinarith
    simp only [negCos]; exact max_eq_left (by linarith)
  have hint : ∀ a b : ℝ, IntervalIntegrable (negCos c d) MeasureTheory.volume a b :=
    fun a b => (continuous_negCos c d).intervalIntegrable a b
  rw [← integral_add_adjacent_intervals (hint 0 θ₀) (hint θ₀ (2 * π)),
    ← integral_add_adjacent_intervals (hint θ₀ (2 * π - θ₀)) (hint (2 * π - θ₀) (2 * π))]
  have h1 : ∫ t in (0 : ℝ)..θ₀, negCos c d t = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℝ))]; · simp
    intro t ht
    rw [Set.uIcc_of_le hθpos.le] at ht
    exact hzero t (cos_le_cos_of_nonneg_of_le_pi ht.1 hθpi.le ht.2)
  have h3 : ∫ t in (2 * π - θ₀)..2 * π, negCos c d t = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℝ))]; · simp
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    apply hzero
    rw [← cos_two_pi_sub t]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.2]) hθpi.le (by linarith [ht.1])
  have h2 : ∫ t in θ₀..(2 * π - θ₀), negCos c d t =
      ∫ t in θ₀..(2 * π - θ₀), -(c + d * cos t) := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    apply hneg
    rcases le_total t π with htp | htp
    · exact cos_le_cos_of_nonneg_of_le_pi hθpos.le htp ht.1
    · rw [← cos_two_pi_sub t]
      exact cos_le_cos_of_nonneg_of_le_pi hθpos.le (by linarith) (by linarith [ht.2])
  rw [h1, h3, h2, intervalIntegral.integral_neg, intervalIntegral.integral_add (f := fun _ => c)
    (g := fun t => d * cos t) intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ => d * cos t).intervalIntegrable _ _)]
  simp only [integral_const, smul_eq_mul, integral_const_mul, integral_cos, sin_two_pi_sub]
  have hsin : sin θ₀ = √(1 - (c / d) ^ 2) := by
    rw [hθ₀, sin_arccos]; ring_nf
  have hsq : d * √(1 - (c / d) ^ 2) = √(d ^ 2 - c ^ 2) := by
    rw [← Real.sqrt_sq hd.le, ← Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
    congr 1; field_simp
  have harc : arccos (c / d) = π - θ₀ := by
    rw [hθ₀, neg_div, arccos_neg]; ring
  rw [harc, ← hsq, ← hsin]; ring

/-- The quadratic form of a symmetric `2 × 2` matrix along `e(θ)`, as
`c + d cos (2θ - φ)`, with `c = tr A / 2` and `d = √(c² - det A)`. -/
theorem exists_phase {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    ∃ φ : ℝ, ∀ θ, unitVec θ ⬝ᵥ (A *ᵥ unitVec θ) =
      A.trace / 2 + √((A.trace / 2) ^ 2 - A.det) * cos (2 * θ - φ) := by
  have hsym : A 1 0 = A 0 1 := by
    have := congrFun (congrFun hA 0) 1
    simpa [Matrix.transpose_apply] using this
  set p := (A 0 0 - A 1 1) / 2
  set b := A 0 1
  set z : ℂ := ⟨p, b⟩
  refine ⟨Complex.arg z, fun θ => ?_⟩
  have hd : √((A.trace / 2) ^ 2 - A.det) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, Matrix.trace_fin_two, Matrix.det_fin_two, hsym]
    congr 1; simp [z, p, b]; ring
  have hcos : ‖z‖ * cos (Complex.arg z) = p := by
    simp [z]
  have hsin : ‖z‖ * sin (Complex.arg z) = b := by
    simp [z]
  rw [hd, cos_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_comm ‖z‖ (cos (2 * θ)),
    mul_comm ‖z‖ (sin (2 * θ)), mul_assoc, mul_assoc, hcos, hsin, cos_two_mul', sin_two_mul]
  simp only [unitVec, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.trace_fin_two, hsym, p, b]
  have := sin_sq_add_cos_sq θ
  linear_combination (A 0 0 + A 1 1) / 2 * this

/-- The reduction of the paper's proof of Proposition 3.2: `I(A)` is the integral over one period
of `(c + d cos t)⁻`, `c = tr A / 2`, `d = √(c² - det A)`. -/
theorem collisionIntegral_eq_negCos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    collisionIntegral A = ∫ t in (0 : ℝ)..2 * π,
      negCos (A.trace / 2) (√((A.trace / 2) ^ 2 - A.det)) t := by
  obtain ⟨φ, hφ⟩ := exists_phase hA
  set g := negCos (A.trace / 2) (√((A.trace / 2) ^ 2 - A.det))
  have hg : Function.Periodic g (2 * π) := periodic_negCos _ _
  have hI : collisionIntegral A = ∫ θ in (0 : ℝ)..2 * π, g (2 * θ - φ) := by
    unfold collisionIntegral; congr 1; ext θ; simp only [g, negCos, hφ]
  rw [hI, integral_comp_mul_sub g (two_ne_zero) φ]
  have hint : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b => (continuous_negCos _ _).intervalIntegrable a b
  have e1 := hg.intervalIntegral_add_eq (2 * 0 - φ) 0
  have e2 := hg.intervalIntegral_add_eq (2 * 0 - φ + 2 * π) 0
  rw [← integral_add_adjacent_intervals (hint _ (2 * 0 - φ + 2 * π)) (hint _ _)]
  have : 2 * (2 * π) - φ = 2 * 0 - φ + 2 * π + 2 * π := by ring
  rw [this, e1, e2, zero_add, smul_eq_mul]; ring

/-- The trace and determinant of `A` from its characteristic polynomial. -/
theorem trace_det_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ} {l₁ l₂ : ℝ}
    (hchar : A.charpoly = (X - C l₁) * (X - C l₂)) :
    A.trace = l₁ + l₂ ∧ A.det = l₁ * l₂ := by
  rw [Matrix.charpoly_fin_two] at hchar
  have e : (X - C l₁) * (X - C l₂) = (X ^ 2 - C (l₁ + l₂) * X + C (l₁ * l₂) : ℝ[X]) := by
    simp only [C_add, C_mul]; ring
  rw [e] at hchar
  have h0 := congrArg (fun q : ℝ[X] => q.coeff 0) hchar
  have h1 := congrArg (fun q : ℝ[X] => q.coeff 1) hchar
  simp [coeff_X, coeff_C] at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- With eigenvalues `l₂ ≤ l₁`, the reduction has `c = (l₁ + l₂)/2` and `d = (l₁ - l₂)/2`. -/
theorem collisionIntegral_eq_negCos_eigen {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    {l₁ l₂ : ℝ} (hl : l₂ ≤ l₁) (hchar : A.charpoly = (X - C l₁) * (X - C l₂)) :
    collisionIntegral A = ∫ t in (0 : ℝ)..2 * π, negCos ((l₁ + l₂) / 2) ((l₁ - l₂) / 2) t := by
  obtain ⟨htr, hdet⟩ := trace_det_of_charpoly hchar
  rw [collisionIntegral_eq_negCos hA, htr, hdet]
  have : ((l₁ + l₂) / 2) ^ 2 - l₁ * l₂ = ((l₁ - l₂) / 2) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]

/-- Proposition 3.2, `prop:collision_integral`, line 510, first assertion: for a real symmetric
`2 × 2` matrix, `I(A)` depends only on the eigenvalues, that is, on the characteristic
polynomial. -/
theorem collisionIntegral_eq_of_charpoly_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) (h : A.charpoly = B.charpoly) :
    collisionIntegral A = collisionIntegral B := by
  have hA2 := Matrix.charpoly_fin_two A
  have hB2 := Matrix.charpoly_fin_two B
  have h0 := congrArg (fun q : ℝ[X] => q.coeff 0) (hA2.symm.trans (h.trans hB2))
  have h1 := congrArg (fun q : ℝ[X] => q.coeff 1) (hA2.symm.trans (h.trans hB2))
  simp [coeff_X, coeff_C] at h0 h1
  have htr : A.trace = B.trace := by linarith
  have hdet : A.det = B.det := by linarith
  rw [collisionIntegral_eq_negCos hA, collisionIntegral_eq_negCos hB, htr, hdet]

/-- Proposition 3.2, case `λ₁ ≥ λ₂ ≥ 0`: `I(A) = 0`. The eigenvalues `λ₁ ≥ λ₂` of the symmetric
matrix `A` are given as the roots of its characteristic polynomial. -/
theorem collisionIntegral_eq_zero_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    {l₁ l₂ : ℝ} (hl : l₂ ≤ l₁) (hchar : A.charpoly = (X - C l₁) * (X - C l₂)) (h₂ : 0 ≤ l₂) :
    collisionIntegral A = 0 := by
  rw [collisionIntegral_eq_negCos_eigen hA hl hchar]
  exact integral_negCos_of_le (by linarith) (by linarith)

/-- Proposition 3.2, case `0 ≥ λ₁ ≥ λ₂`: `I(A) = -π (λ₁ + λ₂)`. -/
theorem collisionIntegral_eq_of_nonpos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    {l₁ l₂ : ℝ} (hl : l₂ ≤ l₁) (hchar : A.charpoly = (X - C l₁) * (X - C l₂)) (h₁ : l₁ ≤ 0) :
    collisionIntegral A = -π * (l₁ + l₂) := by
  rw [collisionIntegral_eq_negCos_eigen hA hl hchar,
    integral_negCos_of_add_nonpos (by linarith) (by linarith)]
  ring

/-- Proposition 3.2, case `λ₁ > 0 > λ₂`:
`I(A) = 2 √(-λ₁λ₂) - (λ₁ + λ₂) arccos ((λ₁ + λ₂) / (λ₁ - λ₂))`. -/
theorem collisionIntegral_eq_of_neg_of_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    {l₁ l₂ : ℝ} (hchar : A.charpoly = (X - C l₁) * (X - C l₂)) (h₂ : l₂ < 0) (h₁ : 0 < l₁) :
    collisionIntegral A =
      2 * √(-(l₁ * l₂)) - (l₁ + l₂) * arccos ((l₁ + l₂) / (l₁ - l₂)) := by
  rw [collisionIntegral_eq_negCos_eigen hA (by linarith) hchar,
    integral_negCos_of_abs_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)]
  have e1 : ((l₁ - l₂) / 2) ^ 2 - ((l₁ + l₂) / 2) ^ 2 = -(l₁ * l₂) := by ring
  have e2 : (l₁ + l₂) / 2 / ((l₁ - l₂) / 2) = (l₁ + l₂) / (l₁ - l₂) := by
    field_simp
  rw [e1, e2]; ring

/-- Remark 3.3, `rem:traceless_collision_integral`, line 579: for a traceless symmetric matrix,
`I(A) = 2 √(-det A)`. -/
theorem collisionIntegral_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (htr : A.trace = 0) :
    collisionIntegral A = 2 * √(-A.det) := by
  rw [collisionIntegral_eq_negCos hA, htr]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
  rcases (Real.sqrt_nonneg (-A.det)).eq_or_lt with h0 | hpos
  · rw [← h0, integral_negCos_of_le le_rfl le_rfl]; ring
  · rw [integral_negCos_of_abs_lt (by simpa using hpos)]
    have : 0 ≤ -A.det := by
      by_contra hn; rw [Real.sqrt_eq_zero'.mpr (by linarith)] at hpos; exact lt_irrefl _ hpos
    rw [Real.sq_sqrt this]; simp

theorem trace_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) : (symVelGrad h₁₁ h₁₂ h₂₂).trace = 0 := by
  simp [symVelGrad, Matrix.trace_fin_two]

theorem det_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) :
    (symVelGrad h₁₁ h₁₂ h₂₂).det = -(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4) := by
  simp [symVelGrad, Matrix.det_fin_two]; ring

theorem isSymm_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) : (symVelGrad h₁₁ h₁₂ h₂₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symVelGrad]

/-- Line 664: `A[ψ]` is traceless with eigenvalues `±λ`,
`λ = √(ψ_xy² + (ψ_xx - ψ_yy)² / 4)`. -/
theorem charpoly_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) :
    (symVelGrad h₁₁ h₁₂ h₂₂).charpoly =
      (X - C √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4)) * (X + C √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4)) := by
  rw [Matrix.charpoly_fin_two, trace_symVelGrad, det_symVelGrad]
  have h : √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4) * √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4) =
      h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4 := Real.mul_self_sqrt (by positivity)
  rw [show (X - C √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4)) * (X + C √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4))
      = (X ^ 2 - C (√(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4) * √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4)) : ℝ[X])
      by simp only [C_mul]; ring, h]
  simp only [C_0, C_neg, zero_mul, sub_zero]; ring

/-- Line 679: `∫₀^{2π} (e(θ)ᵀ A[ψ] e(θ))⁻ dθ = 2λ = √(4ψ_xy² + (ψ_xx - ψ_yy)²) = |TD²ψ|`,
the integrand of the dense energy `eq:dense_energy_original`. -/
theorem collisionIntegral_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) :
    collisionIntegral (symVelGrad h₁₁ h₁₂ h₂₂) = √(4 * h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2) := by
  rw [collisionIntegral_of_trace_eq_zero (isSymm_symVelGrad _ _ _) (trace_symVelGrad _ _ _),
    det_symVelGrad, neg_neg]
  rw [show 4 * h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 = 2 ^ 2 * (h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Lines 714 and 919: the Frobenius norm of `E(D^⊥ψ) = A[ψ]` is `|TD²ψ| / √2`, the identity
behind `J = (√2/π) ∫ |E(D^⊥ψ)|` and `eq:dense_BD_norm`. -/
theorem sum_sq_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) :
    ∑ i, ∑ j, symVelGrad h₁₁ h₁₂ h₂₂ i j ^ 2 = (4 * h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2) / 2 := by
  simp [symVelGrad, Fin.sum_univ_two]; ring

end CrowdCollision
