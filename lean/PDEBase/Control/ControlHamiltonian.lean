/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.ControlHamiltonian

/-!
# The Hamiltonian of an Optimal Control Problem

This file formalizes the control Hamiltonian (`chapter2-HJ.tex`, lines 150–153) and Theorem 2.4
(`chapter2-HJ.tex`, lines 165–177; proof at lines 179–195) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

## Main definitions

* `PDEBase.Control.controlHamiltonian` (in `PDEBase.Spec.Control.ControlHamiltonian`):
  `H(x, p) = ⨆ v : V, (-inner ℝ (b x v) p - f x v)` on `EuclideanSpace ℝ (Fin n)`.

## Main results

* `bddAbove_controlHamiltonian_family`, `exists_controlHamiltonian_eq`: boundedness and attainment
  of the supremum defining `controlHamiltonian` on a nonempty compact control space `V`.
* `convexOn_controlHamiltonian`: Theorem 2.4(a), convexity of `p ↦ H(x, p)`.
* `abs_controlHamiltonian_sub_le`, `abs_controlHamiltonian_sub_momentum_le`,
  `abs_controlHamiltonian_sub_space_le`: Theorem 2.4(b), joint and separate Lipschitz estimates
  with explicit constants.
* `continuous_controlHamiltonian`: Theorem 2.4(a), continuity of `(x, p) ↦ H(x, p)`.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace PDEBase.Control

/-- Boundedness of the family defining `controlHamiltonian` when `b` and `f` are bounded. -/
theorem bddAbove_controlHamiltonian_family {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b C_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (x p : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range fun v : V => -inner ℝ (b x v) p - f x v) := by
  refine ⟨C_b * ‖p‖ + C_f, ?_⟩
  rintro _ ⟨v, rfl⟩
  have h1 : -⟪b x v, p⟫ ≤ C_b * ‖p‖ := by
    have hcs : |⟪b x v, p⟫| ≤ ‖b x v‖ * ‖p‖ := abs_real_inner_le_norm (b x v) p
    have hneg : -⟪b x v, p⟫ ≤ |⟪b x v, p⟫| := neg_le_abs _
    have hmul : ‖b x v‖ * ‖p‖ ≤ C_b * ‖p‖ :=
      mul_le_mul_of_nonneg_right (hb_bound x v) (norm_nonneg p)
    linarith
  have h2 : -f x v ≤ C_f := by
    have := (abs_le.mp (hf_bound x v)).1
    linarith
  linarith

/-- Attainment of the supremum defining `controlHamiltonian` when the control space `V` is compact
and nonempty and `v ↦ b x v`, `v ↦ f x v` are continuous. -/
theorem exists_controlHamiltonian_eq {n : ℕ} {V : Type*}
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)}
    (hb_cont : Continuous (fun v => b x v))
    (hf_cont : Continuous (fun v => f x v)) :
    ∃ v : V, controlHamiltonian b f x p = -inner ℝ (b x v) p - f x v := by
  let g : V → ℝ := fun v => -inner ℝ (b x v) p - f x v
  have hg_cont : Continuous g :=
    ((hb_cont.inner continuous_const).neg).sub hf_cont
  obtain ⟨v₀, _, hv₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.continuousOn
  refine ⟨v₀, ?_⟩
  unfold controlHamiltonian
  apply le_antisymm
  · exact ciSup_le fun v => hv₀_max (Set.mem_univ v)
  · have hbdd : BddAbove (Set.range g) :=
      ⟨g v₀, by rintro _ ⟨v, rfl⟩; exact hv₀_max (Set.mem_univ v)⟩
    exact le_ciSup hbdd v₀

private lemma abs_ciSup_sub_ciSup_le {V : Type*} [Nonempty V] {g₁ g₂ : V → ℝ} {D : ℝ}
    (hbdd₁ : BddAbove (Set.range g₁)) (hbdd₂ : BddAbove (Set.range g₂))
    (hdiff : ∀ v : V, |g₁ v - g₂ v| ≤ D) :
    |(⨆ v : V, g₁ v) - (⨆ v : V, g₂ v)| ≤ D := by
  rw [abs_le]
  constructor
  · have h : (⨆ v : V, g₂ v) ≤ (⨆ v : V, g₁ v) + D := by
      refine ciSup_le fun v => ?_
      have h1 : g₁ v ≤ ⨆ w : V, g₁ w := le_ciSup hbdd₁ v
      have h2 : -D ≤ g₁ v - g₂ v := (abs_le.mp (hdiff v)).1
      linarith
    linarith
  · have h : (⨆ v : V, g₁ v) ≤ (⨆ v : V, g₂ v) + D := by
      refine ciSup_le fun v => ?_
      have h1 : g₂ v ≤ ⨆ w : V, g₂ w := le_ciSup hbdd₂ v
      have h2 : g₁ v - g₂ v ≤ D := (abs_le.mp (hdiff v)).2
      linarith
    linarith

/-- **Theorem 2.4(a), convexity** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 168 and 180–181):
For each `x`, `p ↦ controlHamiltonian b f x p` is convex on `ℝⁿ`. -/
theorem convexOn_controlHamiltonian {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b C_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun p => controlHamiltonian b f x p) := by
  refine ⟨convex_univ, fun p _ q _ a b' ha hb' hab => ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  unfold controlHamiltonian
  refine ciSup_le fun v => ?_
  have hle_p : -⟪b x v, p⟫ - f x v ≤ ⨆ w : V, (-⟪b x w, p⟫ - f x w) :=
    le_ciSup (bddAbove_controlHamiltonian_family hb_bound hf_bound x p) v
  have hle_q : -⟪b x v, q⟫ - f x v ≤ ⨆ w : V, (-⟪b x w, q⟫ - f x w) :=
    le_ciSup (bddAbove_controlHamiltonian_family hb_bound hf_bound x q) v
  have haff : -⟪b x v, a • p + b' • q⟫ - f x v =
      a * (-⟪b x v, p⟫ - f x v) + b' * (-⟪b x v, q⟫ - f x v) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hsum : a * f x v + b' * f x v = f x v := by rw [← add_mul, hab, one_mul]
    linarith
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left hle_p ha) (mul_le_mul_of_nonneg_left hle_q hb')

/-- **Theorem 2.4(b), joint Lipschitz estimate** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 184–193):
For bounded spatially Lipschitz `b` and `f`,
`|H(x, p) - H(z, q)| ≤ (L_b * ‖p‖ + L_f) * ‖x - z‖ + C_b * ‖p - q‖`. -/
theorem abs_controlHamiltonian_sub_le {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b L_b C_f L_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hb_lip : ∀ x z v, ‖b x v - b z v‖ ≤ L_b * ‖x - z‖)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (hf_lip : ∀ x z v, |f x v - f z v| ≤ L_f * ‖x - z‖)
    (x z p q : EuclideanSpace ℝ (Fin n)) :
    |controlHamiltonian b f x p - controlHamiltonian b f z q| ≤
      (L_b * ‖p‖ + L_f) * ‖x - z‖ + C_b * ‖p - q‖ := by
  unfold controlHamiltonian
  refine abs_ciSup_sub_ciSup_le
    (bddAbove_controlHamiltonian_family hb_bound hf_bound x p)
    (bddAbove_controlHamiltonian_family hb_bound hf_bound z q)
    fun v => ?_
  have hrew : (-⟪b x v, p⟫ - f x v) - (-⟪b z v, q⟫ - f z v) =
      -(⟪b x v - b z v, p⟫ + ⟪b z v, p - q⟫ + (f x v - f z v)) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [hrew, abs_neg]
  have h1 : |⟪b x v - b z v, p⟫| ≤ L_b * ‖x - z‖ * ‖p‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb_lip x z v) (norm_nonneg p))
  have h2 : |⟪b z v, p - q⟫| ≤ C_b * ‖p - q‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb_bound z v) (norm_nonneg (p - q)))
  have h3 : |f x v - f z v| ≤ L_f * ‖x - z‖ := hf_lip x z v
  have htri : |⟪b x v - b z v, p⟫ + ⟪b z v, p - q⟫ + (f x v - f z v)| ≤
      |⟪b x v - b z v, p⟫| + |⟪b z v, p - q⟫| + |f x v - f z v| := by
    linarith [abs_add_le (⟪b x v - b z v, p⟫ + ⟪b z v, p - q⟫) (f x v - f z v),
      abs_add_le ⟪b x v - b z v, p⟫ ⟪b z v, p - q⟫]
  linarith

/-- **Theorem 2.4(b), momentum Lipschitz estimate** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, line 172):
`|H(x, p) - H(x, q)| ≤ C_b * ‖p - q‖`. -/
theorem abs_controlHamiltonian_sub_momentum_le {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b C_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (x p q : EuclideanSpace ℝ (Fin n)) :
    |controlHamiltonian b f x p - controlHamiltonian b f x q| ≤ C_b * ‖p - q‖ := by
  unfold controlHamiltonian
  refine abs_ciSup_sub_ciSup_le
    (bddAbove_controlHamiltonian_family hb_bound hf_bound x p)
    (bddAbove_controlHamiltonian_family hb_bound hf_bound x q)
    fun v => ?_
  have hrew : (-⟪b x v, p⟫ - f x v) - (-⟪b x v, q⟫ - f x v) = -⟪b x v, p - q⟫ := by
    rw [inner_sub_right]
    ring
  rw [hrew, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hb_bound x v) (norm_nonneg (p - q)))

/-- **Theorem 2.4(b), spatial Lipschitz estimate** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, line 173):
`|H(x, p) - H(z, p)| ≤ (L_b * ‖p‖ + L_f) * ‖x - z‖`. -/
theorem abs_controlHamiltonian_sub_space_le {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b L_b C_f L_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hb_lip : ∀ x z v, ‖b x v - b z v‖ ≤ L_b * ‖x - z‖)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (hf_lip : ∀ x z v, |f x v - f z v| ≤ L_f * ‖x - z‖)
    (x z p : EuclideanSpace ℝ (Fin n)) :
    |controlHamiltonian b f x p - controlHamiltonian b f z p| ≤
      (L_b * ‖p‖ + L_f) * ‖x - z‖ := by
  have h := abs_controlHamiltonian_sub_le hb_bound hb_lip hf_bound hf_lip x z p p
  simpa using h

/-- **Theorem 2.4(a), continuity** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 168 and 184–194):
`Function.uncurry (controlHamiltonian b f)` is continuous on `ℝⁿ × ℝⁿ`. -/
theorem continuous_controlHamiltonian {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b L_b C_f L_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hb_lip : ∀ x z v, ‖b x v - b z v‖ ≤ L_b * ‖x - z‖)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (hf_lip : ∀ x z v, |f x v - f z v| ≤ L_f * ‖x - z‖) :
    Continuous (Function.uncurry (controlHamiltonian b f)) := by
  rw [Metric.continuous_iff]
  rintro ⟨x₀, p₀⟩ ε hε
  let K : ℝ := |L_b| * ‖p₀‖ + |L_f| + |C_b| + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨ε / K, by positivity, ?_⟩
  rintro ⟨x, p⟩ hdist
  have hdx : ‖x₀ - x‖ < ε / K := by
    have : dist x x₀ < ε / K := lt_of_le_of_lt (le_max_left _ _) hdist
    rwa [dist_comm, dist_eq_norm] at this
  have hdp : ‖p₀ - p‖ < ε / K := by
    have : dist p p₀ < ε / K := lt_of_le_of_lt (le_max_right _ _) hdist
    rwa [dist_comm, dist_eq_norm] at this
  have hbound := abs_controlHamiltonian_sub_le hb_bound hb_lip hf_bound hf_lip x₀ x p₀ p
  rw [Real.dist_eq, abs_sub_comm]
  have h1 : (L_b * ‖p₀‖ + L_f) * ‖x₀ - x‖ ≤ (|L_b| * ‖p₀‖ + |L_f|) * ‖x₀ - x‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hLb : L_b * ‖p₀‖ ≤ |L_b| * ‖p₀‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self L_b) (norm_nonneg p₀)
    have hLf : L_f ≤ |L_f| := le_abs_self L_f
    linarith
  have h2 : C_b * ‖p₀ - p‖ ≤ |C_b| * ‖p₀ - p‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self C_b) (norm_nonneg _)
  have h3 : (|L_b| * ‖p₀‖ + |L_f|) * ‖x₀ - x‖ + |C_b| * ‖p₀ - p‖ < K * (ε / K) := by
    have ha : (|L_b| * ‖p₀‖ + |L_f|) * ‖x₀ - x‖ ≤ (|L_b| * ‖p₀‖ + |L_f|) * (ε / K) :=
      mul_le_mul_of_nonneg_left hdx.le (by positivity)
    have hb : |C_b| * ‖p₀ - p‖ ≤ |C_b| * (ε / K) :=
      mul_le_mul_of_nonneg_left hdp.le (abs_nonneg C_b)
    have hc : (0 : ℝ) < 1 * (ε / K) := by positivity
    dsimp only [K]
    linarith
  have hKε : K * (ε / K) = ε := mul_div_cancel₀ ε hK_pos.ne'
  dsimp only [Function.uncurry]
  linarith

end PDEBase.Control
