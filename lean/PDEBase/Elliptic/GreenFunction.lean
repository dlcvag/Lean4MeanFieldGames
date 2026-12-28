/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.HarmonicMaximum

/-!
# Green's function for the Laplace operator and planar existence via Hahn–Banach

This file defines the fundamental kernel and Green's function for the Laplace operator on a subset
`U ⊆ ℝⁿ` and proves the existence of a Green's function on a bounded nonempty open set `U ⊆ ℝ²`
satisfying Friedman's exterior reflection condition (P), following A. Friedman, *Foundations of
Modern Analysis* (Dover, 1982), §4.9, Definition 4.9.1 and Theorem 4.9.4 (printed pp. 156–158).

## Main declarations

* `PDEBase.Elliptic.laplaceFundamentalKernel`: unnormalized fundamental solution of the Laplace
  equation on `ℝⁿ` (Friedman §4.9, p. 156).
* `PDEBase.Elliptic.IsLaplaceGreenFunction`: Green's function for the Laplace operator on `U`
  (Friedman §4.9, Definition 4.9.1, p. 157).
* `PDEBase.Elliptic.HasExteriorReflectionCondition`: Friedman's exterior reflection condition (P)
  on `∂U ⊆ ℝ²` (Friedman §4.9, p. 157).
* `PDEBase.Elliptic.exists_greenFunction_planar`: existence of a Green's function in `ℝ²` via the
  Hahn–Banach theorem (Friedman §4.9, Theorem 4.9.4, pp. 157–158).
-/

open Set Filter Topology InnerProductSpace Laplacian
open scoped BigOperators RealInnerProductSpace

namespace PDEBase.Elliptic

noncomputable section

/-- **Unnormalized fundamental solution of the Laplace equation** (A. Friedman, *Foundations of
Modern Analysis*, §4.9, printed p. 156). Defined on `ℝⁿ` by `-Real.log ‖x - y‖` when `n = 2` and
`‖x - y‖ ^ (2 - (n : ℝ))` otherwise. -/
def laplaceFundamentalKernel {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if n = 2 then -Real.log ‖x - y‖ else ‖x - y‖ ^ (2 - (n : ℝ))

/-- **Green's function for the Laplace operator** (`Laplace-Green-Function`, A. Friedman,
*Foundations of Modern Analysis*, §4.9, Definition 4.9.1, printed p. 157). A function
`G : ℝⁿ → ℝⁿ → ℝ` is a Green's function for `Δ` in `U` if for every `y ∈ U`:
1. `G(x, y) = k(x, y) + h(x)` on `closure U \ {y}` for some `h` harmonic on `U`;
2. `x ↦ G(x, y)` is continuous on `closure U \ {y}`;
3. `G(x, y) = 0` for all `x ∈ frontier U`. -/
structure IsLaplaceGreenFunction {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  decomp : ∀ y ∈ U, ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
    HarmonicOnNhd h U ∧
      ∀ x ∈ closure U \ {y}, G x y = laplaceFundamentalKernel x y + h x
  continuousOn : ∀ y ∈ U, ContinuousOn (fun x => G x y) (closure U \ {y})
  boundary_zero : ∀ y ∈ U, ∀ x ∈ frontier U, G x y = 0

/-- **Friedman's exterior reflection condition (P)** (`Exterior-Reflection-Condition`, A. Friedman,
*Foundations of Modern Analysis*, §4.9, printed p. 157). Near every boundary point
`z₀ ∈ frontier U`, interior points `z ∈ U` admit exterior reflections `r z ∉ closure U` tending to
`z₀` such that `‖z - x‖ / ‖r z - x‖` converges to `1` uniformly over `x ∈ frontier U`.

Comparison with the source's wording:
* Friedman states condition (P) without proof for domains whose boundary consists of finitely many
  `C¹` closed curves, writing `max_{x ∈ ∂Ω} |z - x| / |z' - x| → 1`, and uses it on p. 158 to
  deduce `max_{x ∈ ∂Ω} |log (|z - x| / |z' - x|)| → 0`. Two-sided uniform convergence
  `|‖z - x‖ / ‖r z - x‖ - 1| < ε` is the exact condition needed for the logarithm to vanish
  uniformly. -/
def HasExteriorReflectionCondition (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ z₀ ∈ frontier U, ∃ r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    (∀ᶠ z in 𝓝[U] z₀, r z ∉ closure U) ∧
    Tendsto r (𝓝[U] z₀) (𝓝 z₀) ∧
    ∀ ε > 0, ∀ᶠ z in 𝓝[U] z₀, ∀ x ∈ frontier U, |‖z - x‖ / ‖r z - x‖ - 1| < ε

/-! ### Elementary pointwise Taylor bounds for `w ↦ log ‖w‖` on `ℝ²` -/

private lemma abs_log_one_add_sub_le {t : ℝ} (ht : -(1 / 2 : ℝ) ≤ t) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have h1t : 0 < 1 + t := by linarith
  have hupper : Real.log (1 + t) - t ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos h1t]
  have hlower : t - Real.log (1 + t) ≤ 2 * t ^ 2 := by
    have hinv : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [Real.log_inv] at hinv
    have hdiff : t - Real.log (1 + t) ≤ t + ((1 + t)⁻¹ - 1) := by linarith
    have halg : t + ((1 + t)⁻¹ - 1) = t ^ 2 / (1 + t) := by
      field_simp [h1t.ne']
      ring
    rw [halg] at hdiff
    have hdiv : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ h1t]
      nlinarith [sq_nonneg t]
    linarith
  rw [abs_le]
  constructor <;> linarith [sq_nonneg t]

private lemma norm_add_sq_sub_norm_sq (w h : EuclideanSpace ℝ (Fin 2)) :
    ‖w + h‖ ^ 2 - ‖w‖ ^ 2 = 2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2 := by
  rw [norm_add_sq_real]
  ring

private lemma abs_log_norm_add_sub_le {δ : ℝ} (hδ : 0 < δ)
    {w h : EuclideanSpace ℝ (Fin 2)} (hw : 2 * δ ≤ ‖w‖) (hh : ‖h‖ ≤ δ / 4) :
    |Real.log ‖w + h‖ - Real.log ‖w‖ - ⟪w, h⟫_ℝ / ‖w‖ ^ 2| ≤
      (4 / δ ^ 2) * ‖h‖ ^ 2 := by
  have hwpos : 0 < ‖w‖ := by linarith
  have hwh_ge : δ ≤ ‖w + h‖ := by
    have htri : ‖w‖ - ‖h‖ ≤ ‖w + h‖ := by
      have := norm_sub_norm_le w (-h)
      simpa [sub_neg_eq_add, norm_neg] using this
    linarith
  have hwh_pos : 0 < ‖w + h‖ := by linarith
  set t : ℝ := (2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2) / ‖w‖ ^ 2
  have h1t_eq : 1 + t = ‖w + h‖ ^ 2 / ‖w‖ ^ 2 := by
    have hne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hwpos.ne'
    have hsq := norm_add_sq_real w h
    dsimp only [t]
    field_simp [hne]
    linarith
  have hcs : |⟪w, h⟫_ℝ| ≤ ‖w‖ * ‖h‖ := abs_real_inner_le_norm w h
  have ht_abs : |t| ≤ (5 / (4 * δ)) * ‖h‖ := by
    dsimp only [t]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hwpos)]
    have hnum : |2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2| ≤ 2 * (‖w‖ * ‖h‖) + ‖h‖ ^ 2 := by
      calc |2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2|
          ≤ |2 * ⟪w, h⟫_ℝ| + |‖h‖ ^ 2| := abs_add_le _ _
        _ = 2 * |⟪w, h⟫_ℝ| + ‖h‖ ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (sq_nonneg ‖h‖)]
        _ ≤ 2 * (‖w‖ * ‖h‖) + ‖h‖ ^ 2 := by linarith
    have hnum2 : 2 * (‖w‖ * ‖h‖) + ‖h‖ ^ 2 ≤ (5 / (4 * δ)) * ‖h‖ * ‖w‖ ^ 2 := by
      have h1 : ‖h‖ ≤ ‖w‖ / 8 := by linarith
      have h2 : 2 * (‖w‖ * ‖h‖) + ‖h‖ ^ 2 ≤ (17 / 8) * ‖w‖ * ‖h‖ := by
        nlinarith [norm_nonneg h]
      have h3 : (17 / 8 : ℝ) * ‖w‖ * ‖h‖ ≤ (5 / (4 * δ)) * ‖h‖ * ‖w‖ ^ 2 := by
        have h4 : (17 / 8 : ℝ) ≤ (5 / (4 * δ)) * ‖w‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        nlinarith [norm_nonneg h, hwpos]
      linarith
    exact (div_le_iff₀ (sq_pos_of_pos hwpos)).mpr (hnum.trans hnum2)
  have ht_ge : -(1 / 2 : ℝ) ≤ t := by
    have h1 : |t| ≤ 1 / 2 := by
      calc |t| ≤ (5 / (4 * δ)) * ‖h‖ := ht_abs
        _ ≤ (5 / (4 * δ)) * (δ / 4) := by
            gcongr
        _ = 5 / 16 := by field_simp [hδ.ne']; ring
        _ ≤ 1 / 2 := by norm_num
    linarith [(abs_le.mp h1).1]
  have hlog_eq : Real.log ‖w + h‖ - Real.log ‖w‖ = (1 / 2) * Real.log (1 + t) := by
    rw [h1t_eq, Real.log_div (pow_ne_zero 2 hwh_pos.ne') (pow_ne_zero 2 hwpos.ne'),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hsplit : Real.log ‖w + h‖ - Real.log ‖w‖ - ⟪w, h⟫_ℝ / ‖w‖ ^ 2 =
      (1 / 2) * (Real.log (1 + t) - t) + ‖h‖ ^ 2 / (2 * ‖w‖ ^ 2) := by
    rw [hlog_eq]
    dsimp only [t]
    ring
  rw [hsplit]
  have hlog_err := abs_log_one_add_sub_le ht_ge
  have ht_sq : t ^ 2 ≤ (25 / (16 * δ ^ 2)) * ‖h‖ ^ 2 := by
    have hsq : |t| ^ 2 ≤ ((5 / (4 * δ)) * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
    rw [sq_abs] at hsq
    calc t ^ 2 ≤ ((5 / (4 * δ)) * ‖h‖) ^ 2 := hsq
      _ = (25 / (16 * δ ^ 2)) * ‖h‖ ^ 2 := by ring
  have hrem2 : ‖h‖ ^ 2 / (2 * ‖w‖ ^ 2) ≤ (1 / (8 * δ ^ 2)) * ‖h‖ ^ 2 := by
    have hden : 8 * δ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have : ‖h‖ ^ 2 = (1 / (8 * δ ^ 2)) * ‖h‖ ^ 2 * (8 * δ ^ 2) := by
      field_simp [hδ.ne']
    nlinarith [sq_nonneg ‖h‖, show (0 : ℝ) ≤ (1 / (8 * δ ^ 2)) * ‖h‖ ^ 2 by positivity]
  calc |(1 / 2) * (Real.log (1 + t) - t) + ‖h‖ ^ 2 / (2 * ‖w‖ ^ 2)|
      ≤ |(1 / 2) * (Real.log (1 + t) - t)| + |‖h‖ ^ 2 / (2 * ‖w‖ ^ 2)| := abs_add_le _ _
    _ = (1 / 2) * |Real.log (1 + t) - t| + ‖h‖ ^ 2 / (2 * ‖w‖ ^ 2) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (div_nonneg (sq_nonneg ‖h‖) (by positivity))]
    _ ≤ (1 / 2) * (2 * t ^ 2) + (1 / (8 * δ ^ 2)) * ‖h‖ ^ 2 := by linarith
    _ ≤ (25 / (16 * δ ^ 2)) * ‖h‖ ^ 2 + (1 / (8 * δ ^ 2)) * ‖h‖ ^ 2 := by linarith
    _ ≤ (4 / δ ^ 2) * ‖h‖ ^ 2 := by
        have : (25 / (16 * δ ^ 2) + 1 / (8 * δ ^ 2) : ℝ) ≤ 4 / δ ^ 2 := by
          field_simp [hδ.ne']
          norm_num
        nlinarith [sq_nonneg ‖h‖]

private lemma abs_grad_log_norm_add_sub_le {δ : ℝ} (hδ : 0 < δ)
    {w h v : EuclideanSpace ℝ (Fin 2)} (hw : 2 * δ ≤ ‖w‖) (hh : ‖h‖ ≤ δ) :
    |⟪w + h, v⟫_ℝ / ‖w + h‖ ^ 2 - ⟪w, v⟫_ℝ / ‖w‖ ^ 2 -
        (⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ) / ‖w‖ ^ 4| ≤
      (5 / δ ^ 3) * ‖h‖ ^ 2 * ‖v‖ := by
  have hwpos : 0 < ‖w‖ := by linarith
  have hwh_ge : ‖w‖ / 2 ≤ ‖w + h‖ := by
    have htri : ‖w‖ - ‖h‖ ≤ ‖w + h‖ := by
      have := norm_sub_norm_le w (-h)
      simpa [sub_neg_eq_add, norm_neg] using this
    linarith
  have hwh_pos : 0 < ‖w + h‖ := by linarith
  set A : ℝ := 2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2
  have hwh_sq : ‖w + h‖ ^ 2 = ‖w‖ ^ 2 + A := by
    dsimp only [A]
    rw [norm_add_sq_real]
    ring
  have halg : ⟪w + h, v⟫_ℝ / ‖w + h‖ ^ 2 - ⟪w, v⟫_ℝ / ‖w‖ ^ 2 -
      (⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ) / ‖w‖ ^ 4 =
      (-⟪w, v⟫_ℝ * ‖h‖ ^ 2 * ‖w‖ ^ 2 -
        (⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ) * A) /
        (‖w + h‖ ^ 2 * ‖w‖ ^ 4) := by
    rw [inner_add_left]
    have h1 : ‖w + h‖ ^ 2 ≠ 0 := pow_ne_zero 2 hwh_pos.ne'
    have h2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hwpos.ne'
    have h4 : ‖w‖ ^ 4 ≠ 0 := pow_ne_zero 4 hwpos.ne'
    field_simp [h1, h2, h4]
    rw [hwh_sq]
    dsimp only [A]
    ring
  rw [halg, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hwh_pos) (pow_pos hwpos 4))]
  have hA : |A| ≤ 3 * ‖w‖ * ‖h‖ := by
    dsimp only [A]
    calc |2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2|
        ≤ |2 * ⟪w, h⟫_ℝ| + |‖h‖ ^ 2| := abs_add_le _ _
      _ = 2 * |⟪w, h⟫_ℝ| + ‖h‖ ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖h‖)]
      _ ≤ 2 * (‖w‖ * ‖h‖) + ‖w‖ * ‖h‖ := by
          nlinarith [abs_real_inner_le_norm w h, norm_nonneg h]
      _ = 3 * ‖w‖ * ‖h‖ := by ring
  have hB : |⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ| ≤ 3 * ‖w‖ ^ 2 * ‖h‖ * ‖v‖ := by
    calc |⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ|
        ≤ |⟪h, v⟫_ℝ * ‖w‖ ^ 2| + |2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ| := abs_sub _ _
      _ = |⟪h, v⟫_ℝ| * ‖w‖ ^ 2 + 2 * |⟪w, h⟫_ℝ| * |⟪w, v⟫_ℝ| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w‖), abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (‖h‖ * ‖v‖) * ‖w‖ ^ 2 + 2 * (‖w‖ * ‖h‖) * (‖w‖ * ‖v‖) := by
          gcongr
          · exact abs_real_inner_le_norm h v
          · exact abs_real_inner_le_norm w h
          · exact abs_real_inner_le_norm w v
      _ = 3 * ‖w‖ ^ 2 * ‖h‖ * ‖v‖ := by ring
  have hnum : |-⟪w, v⟫_ℝ * ‖h‖ ^ 2 * ‖w‖ ^ 2 -
      (⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ) * A| ≤
      10 * ‖w‖ ^ 3 * ‖h‖ ^ 2 * ‖v‖ := by
    calc |-⟪w, v⟫_ℝ * ‖h‖ ^ 2 * ‖w‖ ^ 2 -
            (⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ) * A|
        ≤ |-⟪w, v⟫_ℝ * ‖h‖ ^ 2 * ‖w‖ ^ 2| +
            |(⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ) * A| := abs_sub _ _
      _ = |⟪w, v⟫_ℝ| * ‖h‖ ^ 2 * ‖w‖ ^ 2 +
            |⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ| * |A| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖h‖),
            abs_of_nonneg (sq_nonneg ‖w‖), abs_mul]
      _ ≤ (‖w‖ * ‖v‖) * ‖h‖ ^ 2 * ‖w‖ ^ 2 +
            (3 * ‖w‖ ^ 2 * ‖h‖ * ‖v‖) * (3 * ‖w‖ * ‖h‖) := by
          have h1 : |⟪w, v⟫_ℝ| * ‖h‖ ^ 2 * ‖w‖ ^ 2 ≤ (‖w‖ * ‖v‖) * ‖h‖ ^ 2 * ‖w‖ ^ 2 := by
            gcongr
            exact abs_real_inner_le_norm w v
          have h2 : |⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ| * |A| ≤
              (3 * ‖w‖ ^ 2 * ‖h‖ * ‖v‖) * (3 * ‖w‖ * ‖h‖) := by
            gcongr
          linarith
      _ = 10 * ‖w‖ ^ 3 * ‖h‖ ^ 2 * ‖v‖ := by ring
  have hden : (1 / 4 : ℝ) * ‖w‖ ^ 6 ≤ ‖w + h‖ ^ 2 * ‖w‖ ^ 4 := by
    have hsq : (‖w‖ / 2) ^ 2 ≤ ‖w + h‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hwh_ge 2
    nlinarith [pow_nonneg hwpos.le 4]
  have hw3 : 8 * δ ^ 3 ≤ ‖w‖ ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hw 3
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc |-⟪w, v⟫_ℝ * ‖h‖ ^ 2 * ‖w‖ ^ 2 -
          (⟪h, v⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, h⟫_ℝ * ⟪w, v⟫_ℝ) * A|
      ≤ 10 * ‖w‖ ^ 3 * ‖h‖ ^ 2 * ‖v‖ := hnum
    _ ≤ (5 / δ ^ 3) * ‖h‖ ^ 2 * ‖v‖ * ((1 / 4) * ‖w‖ ^ 6) := by
        have hcoeff : (10 : ℝ) * ‖w‖ ^ 3 ≤ (5 / δ ^ 3) * ((1 / 4) * ‖w‖ ^ 6) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [pow_pos hwpos 3]
        have hnn : 0 ≤ ‖h‖ ^ 2 * ‖v‖ := by positivity
        nlinarith
    _ ≤ (5 / δ ^ 3) * ‖h‖ ^ 2 * ‖v‖ * (‖w + h‖ ^ 2 * ‖w‖ ^ 4) := by
        gcongr

private lemma abs_hess_log_norm_add_sub_le {δ : ℝ} (hδ : 0 < δ)
    {w h v u : EuclideanSpace ℝ (Fin 2)} (hw : 2 * δ ≤ ‖w‖) (hh : ‖h‖ ≤ δ) :
    |(⟪v, u⟫_ℝ * ‖w + h‖ ^ 2 - 2 * ⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ) / ‖w + h‖ ^ 4 -
        (⟪v, u⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w‖ ^ 4| ≤
      (80 / δ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by
  have hwpos : 0 < ‖w‖ := by linarith
  have hwh_ge : ‖w‖ / 2 ≤ ‖w + h‖ := by
    have htri : ‖w‖ - ‖h‖ ≤ ‖w + h‖ := by
      have := norm_sub_norm_le w (-h)
      simpa [sub_neg_eq_add, norm_neg] using this
    linarith
  have hwh_le : ‖w + h‖ ≤ 2 * ‖w‖ := by
    calc ‖w + h‖ ≤ ‖w‖ + ‖h‖ := norm_add_le w h
      _ ≤ 2 * ‖w‖ := by linarith
  have hwh_pos : 0 < ‖w + h‖ := by linarith
  set A : ℝ := 2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2
  have hwh_sq : ‖w + h‖ ^ 2 = ‖w‖ ^ 2 + A := by
    dsimp only [A]
    rw [norm_add_sq_real]
    ring
  have hA : |A| ≤ 3 * ‖w‖ * ‖h‖ := by
    dsimp only [A]
    calc |2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2|
        ≤ |2 * ⟪w, h⟫_ℝ| + |‖h‖ ^ 2| := abs_add_le _ _
      _ = 2 * |⟪w, h⟫_ℝ| + ‖h‖ ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖h‖)]
      _ ≤ 2 * (‖w‖ * ‖h‖) + ‖w‖ * ‖h‖ := by
          nlinarith [abs_real_inner_le_norm w h, norm_nonneg h]
      _ = 3 * ‖w‖ * ‖h‖ := by ring
  -- Split into the `⟪v, u⟫ / ‖·‖²` part and the `-2 * ⟪·, v⟫ * ⟪·, u⟫ / ‖·‖⁴` part
  have hsplit : (⟪v, u⟫_ℝ * ‖w + h‖ ^ 2 - 2 * ⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ) / ‖w + h‖ ^ 4 -
      (⟪v, u⟫_ℝ * ‖w‖ ^ 2 - 2 * ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w‖ ^ 4 =
      ⟪v, u⟫_ℝ * (1 / ‖w + h‖ ^ 2 - 1 / ‖w‖ ^ 2) -
      2 * ((⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ - ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w + h‖ ^ 4 +
        (⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) * (1 / ‖w + h‖ ^ 4 - 1 / ‖w‖ ^ 4)) := by
    have h1 : ‖w + h‖ ≠ 0 := hwh_pos.ne'
    have h2 : ‖w‖ ≠ 0 := hwpos.ne'
    field_simp [h1, h2]
    ring
  rw [hsplit]
  -- Bound part 1: `|⟪v, u⟫ * (1 / ‖w+h‖² - 1 / ‖w‖²)| ≤ 12 / ‖w‖³ * ‖h‖ * ‖v‖ * ‖u‖`
  have hp1 : |⟪v, u⟫_ℝ * (1 / ‖w + h‖ ^ 2 - 1 / ‖w‖ ^ 2)| ≤
      (12 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by
    have heq : 1 / ‖w + h‖ ^ 2 - 1 / ‖w‖ ^ 2 = -A / (‖w + h‖ ^ 2 * ‖w‖ ^ 2) := by
      have h1 : ‖w + h‖ ^ 2 ≠ 0 := pow_ne_zero 2 hwh_pos.ne'
      have h2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hwpos.ne'
      field_simp [h1, h2]
      linarith [hwh_sq]
    rw [heq, abs_mul, abs_div, abs_neg,
      abs_of_pos (mul_pos (sq_pos_of_pos hwh_pos) (sq_pos_of_pos hwpos))]
    have hden : (1 / 4 : ℝ) * ‖w‖ ^ 4 ≤ ‖w + h‖ ^ 2 * ‖w‖ ^ 2 := by
      have hsq : (‖w‖ / 2) ^ 2 ≤ ‖w + h‖ ^ 2 := pow_le_pow_left₀ (by positivity) hwh_ge 2
      nlinarith [sq_nonneg ‖w‖]
    have hdiv : |A| / (‖w + h‖ ^ 2 * ‖w‖ ^ 2) ≤ (12 / ‖w‖ ^ 3) * ‖h‖ := by
      rw [div_le_iff₀ (by positivity)]
      calc |A| ≤ 3 * ‖w‖ * ‖h‖ := hA
        _ = (12 / ‖w‖ ^ 3) * ‖h‖ * ((1 / 4) * ‖w‖ ^ 4) := by
            field_simp [hwpos.ne']
            ring
        _ ≤ (12 / ‖w‖ ^ 3) * ‖h‖ * (‖w + h‖ ^ 2 * ‖w‖ ^ 2) := by gcongr
    calc |⟪v, u⟫_ℝ| * (|A| / (‖w + h‖ ^ 2 * ‖w‖ ^ 2))
        ≤ (‖v‖ * ‖u‖) * ((12 / ‖w‖ ^ 3) * ‖h‖) := by
          gcongr
          exact abs_real_inner_le_norm v u
      _ = (12 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by ring
  -- Bound part 2a: `|(⟪w+h, v⟫⟪w+h, u⟫ - ⟪w, v⟫⟪w, u⟫) / ‖w+h‖⁴| ≤ 48 / ‖w‖³ * ‖h‖ * ‖v‖ * ‖u‖`
  have hp2a : |(⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ - ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w + h‖ ^ 4| ≤
      (48 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by
    have hdiff : ⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ - ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ =
        ⟪h, v⟫_ℝ * ⟪w + h, u⟫_ℝ + ⟪w, v⟫_ℝ * ⟪h, u⟫_ℝ := by
      rw [inner_add_left, inner_add_left]
      ring
    rw [hdiff, abs_div, abs_of_pos (pow_pos hwh_pos 4)]
    have hnum : |⟪h, v⟫_ℝ * ⟪w + h, u⟫_ℝ + ⟪w, v⟫_ℝ * ⟪h, u⟫_ℝ| ≤
        3 * ‖w‖ * ‖h‖ * ‖v‖ * ‖u‖ := by
      calc |⟪h, v⟫_ℝ * ⟪w + h, u⟫_ℝ + ⟪w, v⟫_ℝ * ⟪h, u⟫_ℝ|
          ≤ |⟪h, v⟫_ℝ * ⟪w + h, u⟫_ℝ| + |⟪w, v⟫_ℝ * ⟪h, u⟫_ℝ| := abs_add_le _ _
        _ = |⟪h, v⟫_ℝ| * |⟪w + h, u⟫_ℝ| + |⟪w, v⟫_ℝ| * |⟪h, u⟫_ℝ| := by
            rw [abs_mul, abs_mul]
        _ ≤ (‖h‖ * ‖v‖) * (‖w + h‖ * ‖u‖) + (‖w‖ * ‖v‖) * (‖h‖ * ‖u‖) := by
            gcongr
            · exact abs_real_inner_le_norm h v
            · exact abs_real_inner_le_norm (w + h) u
            · exact abs_real_inner_le_norm w v
            · exact abs_real_inner_le_norm h u
        _ ≤ (‖h‖ * ‖v‖) * (2 * ‖w‖ * ‖u‖) + (‖w‖ * ‖v‖) * (‖h‖ * ‖u‖) := by
            gcongr
        _ = 3 * ‖w‖ * ‖h‖ * ‖v‖ * ‖u‖ := by ring
    have hden : (1 / 16 : ℝ) * ‖w‖ ^ 4 ≤ ‖w + h‖ ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hwh_ge 4
      linarith
    rw [div_le_iff₀ (by positivity)]
    calc |⟪h, v⟫_ℝ * ⟪w + h, u⟫_ℝ + ⟪w, v⟫_ℝ * ⟪h, u⟫_ℝ|
        ≤ 3 * ‖w‖ * ‖h‖ * ‖v‖ * ‖u‖ := hnum
      _ = (48 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ * ((1 / 16) * ‖w‖ ^ 4) := by
          field_simp [hwpos.ne']
          ring
      _ ≤ (48 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ * ‖w + h‖ ^ 4 := by gcongr
  -- Bound part 2b: `|⟪w, v⟫⟪w, u⟫ * (1 / ‖w+h‖⁴ - 1 / ‖w‖⁴)| ≤ 240 / ‖w‖³ * ‖h‖ * ‖v‖ * ‖u‖`
  have hp2b : |(⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) * (1 / ‖w + h‖ ^ 4 - 1 / ‖w‖ ^ 4)| ≤
      (240 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by
    have heq : 1 / ‖w + h‖ ^ 4 - 1 / ‖w‖ ^ 4 =
        -A * (‖w + h‖ ^ 2 + ‖w‖ ^ 2) / (‖w + h‖ ^ 4 * ‖w‖ ^ 4) := by
      have h1 : ‖w + h‖ ^ 4 ≠ 0 := pow_ne_zero 4 hwh_pos.ne'
      have h2 : ‖w‖ ^ 4 ≠ 0 := pow_ne_zero 4 hwpos.ne'
      field_simp [h1, h2]
      have : ‖w‖ ^ 4 - ‖w + h‖ ^ 4 = (‖w‖ ^ 2 - ‖w + h‖ ^ 2) * (‖w + h‖ ^ 2 + ‖w‖ ^ 2) := by ring
      rw [this, hwh_sq]
      ring
    have habs_rhs : |-A * (‖w + h‖ ^ 2 + ‖w‖ ^ 2) / (‖w + h‖ ^ 4 * ‖w‖ ^ 4)| =
        |A| * (‖w + h‖ ^ 2 + ‖w‖ ^ 2) / (‖w + h‖ ^ 4 * ‖w‖ ^ 4) := by
      rw [abs_div, abs_mul, abs_neg,
        abs_of_pos (add_pos (sq_pos_of_pos hwh_pos) (sq_pos_of_pos hwpos)),
        abs_of_pos (mul_pos (pow_pos hwh_pos 4) (pow_pos hwpos 4))]
    rw [heq, abs_mul, habs_rhs]
    have hsum : ‖w + h‖ ^ 2 + ‖w‖ ^ 2 ≤ 5 * ‖w‖ ^ 2 := by
      have hsq : ‖w + h‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwh_le 2
      linarith
    have hden : (1 / 16 : ℝ) * ‖w‖ ^ 8 ≤ ‖w + h‖ ^ 4 * ‖w‖ ^ 4 := by
      have h4 : (‖w‖ / 2) ^ 4 ≤ ‖w + h‖ ^ 4 := pow_le_pow_left₀ (by positivity) hwh_ge 4
      nlinarith [pow_pos hwpos 4]
    have hdiv : |A| * (‖w + h‖ ^ 2 + ‖w‖ ^ 2) / (‖w + h‖ ^ 4 * ‖w‖ ^ 4) ≤
        (240 / ‖w‖ ^ 5) * ‖h‖ := by
      rw [div_le_iff₀ (by positivity)]
      calc |A| * (‖w + h‖ ^ 2 + ‖w‖ ^ 2)
          ≤ (3 * ‖w‖ * ‖h‖) * (5 * ‖w‖ ^ 2) := by gcongr
        _ = (240 / ‖w‖ ^ 5) * ‖h‖ * ((1 / 16) * ‖w‖ ^ 8) := by
            field_simp [hwpos.ne']
            ring
        _ ≤ (240 / ‖w‖ ^ 5) * ‖h‖ * (‖w + h‖ ^ 4 * ‖w‖ ^ 4) := by gcongr
    have hprod : |⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ| ≤ ‖w‖ ^ 2 * ‖v‖ * ‖u‖ := by
      rw [abs_mul]
      calc |⟪w, v⟫_ℝ| * |⟪w, u⟫_ℝ|
          ≤ (‖w‖ * ‖v‖) * (‖w‖ * ‖u‖) := by
            gcongr
            · exact abs_real_inner_le_norm w v
            · exact abs_real_inner_le_norm w u
        _ = ‖w‖ ^ 2 * ‖v‖ * ‖u‖ := by ring
    calc |⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ| *
            (|A| * (‖w + h‖ ^ 2 + ‖w‖ ^ 2) / (‖w + h‖ ^ 4 * ‖w‖ ^ 4))
        ≤ (‖w‖ ^ 2 * ‖v‖ * ‖u‖) * ((240 / ‖w‖ ^ 5) * ‖h‖) := by gcongr
      _ = (240 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by
          field_simp [hwpos.ne']
  -- Combine parts: `(12 + 2 * (48 + 240)) / ‖w‖³ = 588 / ‖w‖³ ≤ 588 / (8 δ³) ≤ 80 / δ³`
  have hw3 : 8 * δ ^ 3 ≤ ‖w‖ ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hw 3
    linarith
  have hcomb : (588 / ‖w‖ ^ 3 : ℝ) ≤ 80 / δ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_pos hδ 3]
  have htri : |⟪v, u⟫_ℝ * (1 / ‖w + h‖ ^ 2 - 1 / ‖w‖ ^ 2) -
      2 * ((⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ - ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w + h‖ ^ 4 +
        (⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) * (1 / ‖w + h‖ ^ 4 - 1 / ‖w‖ ^ 4))| ≤
      (588 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by
    have hp2_sum : |2 * ((⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ - ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w + h‖ ^ 4 +
        (⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) * (1 / ‖w + h‖ ^ 4 - 1 / ‖w‖ ^ 4))| ≤
        2 * ((48 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ + (240 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := abs_add_le
        ((⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ - ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w + h‖ ^ 4)
        ((⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) * (1 / ‖w + h‖ ^ 4 - 1 / ‖w‖ ^ 4))
      linarith
    calc |⟪v, u⟫_ℝ * (1 / ‖w + h‖ ^ 2 - 1 / ‖w‖ ^ 2) -
            2 * ((⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ - ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w + h‖ ^ 4 +
              (⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) * (1 / ‖w + h‖ ^ 4 - 1 / ‖w‖ ^ 4))|
        ≤ |⟪v, u⟫_ℝ * (1 / ‖w + h‖ ^ 2 - 1 / ‖w‖ ^ 2)| +
            |2 * ((⟪w + h, v⟫_ℝ * ⟪w + h, u⟫_ℝ - ⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) / ‖w + h‖ ^ 4 +
              (⟪w, v⟫_ℝ * ⟪w, u⟫_ℝ) * (1 / ‖w + h‖ ^ 4 - 1 / ‖w‖ ^ 4))| := abs_sub _ _
      _ ≤ (12 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ +
            2 * ((48 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ +
              (240 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖) := by linarith
      _ = (588 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by ring
  have hnn : 0 ≤ ‖h‖ * ‖v‖ * ‖u‖ := by positivity
  calc _ ≤ (588 / ‖w‖ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := htri
    _ ≤ (80 / δ ^ 3) * ‖h‖ * ‖v‖ * ‖u‖ := by nlinarith

/-- Trace of the explicit Hessian of `w ↦ log ‖w‖` on `ℝ²` vanishes identically. -/
private lemma trace_hess_log_norm_eq_zero (w : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2,
      (⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ * ‖w‖ ^ 2 -
        2 * ⟪w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
          ⟪w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) / ‖w‖ ^ 4 = 0 := by
  have he0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
    simp
  have he1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
    simp
  have hsq : ‖w‖ ^ 2 =
      ⟪w, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ ^ 2 +
        ⟪w, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, EuclideanSpace.inner_single_right]
  simp only [Fin.sum_univ_two, he0, he1]
  rw [← add_div, hsq]
  have hnum : (1 * (⟪w, EuclideanSpace.single 0 1⟫_ℝ ^ 2 +
      ⟪w, EuclideanSpace.single 1 1⟫_ℝ ^ 2) -
      2 * ⟪w, EuclideanSpace.single 0 1⟫_ℝ * ⟪w, EuclideanSpace.single 0 1⟫_ℝ) +
      (1 * (⟪w, EuclideanSpace.single 0 1⟫_ℝ ^ 2 +
      ⟪w, EuclideanSpace.single 1 1⟫_ℝ ^ 2) -
      2 * ⟪w, EuclideanSpace.single 1 1⟫_ℝ * ⟪w, EuclideanSpace.single 1 1⟫_ℝ) = 0 := by
    ring
  rw [hnum, zero_div]

/-! ### `C(K, ℝ)`-valued logarithm map and its Fréchet derivatives -/

section LogMap

private lemma exists_pos_dist_of_isCompact_not_mem
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, 2 * δ ≤ ‖z - x‖ := by
  by_cases hKne : K.Nonempty
  · have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) => ‖z - x‖) K :=
      (continuous_const.sub continuous_id).norm.continuousOn
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hcont
    have hpos : 0 < ‖z - x₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hz (h ▸ hx₀)))
    refine ⟨‖z - x₀‖ / 2, half_pos hpos, fun x hx => ?_⟩
    have hle : ‖z - x₀‖ ≤ ‖z - x‖ := hmin hx
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, one_pos, fun x hx => by simp [hKne] at hx⟩

open Classical in
/-- For `z ∉ K`, the continuous function `x ↦ Real.log ‖z - x‖` on `K` (and `0` for `z ∈ K`). -/
private def logMap (K : Set (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) : C(K, ℝ) :=
  if hz : z ∈ K then 0
  else
    ⟨fun x => Real.log ‖z - x.1‖,
      (continuous_const.sub continuous_subtype_val).norm.log
        (fun x => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hz (by simp [h]))))⟩

private lemma logMap_apply {K : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ K) (x : K) :
    logMap K z x = Real.log ‖z - x.1‖ := by
  simp [logMap, hz]

open Classical in
/-- Explicit first Fréchet derivative of `logMap K` at `z ∉ K`. -/
private def logDeriv (K : Set (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] C(K, ℝ) :=
  if hz : z ∈ K then 0
  else
    LinearMap.toContinuousLinearMap
      { toFun := fun v =>
          ⟨fun x => ⟪z - x.1, v⟫_ℝ / ‖z - x.1‖ ^ 2,
            ((continuous_const.sub continuous_subtype_val).inner continuous_const).div
              ((continuous_const.sub continuous_subtype_val).norm.pow 2)
              (fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr
                (sub_ne_zero.mpr (fun h => hz (by simp [h])))))⟩
        map_add' := fun v₁ v₂ => by
          ext x
          simp [inner_add_right, add_div]
        map_smul' := fun c v => by
          ext x
          simp [inner_smul_right, mul_div_assoc] }

private lemma logDeriv_apply {K : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ K) (v : EuclideanSpace ℝ (Fin 2)) (x : K) :
    logDeriv K z v x = ⟪z - x.1, v⟫_ℝ / ‖z - x.1‖ ^ 2 := by
  simp [logDeriv, hz]

open Classical in
/-- Explicit second Fréchet derivative of `logMap K` at `z ∉ K`. -/
private def logDeriv2 (K : Set (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] C(K, ℝ) :=
  if hz : z ∈ K then 0
  else
    LinearMap.toContinuousLinearMap
      { toFun := fun v =>
          LinearMap.toContinuousLinearMap
            { toFun := fun u =>
                ⟨fun x =>
                    (⟪v, u⟫_ℝ * ‖z - x.1‖ ^ 2 -
                      2 * ⟪z - x.1, v⟫_ℝ * ⟪z - x.1, u⟫_ℝ) / ‖z - x.1‖ ^ 4,
                  ((continuous_const.mul
                      ((continuous_const.sub continuous_subtype_val).norm.pow 2)).sub
                    ((continuous_const.mul
                      ((continuous_const.sub continuous_subtype_val).inner continuous_const)).mul
                      ((continuous_const.sub continuous_subtype_val).inner continuous_const))).div
                    ((continuous_const.sub continuous_subtype_val).norm.pow 4)
                    (fun x => pow_ne_zero 4 (norm_ne_zero_iff.mpr
                      (sub_ne_zero.mpr (fun h => hz (by simp [h])))))⟩
              map_add' := fun u₁ u₂ => by
                ext x
                simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, inner_add_right]
                ring
              map_smul' := fun c u => by
                ext x
                simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
                  RingHom.id_apply, inner_smul_right]
                ring }
        map_add' := fun v₁ v₂ => by
          ext u x
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousMap.coe_mk, add_apply, ContinuousMap.add_apply,
            inner_add_left, inner_add_right]
          ring
        map_smul' := fun c v => by
          ext u x
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousMap.coe_mk, smul_apply, ContinuousMap.smul_apply,
            smul_eq_mul, RingHom.id_apply, inner_smul_left, inner_smul_right, conj_trivial]
          ring }

private lemma logDeriv2_apply {K : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ K)
    (v u : EuclideanSpace ℝ (Fin 2)) (x : K) :
    logDeriv2 K z v u x =
      (⟪v, u⟫_ℝ * ‖z - x.1‖ ^ 2 - 2 * ⟪z - x.1, v⟫_ℝ * ⟪z - x.1, u⟫_ℝ) / ‖z - x.1‖ ^ 4 := by
  simp [logDeriv2, hz]

private lemma sum_logDeriv2_basis_eq_zero {K : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ K) :
    ∑ i : Fin 2, logDeriv2 K z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  ext x
  simp only [Fin.sum_univ_two, ContinuousMap.add_apply, ContinuousMap.zero_apply,
    logDeriv2_apply hz]
  simpa [Fin.sum_univ_two] using trace_hess_log_norm_eq_zero (z - x.1)

private lemma hasFDerivAt_logMap {K : Set (EuclideanSpace ℝ (Fin 2))} [CompactSpace K]
    (hK : IsCompact K) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ K) :
    HasFDerivAt (logMap K) (logDeriv K z) z := by
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_dist_of_isCompact_not_mem hK hz
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set r : ℝ := min (δ / 4) (c * δ ^ 2 / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hr] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ δ / 4 := (hh.trans_le (min_le_left _ _)).le
  have hh2 : ‖h‖ ≤ c * δ ^ 2 / 4 := (hh.trans_le (min_le_right _ _)).le
  have hzh : z + h ∉ K := by
    intro hmem
    have hge := hdist (z + h) hmem
    have : ‖z - (z + h)‖ = ‖h‖ := by simp [norm_neg]
    linarith
  have hbound : ‖logMap K (z + h) - logMap K z - logDeriv K z h‖ ≤ (4 / δ ^ 2) * ‖h‖ ^ 2 := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    simp only [ContinuousMap.sub_apply, logMap_apply hzh, logMap_apply hz, logDeriv_apply hz,
      Real.norm_eq_abs]
    have hsub : z + h - x.1 = (z - x.1) + h := by abel
    rw [hsub]
    exact abs_log_norm_add_sub_le hδ (hdist x.1 x.2) hh1
  calc ‖logMap K (z + h) - logMap K z - logDeriv K z h‖
      ≤ (4 / δ ^ 2) * ‖h‖ ^ 2 := hbound
    _ = ((4 / δ ^ 2) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        have hcoeff : (4 / δ ^ 2) * ‖h‖ ≤ c := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg h)

private lemma hasFDerivAt_logDeriv {K : Set (EuclideanSpace ℝ (Fin 2))} [CompactSpace K]
    (hK : IsCompact K) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ K) :
    HasFDerivAt (logDeriv K) (logDeriv2 K z) z := by
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_dist_of_isCompact_not_mem hK hz
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set r : ℝ := min δ (c * δ ^ 3 / 5)
  have hr : 0 < r := lt_min hδ (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hr] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ δ := (hh.trans_le (min_le_left _ _)).le
  have hh2 : ‖h‖ ≤ c * δ ^ 3 / 5 := (hh.trans_le (min_le_right _ _)).le
  have hzh : z + h ∉ K := by
    intro hmem
    have hge := hdist (z + h) hmem
    have : ‖z - (z + h)‖ = ‖h‖ := by simp [norm_neg]
    linarith
  have hbound : ‖logDeriv K (z + h) - logDeriv K z - logDeriv2 K z h‖ ≤ (5 / δ ^ 3) * ‖h‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    simp only [sub_apply, ContinuousMap.sub_apply, logDeriv_apply hzh,
      logDeriv_apply hz, logDeriv2_apply hz, Real.norm_eq_abs]
    have hsub : z + h - x.1 = (z - x.1) + h := by abel
    rw [hsub]
    exact abs_grad_log_norm_add_sub_le hδ (hdist x.1 x.2) hh1
  calc ‖logDeriv K (z + h) - logDeriv K z - logDeriv2 K z h‖
      ≤ (5 / δ ^ 3) * ‖h‖ ^ 2 := hbound
    _ = ((5 / δ ^ 3) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        have hcoeff : (5 / δ ^ 3) * ‖h‖ ≤ c := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg h)

private lemma continuousAt_logDeriv2 {K : Set (EuclideanSpace ℝ (Fin 2))} [CompactSpace K]
    (hK : IsCompact K) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ K) :
    ContinuousAt (logDeriv2 K) z := by
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_dist_of_isCompact_not_mem hK hz
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min δ (ε * δ ^ 3 / 80), lt_min hδ (by positivity), fun w hw => ?_⟩
  set h : EuclideanSpace ℝ (Fin 2) := w - z
  have hwh : w = z + h := by simp [h]
  have hh_lt : ‖h‖ < min δ (ε * δ ^ 3 / 80) := by
    simpa [h, dist_eq_norm] using hw
  have hh1 : ‖h‖ ≤ δ := (hh_lt.trans_le (min_le_left _ _)).le
  have hh2 : ‖h‖ < ε * δ ^ 3 / 80 := hh_lt.trans_le (min_le_right _ _)
  have hzh : z + h ∉ K := by
    intro hmem
    have hge := hdist (z + h) hmem
    have : ‖z - (z + h)‖ = ‖h‖ := by simp [norm_neg]
    linarith
  rw [dist_eq_norm, hwh]
  have hbound : ‖logDeriv2 K (z + h) - logDeriv2 K z‖ ≤ (80 / δ ^ 3) * ‖h‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    simp only [sub_apply, ContinuousMap.sub_apply, logDeriv2_apply hzh,
      logDeriv2_apply hz, Real.norm_eq_abs]
    have hsub : z + h - x.1 = (z - x.1) + h := by abel
    rw [hsub]
    exact abs_hess_log_norm_add_sub_le hδ (hdist x.1 x.2) hh1
  calc ‖logDeriv2 K (z + h) - logDeriv2 K z‖
      ≤ (80 / δ ^ 3) * ‖h‖ := hbound
    _ < (80 / δ ^ 3) * (ε * δ ^ 3 / 80) := by
        gcongr
    _ = ε := by field_simp [hδ.ne']

private lemma harmonicAt_congr {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : HarmonicAt f x) (hgf : g =ᶠ[𝓝 x] f) :
    HarmonicAt g x := by
  refine ⟨hf.1.congr_of_eventuallyEq hgf, ?_⟩
  have hlap_eq : Δ g =ᶠ[𝓝 x] Δ f := by
    have hfd : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ f := hgf.fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ g) =ᶠ[𝓝 x] fderiv ℝ (fderiv ℝ f) := hfd.fderiv
    filter_upwards [hfd2] with z hz
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 2) ℝ),
      laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [iteratedFDeriv_two_apply, hz]
  exact hlap_eq.trans hf.2

/-- Composing `logMap K` with any bounded linear functional `L : C(K, ℝ) →L[ℝ] ℝ` produces a
harmonic function on `Kᶜ`. -/
private lemma harmonicOnNhd_comp_logMap {K : Set (EuclideanSpace ℝ (Fin 2))} [CompactSpace K]
    (hK : IsCompact K) (L : C(K, ℝ) →L[ℝ] ℝ) :
    HarmonicOnNhd (fun z => L (logMap K z)) Kᶜ := by
  intro z₀ hz₀
  set k : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => L (logMap K z)
  set k' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun z => L.comp (logDeriv K z)
  set compL := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) C(K, ℝ) ℝ L
  set compL₂ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] C(K, ℝ)) (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) compL
  set k'' : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun z => compL₂ (logDeriv2 K z)
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hk_fderiv : ∀ z ∈ Kᶜ, HasFDerivAt k (k' z) z := fun z hz =>
    L.hasFDerivAt.comp z (hasFDerivAt_logMap hK hz)
  have hk'_fderiv : ∀ z ∈ Kᶜ, HasFDerivAt k' (k'' z) z := fun z hz =>
    compL.hasFDerivAt.comp z (hasFDerivAt_logDeriv hK hz)
  have hk''_cont : ∀ z ∈ Kᶜ, ContinuousAt k'' z := fun z hz =>
    compL₂.continuous.continuousAt.comp (continuousAt_logDeriv2 hK hz)
  have hC2 : ContDiffAt ℝ 2 k z₀ := by
    have h1 : ContDiffAt ℝ 1 k' z₀ :=
      (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
        ⟨k'', ⟨Kᶜ, hopen.mem_nhds hz₀, hk'_fderiv⟩,
          contDiffAt_zero.mpr ⟨Kᶜ, hopen.mem_nhds hz₀,
            fun z hz => (hk''_cont z hz).continuousWithinAt⟩⟩
    exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨k', ⟨Kᶜ, hopen.mem_nhds hz₀, hk_fderiv⟩, h1⟩
  have hlap : Δ k =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hopen.mem_nhds hz₀] with z hz
    have hfd_eq : fderiv ℝ k =ᶠ[𝓝 z] k' := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact (hk_fderiv w hw).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ k) z = k'' z := by
      rw [hfd_eq.fderiv_eq, (hk'_fderiv z hz).fderiv]
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis k (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, hfd2, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum : ∑ i : Fin 2, k'' z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        L (∑ i : Fin 2, logDeriv2 K z (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)) := by
      rw [map_sum]
      rfl
    rw [hsum, sum_logDeriv2_basis_eq_zero hz, map_zero]
  exact ⟨hC2, hlap⟩

/-- The planar logarithmic kernel `x ↦ Real.log ‖x - y‖` is harmonic on `{y}ᶜ`. -/
private lemma harmonicOnNhd_log_norm_sub (y : EuclideanSpace ℝ (Fin 2)) :
    HarmonicOnNhd (fun x => Real.log ‖x - y‖) ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hK : IsCompact ({y} : Set (EuclideanSpace ℝ (Fin 2))) := isCompact_singleton
  have : CompactSpace ({y} : Set (EuclideanSpace ℝ (Fin 2))) := isCompact_iff_compactSpace.mp hK
  let ev : C(({y} : Set (EuclideanSpace ℝ (Fin 2))), ℝ) →L[ℝ] ℝ :=
    ContinuousMap.evalCLM ℝ (⟨y, Set.mem_singleton y⟩ : ({y} : Set (EuclideanSpace ℝ (Fin 2))))
  have hharm := harmonicOnNhd_comp_logMap hK ev
  intro x hx
  have heq : (fun z => Real.log ‖z - y‖) =ᶠ[𝓝 x] (fun z => ev (logMap {y} z)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    change Real.log ‖z - y‖ = logMap {y} z ⟨y, Set.mem_singleton y⟩
    rw [logMap_apply hz]
  exact harmonicAt_congr (hharm x hx) heq

end LogMap

/-! ### Proof of Theorem 4.9.4 (existence of Green's function in `ℝ²` via Hahn–Banach) -/

/-- The subspace of continuous boundary data on `frontier U` that admit a classical harmonic
extension to `U` continuous on `closure U`. -/
private def solvableBoundarySubspace (U : Set (EuclideanSpace ℝ (Fin 2))) :
    Submodule ℝ C(frontier U, ℝ) where
  carrier := {f | ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
    HarmonicOnNhd u U ∧ ContinuousOn u (closure U) ∧ ∀ x : frontier U, u x.1 = f x}
  zero_mem' := ⟨0, harmonicOnNhd_const (0 : ℝ), continuousOn_const, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨u, hu, huc, hub⟩ ⟨v, hv, hvc, hvb⟩
    exact ⟨u + v, hu.add hv, huc.add hvc, fun x => by simp [hub x, hvb x]⟩
  smul_mem' := by
    rintro c f ⟨u, hu, huc, hub⟩
    exact ⟨c • u, fun x hx => (hu x hx).const_smul, huc.const_smul c, fun x => by simp [hub x]⟩

/-- **Existence of Green's function on a planar domain via Hahn–Banach**
(`Planar-Green-Function-Existence`, A. Friedman, *Foundations of Modern Analysis*, §4.9,
Theorem 4.9.4, printed pp. 157–158).
Let `U ⊆ ℝ²` be a nonempty bounded open set satisfying Friedman's exterior reflection condition (P).
Then there exists a Green's function `G` for the Laplace operator in `U`.

Comparison with the source's wording:
* Friedman assumes `Ω ⊂ ℝ²` is a bounded domain whose boundary consists of finitely many `C¹` closed
  curves and states condition (P) on p. 157 without proof as a consequence of `∂Ω ∈ C¹`. Here
  condition (P) is taken directly as the named hypothesis `HasExteriorReflectionCondition U`, and
  connectedness of `U` is not needed.
* The proof follows Friedman pp. 157–158 verbatim: the point-evaluation functional `f ↦ u(y)` on
  the solvable boundary subspace has norm `≤ 1` by the weak maximum principle, extends to
  `C(frontier U, ℝ)` by the Hahn–Banach theorem, yields a harmonic function `k_y(z) = L_y(f_z)` on
  `(frontier U)ᶜ` agreeing with `log ‖y - z‖` outside `closure U`, and extends continuously to
  `closure U` via condition (P). -/
theorem exists_greenFunction_planar
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hP : HasExteriorReflectionCondition U) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsLaplaceGreenFunction U G := by
  classical
  have hK : IsCompact (frontier U) :=
    (hUb.isCompact_closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp hK
  -- Build the harmonic compensating function `h_y` for each `y ∈ U`
  have hexists_h : ∀ y ∈ U, ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd h U ∧ ContinuousOn h (closure U) ∧
        ∀ x ∈ frontier U, h x = Real.log ‖y - x‖ := by
    intro y hy
    let X' : Submodule ℝ C(frontier U, ℝ) := solvableBoundarySubspace U
    -- Evaluation functional on `X'`
    let evalFun : X' → ℝ := fun f => (Classical.choose f.2) y
    have heval_eq : ∀ (f : X') (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        HarmonicOnNhd u U → ContinuousOn u (closure U) →
        (∀ x : frontier U, u x.1 = f.1 x) → evalFun f = u y := by
      intro f u hu huc hub
      have hspec := Classical.choose_spec f.2
      exact harmonic_dirichlet_uniqueness (by norm_num) hU hUb hUne hspec.1 hu hspec.2.1 huc
        (fun x hx => by rw [hspec.2.2 ⟨x, hx⟩, hub ⟨x, hx⟩]) y (subset_closure hy)
    let L₀_lin : X' →ₗ[ℝ] ℝ :=
      { toFun := evalFun
        map_add' := fun f g => by
          have hf := Classical.choose_spec f.2
          have hg := Classical.choose_spec g.2
          exact heval_eq (f + g) (Classical.choose f.2 + Classical.choose g.2)
            (hf.1.add hg.1) (hf.2.1.add hg.2.1)
            (fun x => by
              change Classical.choose f.2 x.1 + Classical.choose g.2 x.1 = f.1 x + g.1 x
              rw [hf.2.2 x, hg.2.2 x])
        map_smul' := fun c f => by
          have hf := Classical.choose_spec f.2
          exact heval_eq (c • f) (c • Classical.choose f.2)
            (fun x hx => (hf.1 x hx).const_smul) (hf.2.1.const_smul c)
            (fun x => by
              change c * Classical.choose f.2 x.1 = c * f.1 x
              rw [hf.2.2 x]) }
    have hL₀_bound : ∀ f : X', ‖L₀_lin f‖ ≤ 1 * ‖f‖ := by
      intro f
      have hf := Classical.choose_spec f.2
      obtain ⟨x₁, hx₁, hmax₁⟩ :=
        (harmonic_weak_maximum_principle (by norm_num) hU hUb hUne hf.1 hf.2.1).1
      obtain ⟨x₂, hx₂, hmax₂⟩ :=
        (harmonic_weak_maximum_principle (by norm_num) hU hUb hUne hf.1.neg hf.2.1.neg).1
      have hle₁ : Classical.choose f.2 y ≤ ‖f.1‖ := by
        calc Classical.choose f.2 y
            ≤ Classical.choose f.2 x₁ := hmax₁ y (subset_closure hy)
          _ = f.1 ⟨x₁, hx₁⟩ := hf.2.2 ⟨x₁, hx₁⟩
          _ ≤ |f.1 ⟨x₁, hx₁⟩| := le_abs_self _
          _ = ‖f.1 ⟨x₁, hx₁⟩‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f.1‖ := ContinuousMap.norm_coe_le_norm f.1 ⟨x₁, hx₁⟩
      have hle₂ : -Classical.choose f.2 y ≤ ‖f.1‖ := by
        calc -Classical.choose f.2 y
            ≤ -Classical.choose f.2 x₂ := hmax₂ y (subset_closure hy)
          _ = -f.1 ⟨x₂, hx₂⟩ := by rw [hf.2.2 ⟨x₂, hx₂⟩]
          _ ≤ |f.1 ⟨x₂, hx₂⟩| := neg_le_abs _
          _ = ‖f.1 ⟨x₂, hx₂⟩‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f.1‖ := ContinuousMap.norm_coe_le_norm f.1 ⟨x₂, hx₂⟩
      rw [one_mul, Real.norm_eq_abs]
      change |Classical.choose f.2 y| ≤ ‖f.1‖
      exact abs_le.mpr ⟨by linarith, hle₁⟩
    let L₀ : StrongDual ℝ X' := L₀_lin.mkContinuous 1 hL₀_bound
    -- Hahn–Banach extension to `C(frontier U, ℝ)`
    obtain ⟨L, hL_ext, _hL_norm⟩ := exists_extension_norm_eq X' L₀
    -- Define `k z = L (logMap (frontier U) z)`
    let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => L (logMap (frontier U) z)
    have hk_harm : HarmonicOnNhd k (frontier U)ᶜ := harmonicOnNhd_comp_logMap hK L
    have hU_sub_compl : U ⊆ (frontier U)ᶜ := fun x hx hfx =>
      hfx.2 (hU.interior_eq.symm ▸ hx)
    have hk_harm_U : HarmonicOnNhd k U := fun z hz => hk_harm z (hU_sub_compl hz)
    -- Identity (4.9.3): for `z ∉ closure U`, `k z = Real.log ‖y - z‖`
    have hk_ext : ∀ z ∉ closure U, k z = Real.log ‖y - z‖ := by
      intro z hz
      have hzf : z ∉ frontier U := fun h => hz (frontier_subset_closure h)
      have hcont_z : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) => Real.log ‖x - z‖)
          (closure U) := by
        refine (continuousOn_id.sub continuousOn_const).norm.log fun x hx => ?_
        refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq => hz ?_)
        change x = z at heq
        rwa [← heq]
      have hmem : logMap (frontier U) z ∈ X' := by
        refine ⟨fun x => Real.log ‖x - z‖, ?_, hcont_z, ?_⟩
        · intro x hx
          have hne : x ≠ z := fun heq => hz (subset_closure (by rwa [← heq]))
          exact harmonicOnNhd_log_norm_sub z x hne
        · intro x
          rw [logMap_apply hzf, norm_sub_rev]
      have h1 : L (logMap (frontier U) z) = L₀ ⟨logMap (frontier U) z, hmem⟩ :=
        hL_ext ⟨logMap (frontier U) z, hmem⟩
      rw [show k z = L (logMap (frontier U) z) from rfl, h1]
      exact heval_eq ⟨logMap (frontier U) z, hmem⟩ (fun x => Real.log ‖x - z‖)
        (fun x hx => harmonicOnNhd_log_norm_sub z x
          (fun heq => hz (subset_closure (by rwa [← heq]))))
        hcont_z (fun x => by rw [logMap_apply hzf, norm_sub_rev])
    -- Extend `k` to `h` on `closure U` by setting `h z = Real.log ‖y - z‖` outside `U`
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => if z ∈ U then k z else Real.log ‖y - z‖
    refine ⟨h, ?_, ?_, ?_⟩
    · -- Harmonic on `U`
      intro z hz
      have heq : h =ᶠ[𝓝 z] k := by
        filter_upwards [hU.mem_nhds hz] with w hw
        simp [h, hw]
      exact harmonicAt_congr (hk_harm_U z hz) heq
    · -- Continuous on `closure U`
      intro z₀ hz₀
      by_cases hz₀U : z₀ ∈ U
      · have heq : h =ᶠ[𝓝 z₀] k := by
          filter_upwards [hU.mem_nhds hz₀U] with w hw
          simp [h, hw]
        have hk_cont : ContinuousAt k z₀ := (hk_harm_U z₀ hz₀U).1.continuousAt
        exact (hk_cont.congr heq.symm).continuousWithinAt
      · have hz₀f : z₀ ∈ frontier U := ⟨hz₀, by rwa [hU.interior_eq]⟩
        have hyz₀ : y ≠ z₀ := fun heq => hz₀U (heq ▸ hy)
        have hh_val : h z₀ = Real.log ‖y - z₀‖ := by simp [h, hz₀U]
        -- Split `closure U = U ∪ frontier U`
        have hcl_eq : closure U = U ∪ frontier U := by
          ext x
          simp only [mem_union, frontier, Set.mem_sdiff, hU.interior_eq]
          exact ⟨fun hx => by by_cases hxU : x ∈ U <;> simp [hxU, hx],
            fun hx => hx.elim (fun h => subset_closure h) And.left⟩
        rw [ContinuousWithinAt, hh_val, hcl_eq, nhdsWithin_union, tendsto_sup]
        constructor
        · -- Limit along `𝓝[U] z₀` via Condition (P)
          obtain ⟨r, hr_ext, hr_tend, hr_unif⟩ := hP z₀ hz₀f
          -- `k (r z) → Real.log ‖y - z₀‖` along `𝓝[U] z₀`
          have hlog_tend : Tendsto (fun z => Real.log ‖y - r z‖) (𝓝[U] z₀)
              (𝓝 (Real.log ‖y - z₀‖)) := by
            have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖y - w‖) z₀ :=
              ((continuous_const.sub continuous_id).norm.continuousAt.log
                (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz₀)))
            exact hcont.tendsto.comp hr_tend
          have hkr_tend : Tendsto (fun z => k (r z)) (𝓝[U] z₀) (𝓝 (Real.log ‖y - z₀‖)) := by
            refine hlog_tend.congr' ?_
            filter_upwards [hr_ext] with z hz
            exact (hk_ext (r z) hz).symm
          -- `logMap (frontier U) z - logMap (frontier U) (r z) → 0` along `𝓝[U] z₀`
          have hdiff_tend : Tendsto (fun z => logMap (frontier U) z - logMap (frontier U) (r z))
              (𝓝[U] z₀) (𝓝 0) := by
            rw [Metric.tendsto_nhds]
            intro η hη
            -- Continuity of `Real.log` at `1`
            have hlog1 : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
            rw [Metric.continuousAt_iff] at hlog1
            obtain ⟨ε, hε, hεlog⟩ := hlog1 (η / 2) (half_pos hη)
            filter_upwards [self_mem_nhdsWithin, hr_ext, hr_unif ε hε] with z hzU hrz hratio
            have hzf : z ∉ frontier U := hU_sub_compl hzU
            have hrzf : r z ∉ frontier U := fun hm => hrz (frontier_subset_closure hm)
            rw [dist_zero_right]
            have hle : ‖logMap (frontier U) z - logMap (frontier U) (r z)‖ ≤ η / 2 := by
              rw [ContinuousMap.norm_le _ (half_pos hη).le]
              intro x
              simp only [ContinuousMap.sub_apply, logMap_apply hzf, logMap_apply hrzf,
                Real.norm_eq_abs]
              have hnz1 : ‖z - x.1‖ ≠ 0 :=
                norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun heq => hzf (heq ▸ x.2)))
              have hnz2 : ‖r z - x.1‖ ≠ 0 :=
                norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun heq => hrzf (heq ▸ x.2)))
              rw [← Real.log_div hnz1 hnz2]
              have hlt := hεlog (by simpa [Real.dist_eq] using hratio x.1 x.2)
              simpa [Real.dist_eq, Real.log_one] using hlt.le
            linarith
          have hk_diff_tend : Tendsto (fun z => k z - k (r z)) (𝓝[U] z₀) (𝓝 0) := by
            have hL_tend : Tendsto (fun z => L (logMap (frontier U) z - logMap (frontier U) (r z)))
                (𝓝[U] z₀) (𝓝 (L 0)) := L.continuous.continuousAt.tendsto.comp hdiff_tend
            simpa [k, map_sub, map_zero] using hL_tend
          have hk_tend : Tendsto k (𝓝[U] z₀) (𝓝 (Real.log ‖y - z₀‖)) := by
            have hadd := hk_diff_tend.add hkr_tend
            simpa using hadd
          refine hk_tend.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hzU
          simp [h, hzU]
        · -- Limit along `𝓝[frontier U] z₀`
          have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖y - w‖) z₀ :=
            ((continuous_const.sub continuous_id).norm.continuousAt.log
              (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz₀)))
          refine hcont.continuousWithinAt.tendsto.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hzf
          have hzU : z ∉ U := fun hm => hU_sub_compl hm hzf
          simp [h, hzU]
    · -- Boundary values
      intro x hxf
      have hxU : x ∉ U := fun hm => hU_sub_compl hm hxf
      simp [h, hxU]
  -- Assemble `G(x, y) = -Real.log ‖x - y‖ + h_y(x)` for `y ∈ U`
  choose h hh_harm hh_cont hh_bd using hexists_h
  refine ⟨fun x y => if hy : y ∈ U then -Real.log ‖x - y‖ + h y hy x else 0, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    refine ⟨h y hy, hh_harm y hy, fun x _ => ?_⟩
    simp [laplaceFundamentalKernel, hy]
  · intro y hy
    have hlog_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) => -Real.log ‖x - y‖)
        (closure U \ {y}) := by
      refine ((continuousOn_id.sub continuousOn_const).norm.log fun x hx => ?_).neg
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.2)
    have hh_sub : ContinuousOn (h y hy) (closure U \ {y}) :=
      (hh_cont y hy).mono Set.sdiff_subset
    exact (hlog_cont.add hh_sub).congr (fun x _ => by simp [hy])
  · intro y hy x hxf
    simp [hy, hh_bd y hy x hxf, norm_sub_rev]

end

end PDEBase.Elliptic
