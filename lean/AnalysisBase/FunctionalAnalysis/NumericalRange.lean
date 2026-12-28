/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.NumericalRange

/-!
# The numerical range of an operator on a complex Hilbert space

Following Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Section 11.4, Proposition 11.33 (pp. 367-368), for `T ∈ L(H)` on a complex Hilbert
space `H`:

* `numericalRange T`: `W(T) = {(Tu, u) ; |u| = 1}`.
* `exists_inverse_norm_le_of_infDist_pos`: if `dist(λ, W(T)) = α > 0` then `T - λ I` is
  invertible with `‖(T - λ I)⁻¹‖ ≤ 1 / α` (the estimate (23)).
* `spectrum_subset_closure_numericalRange`: `σ(T) ⊆ closure W(T)`.

Brezis states both with the closure: `σ(T) ⊂ closure W(T)`, and (23) for `λ ∉ closure W(T)`,
which is the same as `dist(λ, W(T)) > 0`. The closure matters: on `ℓ²` let
`T e_n = e_n / (n + 1)`; then `(Tu, u) = Σ |u_n|² / (n + 1) > 0` for every unit `u`, so
`0 ∉ W(T)`, yet `T` is not surjective, so `0 ∈ σ(T)`. The convexity of `W(T)` (Toeplitz-
Hausdorff, which Brezis cites without proof) is not formalized here.

Mathlib's inner product is conjugate linear in the first variable, Brezis's is linear in the
first. Brezis's `(Tu, u)` is therefore `⟪u, T u⟫_ℂ` below, so that `numericalRange` is the same
set as in the book.
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

section NumericalRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Mathlib's spectrum of an operator on a Banach space is Brezis's
`{μ | T - μ I is not bijective}`. -/
private lemma mem_spectrum_iff_not_bijective [CompleteSpace H] (T : H →L[ℂ] H) (μ : ℂ) :
    μ ∈ spectrum ℂ T ↔ ¬ Function.Bijective (T - μ • (1 : H →L[ℂ] H)) := by
  rw [spectrum.mem_iff, ← ContinuousLinearMap.isUnit_iff_bijective]
  have : algebraMap ℂ (H →L[ℂ] H) μ - T = -(T - μ • (1 : H →L[ℂ] H)) := by
    rw [Algebra.algebraMap_eq_smul_one]; abel
  rw [this, IsUnit.neg_iff]

/-- The key coercivity estimate: if `ε ≤ |(Tu, u) - λ|` for unit `u`, then
`ε |x|² ≤ |(Tx - λx, x)|` for all `x`. -/
private lemma coercive_of_forall_unit {T : H →L[ℂ] H} {l : ℂ} {ε : ℝ}
    (h : ∀ u : H, ‖u‖ = 1 → ε ≤ ‖⟪u, T u⟫_ℂ - l‖) (x : H) :
    ε * ‖x‖ ^ 2 ≤ ‖⟪(T - l • (1 : H →L[ℂ] H)) x, x⟫_ℂ‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set c : ℝ := ‖x‖⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 hn
  set u : H := (c : ℂ) • x with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul]; simp [hc, hn.ne']
  have h1 := h u hu1
  set a : ℂ := ⟪x, T x⟫_ℂ with ha
  have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have e1 : ⟪u, T u⟫_ℂ = ((c ^ 2 : ℝ) : ℂ) * a := by
    rw [hu, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ha]
    push_cast; ring
  have e2 : ⟪(T - l • (1 : H →L[ℂ] H)) x, x⟫_ℂ =
      (starRingEnd ℂ) (a - l * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← inner_conj_symm, sub_apply, inner_sub_right,
      smul_apply, one_apply_eq_self, inner_smul_right, hxx]
  have e3 : ‖⟪(T - l • (1 : H →L[ℂ] H)) x, x⟫_ℂ‖ = ‖a - l * ((‖x‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [e2, RCLike.norm_conj]
  have e4 : ⟪u, T u⟫_ℂ - l = ((c ^ 2 : ℝ) : ℂ) * (a - l * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
    rw [e1]
    have : (c ^ 2 : ℝ) * ‖x‖ ^ 2 = 1 := by
      rw [hc, ← mul_pow, inv_mul_cancel₀ hn.ne']; simp
    have h' : ((c ^ 2 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast this
    linear_combination l * h'
  rw [e4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  rw [e3]
  have hpos : 0 < c ^ 2 := by positivity
  have : ε * ‖x‖ ^ 2 ≤ c ^ 2 * ‖a - l * ((‖x‖ ^ 2 : ℝ) : ℂ)‖ * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have e5 : c ^ 2 * ‖x‖ ^ 2 = 1 := by
    rw [hc, ← mul_pow, inv_mul_cancel₀ hn.ne']; simp
  calc ε * ‖x‖ ^ 2 ≤ c ^ 2 * ‖a - l * ((‖x‖ ^ 2 : ℝ) : ℂ)‖ * ‖x‖ ^ 2 := this
    _ = (c ^ 2 * ‖x‖ ^ 2) * ‖a - l * ((‖x‖ ^ 2 : ℝ) : ℂ)‖ := by ring
    _ = ‖a - l * ((‖x‖ ^ 2 : ℝ) : ℂ)‖ := by rw [e5, one_mul]

/-- If `ε ≤ |(Tu, u) - λ|` on the unit sphere with `ε > 0`, then `T - λ I` is invertible with
`|Tu - λu| ≥ ε |u|` and inverse of norm at most `1/ε` (the proof of Brezis, Prop. 11.33). -/
private lemma invertible_of_forall_unit [CompleteSpace H] {T : H →L[ℂ] H} {l : ℂ} {ε : ℝ}
    (hε : 0 < ε) (h : ∀ u : H, ‖u‖ = 1 → ε ≤ ‖⟪u, T u⟫_ℂ - l‖) :
    (∀ x : H, ε * ‖x‖ ≤ ‖(T - l • (1 : H →L[ℂ] H)) x‖) ∧
    ∃ S : H →L[ℂ] H, (T - l • (1 : H →L[ℂ] H)) * S = 1 ∧ S * (T - l • (1 : H →L[ℂ] H)) = 1 ∧
      ‖S‖ ≤ ε⁻¹ := by
  have hco := coercive_of_forall_unit h
  have hlow : ∀ x : H, ε * ‖x‖ ≤ ‖(T - l • (1 : H →L[ℂ] H)) x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := (hco x).trans (norm_inner_le_norm _ _)
    have : ε * ‖x‖ * ‖x‖ ≤ ‖(T - l • (1 : H →L[ℂ] H)) x‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_right this hn
  refine ⟨hlow, ?_⟩
  have hU : IsUnit (T - l • (1 : H →L[ℂ] H)) :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨ε, hε.le⟩)
      (by exact_mod_cast hε) fun x => by
        show ‖x‖ ^ 2 * ε ≤ _
        rw [mul_comm]; exact hco x
  obtain ⟨U, hU⟩ := hU
  refine ⟨↑U⁻¹, ?_, ?_, ?_⟩
  · rw [← hU]; exact U.mul_inv
  · rw [← hU]; exact U.inv_mul
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hε.le) fun v => ?_
    have e : (T - l • (1 : H →L[ℂ] H)) ((↑U⁻¹ : H →L[ℂ] H) v) = v := by
      rw [← hU]
      exact congrArg (fun A : H →L[ℂ] H => A v) U.mul_inv
    have := hlow ((↑U⁻¹ : H →L[ℂ] H) v)
    rw [e] at this
    rw [inv_mul_eq_div, le_div_iff₀ hε]
    linarith

variable [CompleteSpace H]

/-- Brezis, Proposition 11.33 (p. 367), the resolvent estimate (23): let `T ∈ L(H)` on a complex
Hilbert space and `λ ∈ ℂ` with `α = dist(λ, W(T)) > 0` (so `λ ∉ W(T)`). Then `T - λ I` is
bijective, `|Tu - λu| ≥ α |u|` for all `u`, and its inverse `S` satisfies `‖S‖ ≤ 1 / α`.
The hypothesis `α > 0` is the book's tacit one: for `λ ∈ closure W(T) \ W(T)` the bound reads
`1/0`, and `λ ∈ ρ(T)` can fail (see the module docstring). -/
theorem exists_inverse_norm_le_of_infDist_pos (T : H →L[ℂ] H) (l : ℂ)
    (hα : 0 < Metric.infDist l (numericalRange T)) :
    Function.Bijective (T - l • (1 : H →L[ℂ] H)) ∧
    (∀ x : H, Metric.infDist l (numericalRange T) * ‖x‖ ≤ ‖(T - l • (1 : H →L[ℂ] H)) x‖) ∧
    ∃ S : H →L[ℂ] H, (T - l • (1 : H →L[ℂ] H)) * S = 1 ∧ S * (T - l • (1 : H →L[ℂ] H)) = 1 ∧
      ‖S‖ ≤ (Metric.infDist l (numericalRange T))⁻¹ := by
  have h : ∀ u : H, ‖u‖ = 1 →
      Metric.infDist l (numericalRange T) ≤ ‖⟪u, T u⟫_ℂ - l‖ := fun u hu => by
    rw [← norm_neg, neg_sub, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨u, hu, rfl⟩
  obtain ⟨hlow, S, hS1, hS2, hS⟩ := invertible_of_forall_unit hα h
  refine ⟨?_, hlow, S, hS1, hS2, hS⟩
  rw [← ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨⟨_, S, hS1, hS2⟩, rfl⟩

/-- Brezis, Proposition 11.33 (p. 367): `σ(T) ⊆ closure W(T)`, where
`σ(T) = {μ | T - μ I is not bijective}`. This is the book's statement; without the closure
it would be false in infinite dimension. -/
theorem not_bijective_subset_closure_numericalRange (T : H →L[ℂ] H) :
    {μ : ℂ | ¬ Function.Bijective (T - μ • (1 : H →L[ℂ] H))} ⊆ closure (numericalRange T) := by
  intro μ hμ
  by_contra hcl
  rw [Metric.mem_closure_iff] at hcl
  push Not at hcl
  obtain ⟨ε, hε, hW⟩ := hcl
  have h : ∀ u : H, ‖u‖ = 1 → ε ≤ ‖⟪u, T u⟫_ℂ - μ‖ := fun u hu => by
    rw [← norm_neg, neg_sub, ← dist_eq_norm]
    exact hW _ ⟨u, hu, rfl⟩
  obtain ⟨_, S, hS1, hS2, _⟩ := invertible_of_forall_unit hε h
  apply hμ
  rw [← ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨⟨_, S, hS1, hS2⟩, rfl⟩

/-- Brezis, Proposition 11.33 (p. 367), `σ(T) ⊆ closure W(T)` for Mathlib's `spectrum ℂ T`
(see `not_bijective_subset_closure_numericalRange`). -/
theorem spectrum_subset_closure_numericalRange (T : H →L[ℂ] H) :
    spectrum ℂ T ⊆ closure (numericalRange T) := fun μ hμ =>
  not_bijective_subset_closure_numericalRange T ((mem_spectrum_iff_not_bijective T μ).1 hμ)

end NumericalRange

end AnalysisBase.FunctionalAnalysis
