/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Holder.Taylor

/-!
# Challenge: Taylor polynomials on normed spaces

Targets from `AnalysisBase.Holder.TaylorJets`: derivatives along a ray, the derivatives and the
diagonal jets of the Taylor polynomial `taylorPoly`, its remainder bounds for a bounded
`(k + 1)`-st derivative and for a Hölder `k`-th derivative, and changes of variables. The
statements are the proved ones, with `sorry` for their proofs.
-/

set_option autoImplicit false

open Finset
open scoped Nat

namespace AnalysisBase.Holder

/-- **Derivatives along a ray.** If `u` is `Cʲ` at `x₀ + t • e`, the `j`-th derivative of
`s ↦ u (x₀ + s • e)` at `t` is `Dʲu(x₀ + t • e)[e]ʲ`. -/
theorem iteratedDeriv_comp_add_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : ℕ} {u : E → F} {x₀ e : E} {t : ℝ}
    (hu : ContDiffAt ℝ j u (x₀ + t • e)) :
    iteratedDeriv j (fun s : ℝ => u (x₀ + s • e)) t =
      iteratedFDeriv ℝ j u (x₀ + t • e) (fun _ => e) := by
  sorry

/-- Derivatives along a ray, for `u` of class `Cʲ` on an open set `U`. -/
theorem iteratedDeriv_comp_add_smul_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : ℕ} {u : E → F} {U : Set E}
    (hU : IsOpen U) (hu : ContDiffOn ℝ j u U) {x₀ e : E} {t : ℝ} (hx : x₀ + t • e ∈ U) :
    iteratedDeriv j (fun s : ℝ => u (x₀ + s • e)) t =
      iteratedFDeriv ℝ j u (x₀ + t • e) (fun _ => e) := by
  sorry

/-- The Taylor polynomial is smooth. -/
theorem contDiff_taylorPoly {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (u : E → F) (x₀ : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (taylorPoly k u x₀) := by
  sorry

/-- The derivatives of order larger than `k` of the order-`k` Taylor polynomial vanish. -/
theorem iteratedFDeriv_taylorPoly_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (u : E → F) (x₀ : E) {m : ℕ} (hm : k < m)
    (x : E) : iteratedFDeriv ℝ m (taylorPoly k u x₀) x = 0 := by
  sorry

/-- The Taylor polynomial of order `k` is annihilated by `D^{k+1}`. -/
theorem iteratedFDeriv_taylorPoly_succ {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (u : E → F) (x₀ : E) (x : E) :
    iteratedFDeriv ℝ (k + 1) (taylorPoly k u x₀) x = 0 := by
  sorry

/-- The `k`-th derivative of the order-`k` Taylor polynomial is constant. -/
theorem iteratedFDeriv_taylorPoly_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (u : E → F) (x₀ x : E) :
    iteratedFDeriv ℝ k (taylorPoly k u x₀) x = iteratedFDeriv ℝ k (taylorPoly k u x₀) x₀ := by
  sorry

/-- Along the ray `s ↦ x₀ + s • w`, the Taylor polynomial is a polynomial in `s`. -/
theorem taylorPoly_add_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (u : E → F) (x₀ w : E) (s : ℝ) :
    taylorPoly k u x₀ (x₀ + s • w) =
      ∑ j ∈ range (k + 1), ((j ! : ℝ)⁻¹ * s ^ j) • iteratedFDeriv ℝ j u x₀ (fun _ => w) := by
  sorry

/-- **Diagonal jets.** The diagonal jets of `taylorPoly k u x₀` at `x₀`, up to order `k`, agree
with those of `u`. -/
theorem iteratedFDeriv_taylorPoly_diag {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (u : E → F) (x₀ w : E) {i : ℕ} (hi : i ≤ k) :
    iteratedFDeriv ℝ i (taylorPoly k u x₀) x₀ (fun _ => w) =
      iteratedFDeriv ℝ i u x₀ (fun _ => w) := by
  sorry

/-- The Taylor polynomial takes the value `u x₀` at `x₀`. -/
theorem taylorPoly_self {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (u : E → F) (x₀ : E) : taylorPoly k u x₀ x₀ = u x₀ := by
  sorry

/-- The `k`-th derivative of the order-`k` Taylor polynomial is constant, with diagonal values
`Dᵏu(x₀)[w]ᵏ`. -/
theorem iteratedFDeriv_taylorPoly_const_diag {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (u : E → F) (x₀ x w : E) :
    iteratedFDeriv ℝ k (taylorPoly k u x₀) x (fun _ => w) =
      iteratedFDeriv ℝ k u x₀ (fun _ => w) := by
  sorry

/-- **Remainder bound.** If `u` is `C^{k+1}` on a convex open set `U ∋ x₀` with
`‖D^{k+1}u‖ ≤ M` on `U`, then `‖u x - taylorPoly k u x₀ x‖ ≤ M / (k+1)! * ‖x - x₀‖ ^ (k+1)`
for `x ∈ U`. -/
theorem norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {u : E → F} {U : Set E}
    {x₀ x : E} {M : ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) u U) (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    (hM : ∀ z ∈ U, ‖iteratedFDeriv ℝ (k + 1) u z‖ ≤ M) :
    ‖u x - taylorPoly k u x₀ x‖ ≤ M / (k + 1)! * ‖x - x₀‖ ^ (k + 1) := by
  sorry

/-- **Hölder remainder.** If `k ≥ 1`, `u` is `Cᵏ` on a convex open `U ∋ x₀` and
`‖Dᵏu(a) - Dᵏu(b)‖ ≤ C ‖a - b‖ ^ β` on `U` with `0 < β` (the bound `β ≤ 1` is not needed), then
`‖u x - taylorPoly k u x₀ x‖ ≤ C / k! * ‖x - x₀‖ ^ (k + β)` for `x ∈ U`. -/
theorem norm_sub_taylorPoly_le_of_holder {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} (hk : 1 ≤ k) {u : E → F} {U : Set E}
    {x₀ x : E} {C β : ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hu : ContDiffOn ℝ k u U) (hx₀ : x₀ ∈ U) (hx : x ∈ U) (hβ : 0 < β)
    (hC : ∀ a ∈ U, ∀ b ∈ U,
      ‖iteratedFDeriv ℝ k u a - iteratedFDeriv ℝ k u b‖ ≤ C * ‖a - b‖ ^ β) :
    ‖u x - taylorPoly k u x₀ x‖ ≤ C / k ! * ‖x - x₀‖ ^ ((k : ℝ) + β) := by
  sorry

/-- If all jets of order at most `k` vanish at `x₀`, a Hölder bound on `Dᵏu` gives
`‖u x‖ ≤ C / k! * ‖x - x₀‖ ^ (k + β)`. -/
theorem norm_le_of_holder_of_iteratedFDeriv_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} (hk : 1 ≤ k) {u : E → F}
    {U : Set E} {x₀ x : E} {C β : ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hu : ContDiffOn ℝ k u U) (hx₀ : x₀ ∈ U) (hx : x ∈ U) (hβ : 0 < β)
    (hC : ∀ a ∈ U, ∀ b ∈ U,
      ‖iteratedFDeriv ℝ k u a - iteratedFDeriv ℝ k u b‖ ≤ C * ‖a - b‖ ^ β)
    (hjet : ∀ j ≤ k, iteratedFDeriv ℝ j u x₀ = 0) :
    ‖u x‖ ≤ C / k ! * ‖x - x₀‖ ^ ((k : ℝ) + β) := by
  sorry

/-- An affine change of variables commutes with taking Taylor polynomials: for a continuous
linear equivalence `L` and `A z = b + L z`, the Taylor polynomial of `u ∘ A` at `z₀` is the
Taylor polynomial of `u` at `A z₀`, composed with `A`. -/
theorem taylorPoly_comp_affine {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G ≃L[ℝ] E) (b : E) (k : ℕ) (u : E → F) (z₀ z : G) :
    taylorPoly k (fun y => u (b + L y)) z₀ z = taylorPoly k u (b + L z₀) (b + L z) := by
  sorry

/-- **Change of variables.** For `ρ ≠ 0` and `v y = u (x₀ + ρ • y)`,
`taylorPoly k v 0 y = taylorPoly k u x₀ (x₀ + ρ • y)`. -/
theorem taylorPoly_comp_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) (u : E → F) (x₀ y : E) :
    taylorPoly k (fun y => u (x₀ + ρ • y)) 0 y = taylorPoly k u x₀ (x₀ + ρ • y) := by
  sorry

end AnalysisBase.Holder
