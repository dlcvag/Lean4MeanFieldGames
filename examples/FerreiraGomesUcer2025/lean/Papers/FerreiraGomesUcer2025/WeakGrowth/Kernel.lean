/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Spec.Definitions

/-!
# The infimal-convolution kernel of the weak-growth theorem

Section 6 of Ferreira, Gomes and Üçer regularizes the Hamiltonian by infimal convolution with
`K/ε`, where `K(q) = |q| + |q|^α` (paper, lines 1617–1622). The paper's `|q|` is the Euclidean
norm. On `Point d` the norm `‖q‖` is the supremum norm, under which `‖q‖ + ‖q‖^α` is not
strictly convex, so the kernel here reads `|q|` as `euclNorm q`, the norm of `WithLp.toLp 2 q`
in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `euclNorm`: the Euclidean norm of a point, with the comparisons
  `norm_le_euclNorm : ‖q‖ ≤ |q|` and `euclNorm_le_sqrt_mul_norm : |q| ≤ √d ‖q‖`, and the
  Cauchy–Schwarz inequality `dotProduct_le_euclNorm_mul`.
* `kernel α`: the kernel `K(q) = |q| + |q|^α`.
* `continuous_kernel`, `kernel_zero`, `kernel_nonneg`.
* `strictConvexOn_kernel`: `K` is strictly convex for `1 < α` (paper, line 1617).
* `norm_rpow_le_kernel`: `K(q) ≥ ‖q‖^α`, used in the lower bound of `prop:boundsHepsilon`
  (paper, line 1795), and `kernel_le_sqrt`, the matching upper comparison.
* `IsSubgradient`: the subgradient inequality of a real function on `Point d`.
* `isSubgradient_kernel_zero_iff`: the subgradients of `K` at `0` are the vectors of Euclidean
  norm at most `1`, `∂K(0) = B̄₁(0)` (paper, line 1925).
* `euclNorm_le_of_isSubgradient_kernel`: every subgradient of `K` at `q` has Euclidean norm at
  most `1 + α|q|^{α-1}` (paper, line 1806), and `norm_le_of_isSubgradient_kernel`, its form in
  the supremum norm.
-/

open Filter Set Topology
open StationaryMFGChallenge

namespace Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-! ## The Euclidean norm on `Point d` -/

/-- The Euclidean norm `|q|` of a point, the norm of `q` in `EuclideanSpace ℝ (Fin d)`. The
norm `‖q‖` of `Point d` is the supremum norm. -/
noncomputable def euclNorm (q : Point d) : ℝ := ‖WithLp.toLp 2 q‖

theorem euclNorm_nonneg (q : Point d) : 0 ≤ euclNorm q := norm_nonneg _

@[simp] theorem euclNorm_zero : euclNorm (0 : Point d) = 0 := by simp [euclNorm]

theorem continuous_euclNorm : Continuous (euclNorm (d := d)) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

theorem euclNorm_add_le (p q : Point d) : euclNorm (p + q) ≤ euclNorm p + euclNorm q := by
  simpa [euclNorm] using norm_add_le (WithLp.toLp 2 p) (WithLp.toLp 2 q)

theorem euclNorm_smul (c : ℝ) (q : Point d) : euclNorm (c • q) = |c| * euclNorm q := by
  simp [euclNorm, norm_smul]

theorem euclNorm_sub_comm (p q : Point d) : euclNorm (p - q) = euclNorm (q - p) := by
  simpa [euclNorm] using norm_sub_rev (WithLp.toLp 2 p) (WithLp.toLp 2 q)

theorem euclNorm_eq_zero {q : Point d} : euclNorm q = 0 ↔ q = 0 := by
  simp [euclNorm]

/-- The supremum norm is at most the Euclidean norm. -/
theorem norm_le_euclNorm (q : Point d) : ‖q‖ ≤ euclNorm q := by
  refine (pi_norm_le_iff_of_nonneg (euclNorm_nonneg q)).2 fun i => ?_
  simpa [euclNorm] using PiLp.norm_apply_le (WithLp.toLp 2 q) i

/-- The Euclidean norm is at most `√d` times the supremum norm. -/
theorem euclNorm_le_sqrt_mul_norm (q : Point d) : euclNorm q ≤ √(d : ℝ) * ‖q‖ := by
  have hsum : ∑ i, ‖q i‖ ^ 2 ≤ (d : ℝ) * ‖q‖ ^ 2 := by
    calc ∑ i, ‖q i‖ ^ 2 ≤ ∑ _i : Fin d, ‖q‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm q i) 2
      _ = (d : ℝ) * ‖q‖ ^ 2 := by simp
  calc euclNorm q = √(∑ i, ‖q i‖ ^ 2) := by
        simp [euclNorm, EuclideanSpace.norm_eq]
    _ ≤ √((d : ℝ) * ‖q‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * ‖q‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg q)]

/-- The dot product of `g` and `q` is their Euclidean inner product. -/
theorem dotProduct_eq_inner (g q : Point d) :
    g ⬝ᵥ q = inner ℝ (WithLp.toLp 2 q) (WithLp.toLp 2 g) := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp

/-- The Cauchy–Schwarz inequality for the dot product, with Euclidean norms. -/
theorem dotProduct_le_euclNorm_mul (g q : Point d) : g ⬝ᵥ q ≤ euclNorm g * euclNorm q := by
  rw [dotProduct_eq_inner, mul_comm]
  exact real_inner_le_norm _ _

/-- The dot product of a point with itself is the square of its Euclidean norm. -/
theorem dotProduct_self_eq_euclNorm_sq (g : Point d) : g ⬝ᵥ g = euclNorm g ^ 2 := by
  rw [dotProduct_eq_inner, real_inner_self_eq_norm_sq]
  rfl

/-! ## The kernel -/

/-- The kernel `K(q) = |q| + |q|^α` of the infimal convolution (paper, line 1620), with the
Euclidean norm `|q| = euclNorm q`. -/
noncomputable def kernel (α : ℝ) (q : Point d) : ℝ := euclNorm q + euclNorm q ^ α

theorem kernel_def (α : ℝ) (q : Point d) : kernel α q = euclNorm q + euclNorm q ^ α := rfl

/-- The kernel is nonnegative. -/
theorem kernel_nonneg (α : ℝ) (q : Point d) : 0 ≤ kernel α q :=
  add_nonneg (euclNorm_nonneg q) (Real.rpow_nonneg (euclNorm_nonneg q) α)

/-- The kernel vanishes at `0`. -/
@[simp] theorem kernel_zero {α : ℝ} (hα : α ≠ 0) : kernel α (0 : Point d) = 0 := by
  simp [kernel, Real.zero_rpow hα]

/-- The kernel is continuous. -/
theorem continuous_kernel {α : ℝ} (hα : 0 ≤ α) : Continuous (kernel (d := d) α) :=
  continuous_euclNorm.add (continuous_euclNorm.rpow_const fun _ => Or.inr hα)

/-- `K(q) ≥ |q|`. -/
theorem euclNorm_le_kernel (α : ℝ) (q : Point d) : euclNorm q ≤ kernel α q :=
  le_add_of_nonneg_right (Real.rpow_nonneg (euclNorm_nonneg q) α)

/-- `K(q) ≥ |q|^α`. -/
theorem euclNorm_rpow_le_kernel (α : ℝ) (q : Point d) : euclNorm q ^ α ≤ kernel α q :=
  le_add_of_nonneg_left (euclNorm_nonneg q)

/-- `K(q) ≥ ‖q‖^α` with the supremum norm (paper, line 1795, where `K(q) ≥ |q|^α`). -/
theorem norm_rpow_le_kernel {α : ℝ} (hα : 0 ≤ α) (q : Point d) : ‖q‖ ^ α ≤ kernel α q :=
  (Real.rpow_le_rpow (norm_nonneg q) (norm_le_euclNorm q) hα).trans
    (euclNorm_rpow_le_kernel α q)

/-- `K(q) ≥ ‖q‖` with the supremum norm. -/
theorem norm_le_kernel (α : ℝ) (q : Point d) : ‖q‖ ≤ kernel α q :=
  (norm_le_euclNorm q).trans (euclNorm_le_kernel α q)

/-- The upper comparison of the kernel with the supremum norm:
`K(q) ≤ √d ‖q‖ + (√d ‖q‖)^α`. -/
theorem kernel_le_sqrt {α : ℝ} (hα : 0 ≤ α) (q : Point d) :
    kernel α q ≤ √(d : ℝ) * ‖q‖ + (√(d : ℝ) * ‖q‖) ^ α :=
  add_le_add (euclNorm_le_sqrt_mul_norm q)
    (Real.rpow_le_rpow (euclNorm_nonneg q) (euclNorm_le_sqrt_mul_norm q) hα)

/-- The profile `s ↦ s + s^α` is strictly convex on `[0, ∞)` for `1 < α`. -/
private theorem strictConvexOn_profile {α : ℝ} (hα : 1 < α) :
    StrictConvexOn ℝ (Ici 0) fun s : ℝ => s + s ^ α :=
  (convexOn_id (convex_Ici 0)).add_strictConvexOn (strictConvexOn_rpow hα)

/-- The profile `s ↦ s + s^α` is strictly increasing on `[0, ∞)` for `0 < α`. -/
private theorem strictMonoOn_profile {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun s : ℝ => s + s ^ α) (Ici 0) := fun _ hs _ _ hst =>
  add_lt_add hst (Real.rpow_lt_rpow hs hst hα)

/-- The kernel is strictly convex for `1 < α` (paper, line 1617). The Euclidean space is
strictly convex, so a midpoint of two distinct points of equal norm has smaller norm; for
points of different norms the strict convexity of `s ↦ s + s^α` gives the strict
inequality. -/
theorem strictConvexOn_kernel {α : ℝ} (hα : 1 < α) :
    StrictConvexOn ℝ univ (kernel (d := d) α) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  set X : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  set Y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  have hXY : X ≠ Y := fun h => hxy (WithLp.toLp_injective 2 h)
  have hk : ∀ z : Point d, kernel α z = (fun s : ℝ => s + s ^ α) (euclNorm z) := fun _ => rfl
  have hcomb : euclNorm (a • x + b • y) = ‖a • X + b • Y‖ := by simp [euclNorm, X, Y]
  have htri : ‖a • X + b • Y‖ ≤ a * ‖X‖ + b * ‖Y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have hmono := strictMonoOn_profile (zero_lt_one.trans hα)
  simp only [hk, smul_eq_mul]
  rw [hcomb]
  change ‖a • X + b • Y‖ + ‖a • X + b • Y‖ ^ α < a * (‖X‖ + ‖X‖ ^ α) + b * (‖Y‖ + ‖Y‖ ^ α)
  by_cases hn : ‖X‖ = ‖Y‖
  · have hlt : ‖a • X + b • Y‖ < ‖X‖ :=
      norm_combo_lt_of_ne le_rfl hn.symm.le hXY ha hb hab
    have := hmono (norm_nonneg _) (norm_nonneg _) hlt
    calc _ < ‖X‖ + ‖X‖ ^ α := this
      _ = a * (‖X‖ + ‖X‖ ^ α) + b * (‖Y‖ + ‖Y‖ ^ α) := by
        rw [← hn, ← add_mul, hab, one_mul]
  · have hstrict := (strictConvexOn_profile hα).2 (mem_Ici.2 (norm_nonneg X))
      (mem_Ici.2 (norm_nonneg Y)) hn ha hb hab
    simp only [smul_eq_mul] at hstrict
    refine lt_of_le_of_lt ?_ hstrict
    exact hmono.monotoneOn (norm_nonneg _)
      (mem_Ici.2 (by positivity)) htri

/-- The kernel is convex for `1 < α`. -/
theorem convexOn_kernel {α : ℝ} (hα : 1 < α) : ConvexOn ℝ univ (kernel (d := d) α) :=
  (strictConvexOn_kernel hα).convexOn

/-! ## Subgradients -/

/-- `g` is a subgradient of `f` at `q`: `f(q) + g · (q' − q) ≤ f(q')` for every `q'`. -/
def IsSubgradient (f : Point d → ℝ) (g q : Point d) : Prop :=
  ∀ q' : Point d, f q + g ⬝ᵥ (q' - q) ≤ f q'

/-- Every vector of Euclidean norm at most `1` is a subgradient of the kernel at `0`. -/
theorem isSubgradient_kernel_zero {α : ℝ} (hα : α ≠ 0) {g : Point d} (hg : euclNorm g ≤ 1) :
    IsSubgradient (kernel α) g 0 := fun q => by
  rw [kernel_zero hα, zero_add, sub_zero]
  calc g ⬝ᵥ q ≤ euclNorm g * euclNorm q := dotProduct_le_euclNorm_mul g q
    _ ≤ 1 * euclNorm q := mul_le_mul_of_nonneg_right hg (euclNorm_nonneg q)
    _ = euclNorm q := one_mul _
    _ ≤ kernel α q := euclNorm_le_kernel α q

/-- Every vector with `√d ‖g‖ ≤ 1` in the supremum norm is a subgradient of the kernel
at `0`. -/
theorem isSubgradient_kernel_zero_of_sqrt_mul_norm_le {α : ℝ} (hα : α ≠ 0) {g : Point d}
    (hg : √(d : ℝ) * ‖g‖ ≤ 1) : IsSubgradient (kernel α) g 0 :=
  isSubgradient_kernel_zero hα ((euclNorm_le_sqrt_mul_norm g).trans hg)

/-- Every subgradient of the kernel at `q` has Euclidean norm at most `1 + α|q|^{α-1}`
(paper, line 1806). Along the unit vector `v = g/|g|`, the subgradient inequality and the
triangle inequality give `|g| ≤ 1 + ((|q| + t)^α − |q|^α)/t` for `t > 0`, and the right side
tends to `1 + α|q|^{α-1}` as `t → 0⁺`. -/
theorem euclNorm_le_of_isSubgradient_kernel {α : ℝ} (hα : 1 < α) {g q : Point d}
    (hg : IsSubgradient (kernel α) g q) :
    euclNorm g ≤ 1 + α * euclNorm q ^ (α - 1) := by
  set r := euclNorm q
  set c := euclNorm g
  have hr : 0 ≤ r := euclNorm_nonneg q
  rcases (euclNorm_nonneg g).eq_or_lt with hc | hc
  · have hc0 : c = 0 := hc.symm
    have : 0 ≤ α * r ^ (α - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg hr _)
    linarith
  -- The slope bound along `v = c⁻¹ • g`, for every `t > 0`.
  have hslope : ∀ t : ℝ, 0 < t → c - 1 ≤ t⁻¹ • ((r + t) ^ α - r ^ α) := by
    intro t ht
    have hsub := hg (q + (t * c⁻¹) • g)
    have hdot : g ⬝ᵥ (q + (t * c⁻¹) • g - q) = t * c := by
      rw [add_sub_cancel_left, dotProduct_smul, dotProduct_self_eq_euclNorm_sq, smul_eq_mul]
      change t * c⁻¹ * c ^ 2 = t * c
      field_simp
    have hnorm : euclNorm (q + (t * c⁻¹) • g) ≤ r + t := by
      refine (euclNorm_add_le _ _).trans ?_
      rw [euclNorm_smul, abs_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hc.ne',
        mul_one]
    have hK : kernel α (q + (t * c⁻¹) • g) ≤ (r + t) + (r + t) ^ α :=
      add_le_add hnorm
        (Real.rpow_le_rpow (euclNorm_nonneg _) hnorm (by linarith))
    rw [hdot, kernel_def] at hsub
    rw [smul_eq_mul, le_inv_mul_iff₀ ht]
    linarith
  have hderiv : HasDerivAt (fun s : ℝ => s ^ α) (α * r ^ (α - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inr hα.le)
  have hlim := hderiv.tendsto_slope_zero_right
  have : c - 1 ≤ α * r ^ (α - 1) :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hslope t ht)
  linarith

/-- The subgradients of the kernel at `0` are exactly the vectors of Euclidean norm at
most `1`: `∂K(0) = B̄₁(0)` (paper, line 1925). -/
theorem isSubgradient_kernel_zero_iff {α : ℝ} (hα : 1 < α) {g : Point d} :
    IsSubgradient (kernel α) g 0 ↔ euclNorm g ≤ 1 := by
  refine ⟨fun hg => ?_, isSubgradient_kernel_zero (by linarith)⟩
  have h := euclNorm_le_of_isSubgradient_kernel hα hg
  rwa [euclNorm_zero, Real.zero_rpow (by linarith), mul_zero, add_zero] at h

/-- Every subgradient of the kernel at `q` has supremum norm at most
`1 + α (√d ‖q‖)^{α-1}`. -/
theorem norm_le_of_isSubgradient_kernel {α : ℝ} (hα : 1 < α) {g q : Point d}
    (hg : IsSubgradient (kernel α) g q) :
    ‖g‖ ≤ 1 + α * (√(d : ℝ) * ‖q‖) ^ (α - 1) := by
  refine (norm_le_euclNorm g).trans ((euclNorm_le_of_isSubgradient_kernel hα hg).trans ?_)
  have h1 := Real.rpow_le_rpow (euclNorm_nonneg q) (euclNorm_le_sqrt_mul_norm q)
    (by linarith : 0 ≤ α - 1)
  have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ α)
  linarith

end Papers.FerreiraGomesUcer2025.WeakGrowth
