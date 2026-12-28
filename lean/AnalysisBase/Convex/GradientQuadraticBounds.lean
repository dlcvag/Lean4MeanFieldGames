/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Quadratic bounds from a monotone or Lipschitz gradient

Segment calculus for a function `f` with derivative `D z` at every point `z`.

* `AnalysisBase.Convex.tangent_quad_le_of_strongMonotone`: if
  `c * Q (z₁ - z₂) ≤ (D z₁ - D z₂) (z₁ - z₂)` for a quantity `Q` homogeneous of degree two, then
  `f x + D x (y - x) + c / 2 * Q (y - x) ≤ f y`. With `Q = ‖·‖²` this is the lower quadratic
  bound of a strongly monotone gradient, and with `Q (x, a) = ‖a‖²` the joint version for a
  function strongly monotone in `a` only.
* `AnalysisBase.Convex.abs_sub_tangent_le_of_lipschitz` (descent lemma): if `z ↦ D z` is
  `L`-Lipschitz, then `|f y - f x - D x (y - x)| ≤ L / 2 * ‖y - x‖²`.
* `AnalysisBase.Convex.uniform_convex_of_subgradient`: a field `g` with
  `f z + g z (w - z) + c / 2 * Q (w - z) ≤ f w` gives
  `f (a • z₁ + b • z₂) + c / 2 * a * b * Q (z₁ - z₂) ≤ a * f z₁ + b * f z₂`.
* `AnalysisBase.Convex.strongConvexOn_of_strongMonotone_fderiv`: Mathlib's `StrongConvexOn` from a
  strongly monotone derivative, and `convexOn_of_subgradient` for `c = 0`.
* Hilbert-space forms for a gradient `∇f` (`HasGradientAt`).

TauCeti proves the converse (strong convexity gives the tangent bound) as
`StrongConvexOn.add_add_le_of_hasFDerivWithinAt`. For a differentiable function, convexity from
a tangent bound is `AnalysisBase.Convex.convexOn_iff_tangent_le`.
-/

open Set

namespace AnalysisBase.Convex

section Normed

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The point of the segment from `x` to `y`, as a function of the parameter. -/
private theorem hasDerivAt_segment (x y : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
  simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x

private theorem hasDerivAt_quad (c : ℝ) (q : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c / 2 * s ^ 2 * q) (c * t * q) t := by
  have hp := ((hasDerivAt_pow 2 t).const_mul (c / 2)).mul_const q
  refine hp.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private theorem hasDerivAt_remainder {f : G → ℝ} {D : G → StrongDual ℝ G}
    (hD : ∀ z, HasFDerivAt f (D z) z) (x y : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • (y - x)) - f x - s * D x (y - x))
      ((D (x + t • (y - x)) - D x) (y - x)) t := by
  have hf := (hD (x + t • (y - x))).comp_hasDerivAt t (hasDerivAt_segment x y t)
  have hlin : HasDerivAt (fun s : ℝ => s * D x (y - x)) (D x (y - x)) t := by
    simpa using (hasDerivAt_id t).mul_const (D x (y - x))
  refine ((hf.sub_const (f x)).sub hlin).congr_deriv ?_
  simp

/-- **Lower quadratic bound from a strongly monotone derivative.** If `Q` is homogeneous of
degree two and `c * Q (z₁ - z₂) ≤ (D z₁ - D z₂) (z₁ - z₂)`, where `D z` is the derivative of `f` at
`z`, then `f x + D x (y - x) + c / 2 * Q (y - x) ≤ f y`. -/
theorem tangent_quad_le_of_strongMonotone {f : G → ℝ} {D : G → StrongDual ℝ G} {c : ℝ}
    {Q : G → ℝ} (hQ : ∀ (s : ℝ) (w : G), 0 ≤ s → Q (s • w) = s ^ 2 * Q w)
    (hD : ∀ z, HasFDerivAt f (D z) z)
    (hmono : ∀ z₁ z₂, c * Q (z₁ - z₂) ≤ (D z₁ - D z₂) (z₁ - z₂)) (x y : G) :
    f x + D x (y - x) + c / 2 * Q (y - x) ≤ f y := by
  set φ : ℝ → ℝ := fun s =>
    f (x + s • (y - x)) - f x - s * D x (y - x) - c / 2 * s ^ 2 * Q (y - x) with hφdef
  have hφ : ∀ t, HasDerivAt φ ((D (x + t • (y - x)) - D x) (y - x) - c * t * Q (y - x)) t :=
    fun t => (hasDerivAt_remainder hD x y t).sub (hasDerivAt_quad c (Q (y - x)) t)
  have hnn : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      0 ≤ (D (x + t • (y - x)) - D x) (y - x) - c * t * Q (y - x) := by
    intro t ht
    rw [interior_Icc] at ht
    have htpos : 0 < t := ht.1
    have hm := hmono (x + t • (y - x)) x
    have hsub : x + t • (y - x) - x = t • (y - x) := by abel
    rw [hsub, hQ t _ htpos.le, map_smul, smul_eq_mul] at hm
    have hmul : t * (c * t * Q (y - x)) ≤ t * (D (x + t • (y - x)) - D x) (y - x) := by
      nlinarith
    exact sub_nonneg.mpr (le_of_mul_le_mul_left hmul htpos)
  have hmonoφ : MonotoneOn φ (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).hasDerivWithinAt) hnn
  have hle := hmonoφ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : φ 0 = 0 := by simp [hφdef]
  have h1 : φ 1 = f y - f x - D x (y - x) - c / 2 * Q (y - x) := by
    simp [hφdef]
  linarith

/-- **Descent lemma.** If `D z` is the derivative of `f` at `z` and `z ↦ D z` is `L`-Lipschitz for
the operator norm, then `|f y - f x - D x (y - x)| ≤ L / 2 * ‖y - x‖²`. -/
theorem abs_sub_tangent_le_of_lipschitz {f : G → ℝ} {D : G → StrongDual ℝ G} {L : ℝ}
    (hD : ∀ z, HasFDerivAt f (D z) z) (hlip : ∀ z₁ z₂, ‖D z₁ - D z₂‖ ≤ L * ‖z₁ - z₂‖)
    (x y : G) :
    |f y - f x - D x (y - x)| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  have hbound : ∀ t : ℝ, 0 ≤ t →
      |(D (x + t • (y - x)) - D x) (y - x)| ≤ L * t * ‖y - x‖ ^ 2 := by
    intro t ht
    have hl := hlip (x + t • (y - x)) x
    have hsub : x + t • (y - x) - x = t • (y - x) := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht] at hl
    have hop := (D (x + t • (y - x)) - D x).le_opNorm (y - x)
    have : |(D (x + t • (y - x)) - D x) (y - x)| ≤ ‖D (x + t • (y - x)) - D x‖ * ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using hop
    calc _ ≤ _ := this
      _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _ = L * t * ‖y - x‖ ^ 2 := by ring
  have hmonoOf : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      MonotoneOn (fun s : ℝ => L / 2 * s ^ 2 * ‖y - x‖ ^ 2 +
        ε * (f (x + s • (y - x)) - f x - s * D x (y - x))) (Icc 0 1) := by
    intro ε hε
    have hd : ∀ t, HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖y - x‖ ^ 2 +
        ε * (f (x + s • (y - x)) - f x - s * D x (y - x)))
        (L * t * ‖y - x‖ ^ 2 + ε * (D (x + t • (y - x)) - D x) (y - x)) t := fun t =>
      (hasDerivAt_quad L (‖y - x‖ ^ 2) t).add ((hasDerivAt_remainder hD x y t).const_mul ε)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hb := abs_le.mp (hbound t ht.1.le)
    rcases hε with rfl | rfl <;> linarith [hb.1, hb.2]
  have hP := hmonoOf 1 (Or.inl rfl) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hM := hmonoOf (-1) (Or.inr rfl) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_self, zero_mul, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_pow, mul_one, one_mul,
    neg_mul, zero_sub, sub_zero, neg_zero] at hP hM
  rw [abs_le]
  constructor <;> linarith

/-- **Two-point strong convexity inequality from a joint subgradient bound.** Let `Q` be
homogeneous of degree two for all real scalars, and `g z` a linear functional for each `z` with
`f z + g z (w - z) + c / 2 * Q (w - z) ≤ f w`. Then for weights `a, b ≥ 0` with `a + b = 1`,
`f (a • z₁ + b • z₂) + c / 2 * a * b * Q (z₁ - z₂) ≤ a * f z₁ + b * f z₂`. -/
theorem uniform_convex_of_subgradient {f : G → ℝ} {g : G → G →ₗ[ℝ] ℝ} {c : ℝ} {Q : G → ℝ}
    (hQ : ∀ (s : ℝ) (w : G), Q (s • w) = s ^ 2 * Q w)
    (hsub : ∀ z w, f z + g z (w - z) + c / 2 * Q (w - z) ≤ f w)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (z₁ z₂ : G) :
    f (a • z₁ + b • z₂) + c / 2 * a * b * Q (z₁ - z₂) ≤ a * f z₁ + b * f z₂ := by
  set z : G := a • z₁ + b • z₂ with hz
  have e1 : z₁ - z = b • (z₁ - z₂) := by
    have : a = 1 - b := by linarith
    subst this; rw [hz]; module
  have e2 : z₂ - z = (-a) • (z₁ - z₂) := by
    have : b = 1 - a := by linarith
    subst this; rw [hz]; module
  have h1 := mul_le_mul_of_nonneg_left (hsub z z₁) ha
  have h2 := mul_le_mul_of_nonneg_left (hsub z z₂) hb
  have hlin : a * g z (z₁ - z) + b * g z (z₂ - z) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    have : a • (z₁ - z) + b • (z₂ - z) = 0 := by
      rw [e1, e2]; module
    rw [this, map_zero]
  have hq1 : Q (z₁ - z) = b ^ 2 * Q (z₁ - z₂) := by rw [e1, hQ]
  have hq2 : Q (z₂ - z) = a ^ 2 * Q (z₁ - z₂) := by rw [e2, hQ]; ring
  have hq : a * Q (z₁ - z) + b * Q (z₂ - z) = a * b * Q (z₁ - z₂) := by
    have h3 : a * b ^ 2 + b * a ^ 2 = a * b := by
      have : a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
      rw [this, hab, mul_one]
    calc a * Q (z₁ - z) + b * Q (z₂ - z)
        = (a * b ^ 2 + b * a ^ 2) * Q (z₁ - z₂) := by rw [hq1, hq2]; ring
      _ = a * b * Q (z₁ - z₂) := by rw [h3]
  have hsum : (a + b) * f z + (a * g z (z₁ - z) + b * g z (z₂ - z)) +
      c / 2 * (a * Q (z₁ - z) + b * Q (z₂ - z)) ≤ a * f z₁ + b * f z₂ := by
    nlinarith [h1, h2]
  rw [hlin, hq, hab] at hsum
  linarith

/-- A function with a subgradient field `g`, `f z + g z (w - z) ≤ f w`, is convex. -/
theorem convexOn_of_subgradient {f : G → ℝ} {g : G → G →ₗ[ℝ] ℝ}
    (hsub : ∀ z w, f z + g z (w - z) ≤ f w) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := uniform_convex_of_subgradient (f := f) (g := g) (c := 0) (Q := fun _ => 0)
    (fun s w => by simp) (fun z w => by simpa using hsub z w) ha hb hab x y
  simpa using this

/-- **Strong convexity from a strongly monotone derivative**, in Mathlib's `StrongConvexOn`:
if `D z` is the derivative of `f` at `z` and `c ‖z₁ - z₂‖² ≤ (D z₁ - D z₂) (z₁ - z₂)`, then `f` is
`c`-strongly convex. -/
theorem strongConvexOn_of_strongMonotone_fderiv {f : G → ℝ} {D : G → StrongDual ℝ G} {c : ℝ}
    (hD : ∀ z, HasFDerivAt f (D z) z)
    (hmono : ∀ z₁ z₂, c * ‖z₁ - z₂‖ ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂)) :
    StrongConvexOn univ c f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := uniform_convex_of_subgradient (f := f) (g := fun z => (D z).toLinearMap) (c := c)
    (Q := fun w => ‖w‖ ^ 2) (fun s w => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
    (fun z w => tangent_quad_le_of_strongMonotone (Q := fun w => ‖w‖ ^ 2)
      (fun s w hs => by rw [norm_smul, mul_pow, Real.norm_of_nonneg hs]) hD hmono z w)
    ha hb hab x y
  simp only [smul_eq_mul]
  linarith

end Normed

section Joint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Joint lower bound, strongly monotone in the second variable only.** For `L : E × F → ℝ` with
derivative `D z` and `c ‖a₁ - a₂‖² ≤ (D z₁ - D z₂) (z₁ - z₂)` (`a` the second component),
`L z + D z (w - z) + c / 2 * ‖w.2 - z.2‖² ≤ L w`. -/
theorem tangent_quad_le_of_strongMonotone_snd {L : E × F → ℝ} {D : E × F → StrongDual ℝ (E × F)}
    {c : ℝ} (hD : ∀ z, HasFDerivAt L (D z) z)
    (hmono : ∀ z₁ z₂ : E × F, c * ‖z₁.2 - z₂.2‖ ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂)) (z w : E × F) :
    L z + D z (w - z) + c / 2 * ‖w.2 - z.2‖ ^ 2 ≤ L w := by
  have := tangent_quad_le_of_strongMonotone (Q := fun v : E × F => ‖v.2‖ ^ 2)
    (fun s v hs => by simp [norm_smul, mul_pow, Real.norm_of_nonneg hs]) hD
    (fun z₁ z₂ => by simpa using hmono z₁ z₂) z w
  simpa using this

/-- **Joint strong convexity along segments.** Under the hypotheses of
`tangent_quad_le_of_strongMonotone_snd`, for weights `a, b ≥ 0` with `a + b = 1`,
`L (a • z₁ + b • z₂) + c / 2 * a * b * ‖z₁.2 - z₂.2‖² ≤ a * L z₁ + b * L z₂`. -/
theorem uniform_convex_snd_of_strongMonotone {L : E × F → ℝ} {D : E × F → StrongDual ℝ (E × F)}
    {c : ℝ} (hD : ∀ z, HasFDerivAt L (D z) z)
    (hmono : ∀ z₁ z₂ : E × F, c * ‖z₁.2 - z₂.2‖ ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (z₁ z₂ : E × F) :
    L (a • z₁ + b • z₂) + c / 2 * a * b * ‖z₁.2 - z₂.2‖ ^ 2 ≤ a * L z₁ + b * L z₂ := by
  have := uniform_convex_of_subgradient (f := L) (g := fun z => (D z).toLinearMap) (c := c)
    (Q := fun v : E × F => ‖v.2‖ ^ 2)
    (fun s v => by simp [norm_smul, mul_pow, sq_abs])
    (fun z w => by simpa using tangent_quad_le_of_strongMonotone_snd hD hmono z w) ha hb hab z₁ z₂
  simpa using this

end Joint

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open scoped InnerProductSpace

/-- **Lower quadratic bound from a strongly monotone gradient.** If `f` has gradient `gf z` at
every `z` and `c ‖z₁ - z₂‖² ≤ ⟪gf z₁ - gf z₂, z₁ - z₂⟫`, then
`f x + ⟪gf x, y - x⟫ + c / 2 * ‖y - x‖² ≤ f y`. -/
theorem tangent_quad_le_of_strongMonotone_gradient {f : E → ℝ} {gf : E → E} {c : ℝ}
    (hgrad : ∀ z, HasGradientAt f (gf z) z)
    (hmono : ∀ z₁ z₂, c * ‖z₁ - z₂‖ ^ 2 ≤ ⟪gf z₁ - gf z₂, z₁ - z₂⟫_ℝ) (x y : E) :
    f x + ⟪gf x, y - x⟫_ℝ + c / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have := tangent_quad_le_of_strongMonotone (Q := fun w : E => ‖w‖ ^ 2)
    (D := fun z => InnerProductSpace.toDual ℝ E (gf z)) (c := c)
    (fun s w hs => by rw [norm_smul, mul_pow, Real.norm_of_nonneg hs])
    (fun z => hgrad z)
    (fun z₁ z₂ => by
      simpa [InnerProductSpace.toDual_apply_apply, inner_sub_left] using hmono z₁ z₂) x y
  simpa [InnerProductSpace.toDual_apply_apply] using this

/-- A function whose gradient is `c`-strongly monotone is `c`-strongly convex. -/
theorem strongConvexOn_of_strongMonotone_gradient {f : E → ℝ} {gf : E → E} {c : ℝ}
    (hgrad : ∀ z, HasGradientAt f (gf z) z)
    (hmono : ∀ z₁ z₂, c * ‖z₁ - z₂‖ ^ 2 ≤ ⟪gf z₁ - gf z₂, z₁ - z₂⟫_ℝ) :
    StrongConvexOn univ c f :=
  strongConvexOn_of_strongMonotone_fderiv (D := fun z => InnerProductSpace.toDual ℝ E (gf z))
    (fun z => hgrad z)
    (fun z₁ z₂ => by
      simpa [InnerProductSpace.toDual_apply_apply, inner_sub_left] using hmono z₁ z₂)

/-- **Descent lemma.** If `f` has an `L`-Lipschitz gradient `gf`, then
`|f y - f x - ⟪gf x, y - x⟫| ≤ L / 2 * ‖y - x‖²`. -/
theorem abs_sub_inner_le_of_lipschitz_gradient {f : E → ℝ} {gf : E → E} {L : ℝ}
    (hgrad : ∀ z, HasGradientAt f (gf z) z)
    (hlip : ∀ z₁ z₂, ‖gf z₁ - gf z₂‖ ≤ L * ‖z₁ - z₂‖) (x y : E) :
    |f y - f x - ⟪gf x, y - x⟫_ℝ| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  have := abs_sub_tangent_le_of_lipschitz (D := fun z => InnerProductSpace.toDual ℝ E (gf z))
    (L := L) (fun z => hgrad z)
    (fun z₁ z₂ => by
      rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hlip z₁ z₂) x y
  simpa [InnerProductSpace.toDual_apply_apply] using this

end Hilbert

end AnalysisBase.Convex
