/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Twice Gâteaux Differentiability of the Square-Root Energy Functional on `L²`

This module formalizes Lemma VII.2.2 (pp. 201–202) of I. Ekeland and R. Témam, *Convex Analysis
and Variational Problems* (SIAM, 1999): on a finite measure space `(X, μ)` and a real inner
product space `E`, for `a : X → ℝ` measurable with `η ≤ a ≤ A` a.e. (`0 < η`), the functional
`J(p) = ∫ √(a(x)² + ‖p(x)‖²) dμ` on `L²(μ; E)` is twice Gâteaux differentiable, with:

* first derivative `J'(p)(x) = p(x) / √(a(x)² + ‖p(x)‖²)` satisfying `‖J'(p)(x)‖ ≤ 1` a.e.
  `(2.38)`, `(2.40)`, `(2.41)`;
* second derivative
  `(J''(p) q)(x) = q(x) / √(a(x)² + ‖p(x)‖²) - ⟪p(x), q(x)⟫ p(x) / (a(x)² + ‖p(x)‖²)^{3/2}`
  (correcting the spurious integral signs in printed `(2.42)` on p. 202);
* uniform operator-norm bound `‖J''(p)‖ ≤ η⁻¹` independent of `p` and of `μ(X)` (replacing
  the printed `(2.44)` on p. 202, which fails when `μ(X)` is small).

## Main results

* `AnalysisBase.Convex.sqrt_energy_twice_gateaux_diff`: Lemma VII.2.2 (pp. 201–202).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace AnalysisBase.Convex

/-! ### Private pointwise calculus and norm lemmas -/

/-- `1`-Lipschitz property of `u ↦ √(a² + ‖u‖²)` for any `a : ℝ`. -/
private theorem abs_sqrt_add_norm_sq_sub_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (u v : E) :
    |Real.sqrt (a ^ 2 + ‖u‖ ^ 2) - Real.sqrt (a ^ 2 + ‖v‖ ^ 2)| ≤ ‖u - v‖ := by
  set su : ℝ := Real.sqrt (a ^ 2 + ‖u‖ ^ 2)
  set sv : ℝ := Real.sqrt (a ^ 2 + ‖v‖ ^ 2)
  have hsu_ge : ‖u‖ ≤ su := by
    calc ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
      _ ≤ su := Real.sqrt_le_sqrt (by nlinarith)
  have hsv_ge : ‖v‖ ≤ sv := by
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ sv := Real.sqrt_le_sqrt (by nlinarith)
  by_cases hsum : su + sv = 0
  · have hsu_nn : 0 ≤ su := Real.sqrt_nonneg _
    have hsv_nn : 0 ≤ sv := Real.sqrt_nonneg _
    have hsu0 : su = 0 := by linarith
    have hsv0 : sv = 0 := by linarith
    rw [hsu0, hsv0, sub_self, abs_zero]
    exact norm_nonneg _
  · have hsum_pos : 0 < su + sv :=
      lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hsum)
    have hdiff_mul : (su - sv) * (su + sv) = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by
      have h1 : su ^ 2 = a ^ 2 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
      have h2 : sv ^ 2 = a ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have habs : |su - sv| * (su + sv) = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
      have h := congrArg abs hdiff_mul
      rw [abs_mul, abs_mul, abs_of_pos hsum_pos,
        abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))] at h
      exact h
    have hle : |su - sv| * (su + sv) ≤ |‖u‖ - ‖v‖| * (su + sv) := by
      rw [habs]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact (le_of_mul_le_mul_right hle hsum_pos).trans (abs_norm_sub_norm_le u v)

/-- Directional derivative of `t ↦ √(a² + ‖u + t • v‖²)` at `t₀` when `0 < a`. -/
private theorem hasDerivAt_sqrt_add_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (u v : E) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (a ^ 2 + ‖u + t • v‖ ^ 2))
      (⟪u + t₀ • v, v⟫ / Real.sqrt (a ^ 2 + ‖u + t₀ • v‖ ^ 2)) t₀ := by
  have hpoly : ∀ t : ℝ, a ^ 2 + ‖u + t • v‖ ^ 2 =
      a ^ 2 + ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hinner_deriv : HasDerivAt (fun t : ℝ => a ^ 2 + ‖u + t • v‖ ^ 2)
      (2 * ⟪u + t₀ • v, v⟫) t₀ := by
    simp_rw [hpoly]
    have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫)
        (0 + 2 * 1 * ⟪u, v⟫) t₀ :=
      (hasDerivAt_const t₀ (a ^ 2 + ‖u‖ ^ 2)).add
        (((hasDerivAt_id t₀).const_mul 2).mul_const ⟪u, v⟫)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ‖v‖ ^ 2) (2 * t₀ ^ (2 - 1) * ‖v‖ ^ 2) t₀ :=
      (hasDerivAt_pow 2 t₀).mul_const (‖v‖ ^ 2)
    convert h1.add h2 using 1
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hpos : a ^ 2 + ‖u + t₀ • v‖ ^ 2 ≠ 0 := (by positivity : 0 < a ^ 2 + ‖u + t₀ • v‖ ^ 2).ne'
  have hsqrt := hinner_deriv.sqrt hpos
  convert hsqrt using 1
  field_simp [hpos]

/-- Pointwise operator-norm bound on the Hessian of `u ↦ √(a² + ‖u‖²)` for `0 < a`:
`‖s⁻¹ • v - s⁻³ * ⟪u, v⟫ • u‖ ≤ s⁻¹ * ‖v‖`, where `s = √(a² + ‖u‖²)`. -/
private theorem norm_sqrt_hessian_apply_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (u v : E) :
    ‖(Real.sqrt (a ^ 2 + ‖u‖ ^ 2))⁻¹ • v -
        (((Real.sqrt (a ^ 2 + ‖u‖ ^ 2)) ^ 3)⁻¹ * ⟪u, v⟫) • u‖ ≤
      (Real.sqrt (a ^ 2 + ‖u‖ ^ 2))⁻¹ * ‖v‖ := by
  set s : ℝ := Real.sqrt (a ^ 2 + ‖u‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = a ^ 2 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq_le :
      ‖s⁻¹ • v - ((s ^ 3)⁻¹ * ⟪u, v⟫) • u‖ ^ 2 ≤ (s⁻¹ * ‖v‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs_pos), mul_pow, mul_pow, sq_abs, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_comm u v]
    have hcoeff : 2 * (s⁻¹ * ((s ^ 3)⁻¹ * ⟪u, v⟫ * ⟪u, v⟫)) -
        (s ^ 3)⁻¹ ^ 2 * ⟪u, v⟫ ^ 2 * ‖u‖ ^ 2 =
        (s ^ 6)⁻¹ * (2 * s ^ 2 - ‖u‖ ^ 2) * ⟪u, v⟫ ^ 2 := by
      field_simp [hs_pos.ne']
    have hnonneg : 0 ≤ (s ^ 6)⁻¹ * (2 * s ^ 2 - ‖u‖ ^ 2) * ⟪u, v⟫ ^ 2 := by
      have h2s : 0 ≤ 2 * s ^ 2 - ‖u‖ ^ 2 := by nlinarith
      positivity
    rw [mul_pow]
    linarith
  have hnn : 0 ≤ s⁻¹ * ‖v‖ := mul_nonneg (inv_pos.mpr hs_pos).le (norm_nonneg v)
  calc ‖s⁻¹ • v - ((s ^ 3)⁻¹ * ⟪u, v⟫) • u‖
      = Real.sqrt (‖s⁻¹ • v - ((s ^ 3)⁻¹ * ⟪u, v⟫) • u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((s⁻¹ * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = s⁻¹ * ‖v‖ := Real.sqrt_sq hnn

/-- Directional derivative of `t ↦ (√(a² + ‖u + t • v‖²))⁻¹ • (u + t • v)` at any `t₀ : ℝ` when
`0 < a`. -/
private theorem hasDerivAt_sqrt_grad_map {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (u v : E) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ => (Real.sqrt (a ^ 2 + ‖u + t • v‖ ^ 2))⁻¹ • (u + t • v))
      ((Real.sqrt (a ^ 2 + ‖u + t₀ • v‖ ^ 2))⁻¹ • v -
        (((Real.sqrt (a ^ 2 + ‖u + t₀ • v‖ ^ 2)) ^ 3)⁻¹ * ⟪u + t₀ • v, v⟫) • (u + t₀ • v))
      t₀ := by
  set s : ℝ := Real.sqrt (a ^ 2 + ‖u + t₀ • v‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hinv : HasDerivAt (fun t : ℝ => (Real.sqrt (a ^ 2 + ‖u + t • v‖ ^ 2))⁻¹)
      (-(⟪u + t₀ • v, v⟫ / s) / s ^ 2) t₀ :=
    (hasDerivAt_sqrt_add_norm_sq ha u v t₀).inv hs_pos.ne'
  have hvec : HasDerivAt (fun t : ℝ => u + t • v) v t₀ := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) t₀ :=
      (hasDerivAt_id t₀).smul_const v
    simpa [one_smul] using h1.const_add u
  have hsmul := hinv.smul hvec
  have hcoef : -(⟪u + t₀ • v, v⟫ / s) / s ^ 2 = -((s ^ 3)⁻¹ * ⟪u + t₀ • v, v⟫) := by
    field_simp [hs_pos.ne']
  have hderiv_eq : s⁻¹ • v + (-(⟪u + t₀ • v, v⟫ / s) / s ^ 2) • (u + t₀ • v) =
      s⁻¹ • v - ((s ^ 3)⁻¹ * ⟪u + t₀ • v, v⟫) • (u + t₀ • v) := by
    rw [hcoef, neg_smul, sub_eq_add_neg]
  exact hderiv_eq ▸ hsmul

/-- Lipschitz bound on the pointwise gradient map `F_a(u) = (√(a² + ‖u‖²))⁻¹ • u` along a ray:
for `0 < η ≤ a`, `‖F_a(u + t • v) - F_a(u)‖ ≤ η⁻¹ * |t| * ‖v‖`. -/
private theorem norm_sqrt_grad_map_sub_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a η : ℝ} (hη : 0 < η) (ha : η ≤ a) (u v : E) (t : ℝ) :
    ‖(Real.sqrt (a ^ 2 + ‖u + t • v‖ ^ 2))⁻¹ • (u + t • v) -
        (Real.sqrt (a ^ 2 + ‖u‖ ^ 2))⁻¹ • u‖ ≤
      η⁻¹ * |t| * ‖v‖ := by
  have ha_pos : 0 < a := lt_of_lt_of_le hη ha
  let g : ℝ → E := fun s => (Real.sqrt (a ^ 2 + ‖u + s • v‖ ^ 2))⁻¹ • (u + s • v)
  have hdiff : ∀ s : ℝ, DifferentiableAt ℝ g s :=
    fun s => (hasDerivAt_sqrt_grad_map ha_pos u v s).differentiableAt
  have hderiv_le : ∀ s : ℝ, ‖deriv g s‖ ≤ η⁻¹ * ‖v‖ := by
    intro s
    rw [(hasDerivAt_sqrt_grad_map ha_pos u v s).deriv]
    have hle1 := norm_sqrt_hessian_apply_le ha_pos (u + s • v) v
    have hs_ge : η ≤ Real.sqrt (a ^ 2 + ‖u + s • v‖ ^ 2) := by
      calc η ≤ a := ha
        _ = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_pos.le).symm
        _ ≤ Real.sqrt (a ^ 2 + ‖u + s • v‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hinv_le : (Real.sqrt (a ^ 2 + ‖u + s • v‖ ^ 2))⁻¹ ≤ η⁻¹ :=
      inv_anti₀ hη hs_ge
    exact hle1.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg v))
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => hdiff s)
    (fun s _ => hderiv_le s) convex_univ (mem_univ 0) (mem_univ t)
  have hg0 : g 0 = (Real.sqrt (a ^ 2 + ‖u‖ ^ 2))⁻¹ • u := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs] at hlip
  calc ‖g t - (Real.sqrt (a ^ 2 + ‖u‖ ^ 2))⁻¹ • u‖ ≤ η⁻¹ * ‖v‖ * |t| := hlip
    _ = η⁻¹ * |t| * ‖v‖ := by ring

/-- Pointwise bound `‖(√(a² + ‖u‖²))⁻¹ • u‖ ≤ 1` for `0 < a`. -/
private theorem norm_sqrt_grad_le_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (u : E) :
    ‖(Real.sqrt (a ^ 2 + ‖u‖ ^ 2))⁻¹ • u‖ ≤ 1 := by
  set s : ℝ := Real.sqrt (a ^ 2 + ‖u‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_le_iff₀ hs_pos,
    mul_one]
  calc ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
    _ ≤ s := Real.sqrt_le_sqrt (by nlinarith)

/-! ### Main result -/

/-- **Lemma VII.2.2: Twice Gâteaux differentiability of the square-root energy on `L²`**
(`Sqrt-Energy-Twice-Gateaux-Differentiable`, Ekeland and Témam 1999, Chapter VII, Section 2.2,
pp. 201–202, eqs. `(2.38)`–`(2.44)`): on a finite measure space `(X, μ)` and a real inner product
space `E`, for `a : X → ℝ` `AEStronglyMeasurable` with `∀ᵐ x ∂μ, η ≤ a x ∧ a x ≤ A` (`0 < η`),
the functional `J(p) = ∫ √(a x ^ 2 + ‖p x‖ ^ 2) ∂μ` on `Lp E 2 μ` is twice Gâteaux differentiable
with first derivative `J' p x = (√(a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x` (`‖J' p x‖ ≤ 1` a.e.) and
second derivative
`(J'' p q) x = (√(a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x - ((√(a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫ • p x`,
satisfying the uniform operator-norm bound `‖J'' p‖ ≤ η⁻¹` independently of `p` and `μ(X)`. -/
theorem sqrt_energy_twice_gateaux_diff {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : X → ℝ} {η A : ℝ} (hη : 0 < η)
    (ha_meas : AEStronglyMeasurable a μ)
    (ha_bounds : ∀ᵐ x ∂μ, η ≤ a x ∧ a x ≤ A) :
    ∃ (J' : Lp E 2 μ → Lp E 2 μ) (J'' : Lp E 2 μ → Lp E 2 μ →L[ℝ] Lp E 2 μ),
      (∀ p : Lp E 2 μ,
        (J' p : X → E) =ᵐ[μ] fun x => (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x) ∧
      (∀ p : Lp E 2 μ, ∀ᵐ x ∂μ, ‖J' p x‖ ≤ 1) ∧
      (∀ p q : Lp E 2 μ,
        HasDerivAt (fun t : ℝ => ∫ x, Real.sqrt (a x ^ 2 + ‖(p + t • q) x‖ ^ 2) ∂μ)
          (inner ℝ (J' p) q) 0) ∧
      (∀ p q : Lp E 2 μ,
        (J'' p q : X → E) =ᵐ[μ] fun x =>
          (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x -
            (((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * inner ℝ (p x) (q x)) • p x) ∧
      (∀ p q : Lp E 2 μ, HasDerivAt (fun t : ℝ => J' (p + t • q)) (J'' p q) 0) ∧
      (∀ p : Lp E 2 μ, ‖J'' p‖ ≤ η⁻¹) := by
  have hint_norm_sq : ∀ w : Lp E 2 μ, Integrable (fun x => ‖w x‖ ^ 2) μ := fun w =>
    (L2.integrable_inner w w).congr (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (w x))
  have hmem_grad : ∀ p : Lp E 2 μ,
      MemLp (fun x => (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x) 2 μ := by
    intro p
    have hmeas : AEStronglyMeasurable
        (fun x => (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x) μ :=
      ((Real.continuous_sqrt.comp_aestronglyMeasurable
        ((ha_meas.pow 2).add
          ((Lp.aestronglyMeasurable p).norm.pow 2))).aemeasurable.inv.aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable p)
    refine MemLp.of_bound hmeas 1 ?_
    filter_upwards [ha_bounds] with x ⟨hηx, _⟩
    exact norm_sqrt_grad_le_one (lt_of_lt_of_le hη hηx) (p x)
  let J' : Lp E 2 μ → Lp E 2 μ := fun p => (hmem_grad p).toLp _
  have hJ'_ae : ∀ p : Lp E 2 μ,
      (J' p : X → E) =ᵐ[μ] fun x => (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x :=
    fun p => (hmem_grad p).coeFn_toLp
  have hJ'_bound : ∀ p : Lp E 2 μ, ∀ᵐ x ∂μ, ‖J' p x‖ ≤ 1 := by
    intro p
    filter_upwards [hJ'_ae p, ha_bounds] with x hx ⟨hηx, _⟩
    rw [hx]
    exact norm_sqrt_grad_le_one (lt_of_lt_of_le hη hηx) (p x)
  have hmem_hess : ∀ p q : Lp E 2 μ,
      MemLp (fun x =>
        (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x -
          (((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫) • p x) 2 μ := by
    intro p q
    have hs_meas : AEStronglyMeasurable (fun x => Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        ((ha_meas.pow 2).add ((Lp.aestronglyMeasurable p).norm.pow 2))
    have hmeas : AEStronglyMeasurable (fun x =>
        (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x -
          (((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫) • p x) μ := by
      have h1 := hs_meas.aemeasurable.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable q)
      have h2 := (((hs_meas.pow 3).aemeasurable.inv.aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable p).inner (Lp.aestronglyMeasurable q))).smul
        (Lp.aestronglyMeasurable p)
      exact h1.sub h2
    refine ((Lp.memLp q).norm.const_mul η⁻¹).mono' hmeas ?_
    filter_upwards [ha_bounds] with x ⟨hηx, _⟩
    have ha_pos : 0 < a x := lt_of_lt_of_le hη hηx
    have hle1 := norm_sqrt_hessian_apply_le ha_pos (p x) (q x)
    have hs_ge : η ≤ Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2) := by
      calc η ≤ a x := hηx
        _ = Real.sqrt (a x ^ 2) := (Real.sqrt_sq ha_pos.le).symm
        _ ≤ Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hinv_le : (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ ≤ η⁻¹ := inv_anti₀ hη hs_ge
    exact hle1.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))
  let J''Lin : Lp E 2 μ → (Lp E 2 μ →ₗ[ℝ] Lp E 2 μ) := fun p =>
    { toFun := fun q => (hmem_hess p q).toLp _
      map_add' := fun q₁ q₂ => by
        apply Lp.ext
        filter_upwards [(hmem_hess p (q₁ + q₂)).coeFn_toLp, (hmem_hess p q₁).coeFn_toLp,
          (hmem_hess p q₂).coeFn_toLp, Lp.coeFn_add q₁ q₂,
          Lp.coeFn_add ((hmem_hess p q₁).toLp _) ((hmem_hess p q₂).toLp _)] with
            x h12 h1 h2 hq hadd
        simp only [Pi.add_apply] at hq hadd
        rw [h12, hadd, h1, h2, hq, smul_add, inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun c q => by
        apply Lp.ext
        filter_upwards [(hmem_hess p (c • q)).coeFn_toLp, (hmem_hess p q).coeFn_toLp,
          Lp.coeFn_smul c q, Lp.coeFn_smul c ((hmem_hess p q).toLp _)] with x hcq hq hsm1 hsm2
        simp only [Pi.smul_apply] at hsm1 hsm2
        rw [hcq, RingHom.id_apply, hsm2, hq, hsm1, smul_sub,
          inner_smul_right, smul_comm, smul_smul, smul_smul]
        congr 2
        ring }
  have hJ''_bound : ∀ p q : Lp E 2 μ, ‖J''Lin p q‖ ≤ η⁻¹ * ‖q‖ := by
    intro p q
    have hnorm_sq : ∀ w : Lp E 2 μ, ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μ := fun w => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact real_inner_self_eq_norm_sq (w x)
    have hsq_le : ‖J''Lin p q‖ ^ 2 ≤ (η⁻¹ * ‖q‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, hnorm_sq, ← integral_const_mul]
      refine integral_mono_ae (hint_norm_sq _) ((hint_norm_sq q).const_mul _) ?_
      filter_upwards [(hmem_hess p q).coeFn_toLp, ha_bounds] with x hx ⟨hηx, _⟩
      change ‖((hmem_hess p q).toLp _ : X → E) x‖ ^ 2 ≤ (η⁻¹) ^ 2 * ‖q x‖ ^ 2
      rw [hx]
      have ha_pos : 0 < a x := lt_of_lt_of_le hη hηx
      have hle1 := norm_sqrt_hessian_apply_le ha_pos (p x) (q x)
      have hs_ge : η ≤ Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2) := by
        calc η ≤ a x := hηx
          _ = Real.sqrt (a x ^ 2) := (Real.sqrt_sq ha_pos.le).symm
          _ ≤ Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hinv_le : (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ ≤ η⁻¹ := inv_anti₀ hη hs_ge
      have hpt : ‖(Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x -
          (((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫) • p x‖ ≤ η⁻¹ * ‖q x‖ :=
        hle1.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hpt 2
      rwa [mul_pow] at hpow
    have hnn : 0 ≤ η⁻¹ * ‖q‖ := mul_nonneg (inv_pos.mpr hη).le (norm_nonneg q)
    calc ‖J''Lin p q‖ = Real.sqrt (‖J''Lin p q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((η⁻¹ * ‖q‖) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = η⁻¹ * ‖q‖ := Real.sqrt_sq hnn
  let J'' : Lp E 2 μ → (Lp E 2 μ →L[ℝ] Lp E 2 μ) :=
    fun p => (J''Lin p).mkContinuous η⁻¹ (hJ''_bound p)
  have hJ''_ae : ∀ p q : Lp E 2 μ,
      (J'' p q : X → E) =ᵐ[μ] fun x =>
        (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x -
          (((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫) • p x :=
    fun p q => (hmem_hess p q).coeFn_toLp
  have hJ''_opNorm : ∀ p : Lp E 2 μ, ‖J'' p‖ ≤ η⁻¹ :=
    fun p => LinearMap.mkContinuous_norm_le (J''Lin p) (inv_pos.mpr hη).le (hJ''_bound p)
  have hint_J : ∀ r : Lp E 2 μ, Integrable (fun x => Real.sqrt (a x ^ 2 + ‖r x‖ ^ 2)) μ := by
    intro r
    have hr_l1 : Integrable (fun x => ‖r x‖) μ :=
      ((Lp.memLp r).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable_norm_rpow
        one_ne_zero ENNReal.one_ne_top |>.congr (Eventually.of_forall fun x => by simp)
    have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (a x ^ 2 + ‖r x‖ ^ 2)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        ((ha_meas.pow 2).add ((Lp.aestronglyMeasurable r).norm.pow 2))
    refine ((integrable_const A).add hr_l1).mono' hmeas ?_
    filter_upwards [ha_bounds] with x ⟨hηx, hAx⟩
    have ha_nn : 0 ≤ a x := le_trans hη.le hηx
    have hA_nn : 0 ≤ A := le_trans ha_nn hAx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : a x ^ 2 + ‖r x‖ ^ 2 ≤ (A + ‖r x‖) ^ 2 := by nlinarith [norm_nonneg (r x)]
    exact (Real.sqrt_le_sqrt hsq).trans
      (by rw [Real.sqrt_sq (by linarith [norm_nonneg (r x)])]; rfl)
  have hderiv1 : ∀ p q : Lp E 2 μ,
      HasDerivAt (fun t : ℝ => ∫ x, Real.sqrt (a x ^ 2 + ‖(p + t • q) x‖ ^ 2) ∂μ)
        (inner ℝ (J' p) q) 0 := by
    intro p q
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope_eq : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
        t⁻¹ • ((∫ x, Real.sqrt (a x ^ 2 + ‖(p + (0 + t) • q) x‖ ^ 2) ∂μ) -
            (∫ x, Real.sqrt (a x ^ 2 + ‖(p + (0 : ℝ) • q) x‖ ^ 2) ∂μ)) =
          ∫ x, t⁻¹ * (Real.sqrt (a x ^ 2 + ‖p x + t • q x‖ ^ 2) -
            Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ∂μ := by
      refine Eventually.of_forall fun t => ?_
      rw [zero_add, zero_smul, add_zero, smul_eq_mul,
        ← integral_sub (hint_J (p + t • q)) (hint_J p), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add p (t • q), Lp.coeFn_smul t q] with x hadd hsm
      simp only [Pi.add_apply, Pi.smul_apply] at hadd hsm
      rw [hadd, hsm]
    have hq_l1 : Integrable (fun x => ‖q x‖) μ :=
      ((Lp.memLp q).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable_norm_rpow
        one_ne_zero ENNReal.one_ne_top |>.congr (Eventually.of_forall fun x => by simp)
    have htend : Tendsto (fun t : ℝ =>
        ∫ x, t⁻¹ * (Real.sqrt (a x ^ 2 + ‖p x + t • q x‖ ^ 2) -
          Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ∂μ)
        (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x, ⟪J' p x, q x⟫ ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖q x‖) ?_ ?_ hq_l1 ?_
      · refine Eventually.of_forall fun t => ?_
        have h1 : AEStronglyMeasurable (fun x => Real.sqrt (a x ^ 2 + ‖p x + t • q x‖ ^ 2)) μ :=
          Real.continuous_sqrt.comp_aestronglyMeasurable ((ha_meas.pow 2).add
            (((Lp.aestronglyMeasurable p).add ((Lp.aestronglyMeasurable q).const_smul t)).norm.pow
              2))
        have h2 : AEStronglyMeasurable (fun x => Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) μ :=
          Real.continuous_sqrt.comp_aestronglyMeasurable
            ((ha_meas.pow 2).add ((Lp.aestronglyMeasurable p).norm.pow 2))
        exact (h1.sub h2).const_mul t⁻¹
      · refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have ht_ne : t ≠ 0 := ht
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_inv]
        have hlip := abs_sqrt_add_norm_sq_sub_le (a x) (p x + t • q x) (p x)
        have hsub : p x + t • q x - p x = t • q x := by abel
        rw [hsub, norm_smul, Real.norm_eq_abs] at hlip
        calc |t|⁻¹ * |Real.sqrt (a x ^ 2 + ‖p x + t • q x‖ ^ 2) - Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)|
            ≤ |t|⁻¹ * (|t| * ‖q x‖) := mul_le_mul_of_nonneg_left hlip (by positivity)
          _ = ‖q x‖ := by field_simp [abs_ne_zero.mpr ht_ne]
      · filter_upwards [ha_bounds, hJ'_ae p] with x ⟨hηx, _⟩ hJp
        have ha_pos : 0 < a x := lt_of_lt_of_le hη hηx
        have hd := hasDerivAt_iff_tendsto_slope_zero.mp
          (hasDerivAt_sqrt_add_norm_sq ha_pos (p x) (q x) 0)
        have hlim_eq : ⟪p x + (0 : ℝ) • q x, q x⟫ / Real.sqrt (a x ^ 2 + ‖p x + (0 : ℝ) • q x‖ ^ 2) =
            ⟪J' p x, q x⟫ := by
          rw [zero_smul, add_zero, hJp, inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]
        rw [hlim_eq] at hd
        simpa [zero_smul, add_zero, smul_eq_mul] using hd
    rw [L2.inner_def]
    exact htend.congr' (hslope_eq.mono fun _ h => h.symm)
  have hderiv2 : ∀ p q : Lp E 2 μ, HasDerivAt (fun t : ℝ => J' (p + t • q)) (J'' p q) 0 := by
    intro p q
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ w : Lp E 2 μ, ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μ := fun w => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact real_inner_self_eq_norm_sq (w x)
    let G : ℝ → X → E := fun t x =>
      t⁻¹ • ((Real.sqrt (a x ^ 2 + ‖p x + t • q x‖ ^ 2))⁻¹ • (p x + t • q x) -
          (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x) -
        ((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x -
          (((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫) • p x)
    have hsq_eq : ∀ t : ℝ,
        ‖t⁻¹ • (J' (p + t • q) - J' (p + (0 : ℝ) • q)) - J'' p q‖ ^ 2 =
          ∫ x, ‖G t x‖ ^ 2 ∂μ := by
      intro t
      rw [zero_smul, add_zero, hnorm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (t⁻¹ • (J' (p + t • q) - J' p)) (J'' p q),
        Lp.coeFn_smul t⁻¹ (J' (p + t • q) - J' p), Lp.coeFn_sub (J' (p + t • q)) (J' p),
        hJ'_ae (p + t • q), hJ'_ae p, hJ''_ae p q, Lp.coeFn_add p (t • q), Lp.coeFn_smul t q]
        with x h1 h2 h3 h4 h5 h6 h7 h8
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, h7, Pi.add_apply, h8,
        Pi.smul_apply]
    have hdom_int : Integrable (fun x => (2 * η⁻¹) ^ 2 * ‖q x‖ ^ 2) μ :=
      (hint_norm_sq q).const_mul _
    have hsq_tend : Tendsto (fun t : ℝ => ∫ x, ‖G t x‖ ^ 2 ∂μ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hmain : Tendsto (fun t : ℝ => ∫ x, ‖G t x‖ ^ 2 ∂μ) (𝓝[≠] (0 : ℝ))
          (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x => (2 * η⁻¹) ^ 2 * ‖q x‖ ^ 2) ?_ ?_ hdom_int ?_
        · refine Eventually.of_forall fun t => ?_
          have hG_meas : AEStronglyMeasurable (G t) μ := by
            have hp_m := Lp.aestronglyMeasurable p
            have hq_m := Lp.aestronglyMeasurable q
            have hpt_m := hp_m.add (hq_m.const_smul t)
            have hst_m := Real.continuous_sqrt.comp_aestronglyMeasurable
              ((ha_meas.pow 2).add (hpt_m.norm.pow 2))
            have hs_m := Real.continuous_sqrt.comp_aestronglyMeasurable
              ((ha_meas.pow 2).add (hp_m.norm.pow 2))
            have h1 := ((hst_m.aemeasurable.inv.aestronglyMeasurable.smul hpt_m).sub
              (hs_m.aemeasurable.inv.aestronglyMeasurable.smul hp_m)).const_smul t⁻¹
            have h2 := (hs_m.aemeasurable.inv.aestronglyMeasurable.smul hq_m).sub
              ((((hs_m.pow 3).aemeasurable.inv.aestronglyMeasurable).mul
                (hp_m.inner hq_m)).smul hp_m)
            exact h1.sub h2
          exact hG_meas.norm.pow 2
        · refine eventually_nhdsWithin_of_forall fun t ht => ?_
          have ht_ne : t ≠ 0 := ht
          filter_upwards [ha_bounds] with x ⟨hηx, _⟩
          have ha_pos : 0 < a x := lt_of_lt_of_le hη hηx
          have hterm1 : ‖t⁻¹ • ((Real.sqrt (a x ^ 2 + ‖p x + t • q x‖ ^ 2))⁻¹ • (p x + t • q x) -
              (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x)‖ ≤ η⁻¹ * ‖q x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv]
            have hlip := norm_sqrt_grad_map_sub_le hη hηx (p x) (q x) t
            calc |t|⁻¹ * ‖(Real.sqrt (a x ^ 2 + ‖p x + t • q x‖ ^ 2))⁻¹ • (p x + t • q x) -
                    (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x‖
                ≤ |t|⁻¹ * (η⁻¹ * |t| * ‖q x‖) := mul_le_mul_of_nonneg_left hlip (by positivity)
              _ = η⁻¹ * ‖q x‖ := by field_simp [abs_ne_zero.mpr ht_ne]
          have hterm2 : ‖(Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x -
              (((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫) • p x‖ ≤ η⁻¹ * ‖q x‖ := by
            have hle1 := norm_sqrt_hessian_apply_le ha_pos (p x) (q x)
            have hs_ge : η ≤ Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2) := by
              calc η ≤ a x := hηx
                _ = Real.sqrt (a x ^ 2) := (Real.sqrt_sq ha_pos.le).symm
                _ ≤ Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            exact hle1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hη hs_ge) (norm_nonneg _))
          have hG_le : ‖G t x‖ ≤ (2 * η⁻¹) * ‖q x‖ := by
            calc ‖G t x‖ ≤ ‖t⁻¹ • ((Real.sqrt (a x ^ 2 + ‖p x + t • q x‖ ^ 2))⁻¹ • (p x + t • q x) -
                    (Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x)‖ +
                  ‖(Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x -
                    (((Real.sqrt (a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫) • p x‖ :=
                  norm_sub_le _ _
              _ ≤ η⁻¹ * ‖q x‖ + η⁻¹ * ‖q x‖ := add_le_add hterm1 hterm2
              _ = (2 * η⁻¹) * ‖q x‖ := by ring
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hG_le 2
          rwa [mul_pow] at hpow
        · filter_upwards [ha_bounds] with x ⟨hηx, _⟩
          have ha_pos : 0 < a x := lt_of_lt_of_le hη hηx
          have hd := hasDerivAt_iff_tendsto_slope_zero.mp
            (hasDerivAt_sqrt_grad_map ha_pos (p x) (q x) 0)
          rw [tendsto_iff_norm_sub_tendsto_zero] at hd
          have hsq := (continuous_pow 2).continuousAt.tendsto.comp hd
          simpa [Function.comp_def, G, zero_smul, add_zero] using hsq
      simpa using hmain
    have hsqrt_tend := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simp only [Real.sqrt_zero] at hsqrt_tend
    refine hsqrt_tend.congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [← hsq_eq t, Real.sqrt_sq (norm_nonneg _), zero_add]
  exact ⟨J', J'', hJ'_ae, hJ'_bound, hderiv1, hJ''_ae, hderiv2, hJ''_opNorm⟩

end AnalysisBase.Convex
