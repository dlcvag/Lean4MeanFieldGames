/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian

/-!
# Barenblatt's solution of the porous medium equation

In Section 4.2.2 ("Similarity under scaling", Example, printed pp. 185–187), L. C. Evans,
*Partial Differential Equations*, 2nd ed. (2010), derives the scaling-invariant
Barenblatt–Kompaneetz–Zeldovich solution of the porous medium equation
`u_t - Δ(u^γ) = 0` (`γ > 1`) on `ℝⁿ × (0, ∞)`:
`u(x, t) = t^{-α} (max (b - ((γ - 1) / (2 * γ)) * β * ‖x‖² / t^{2β}) 0)^{1 / (γ - 1)}`,
with exponents `α = n / (n(γ - 1) + 2)` and `β = 1 / (n(γ - 1) + 2)` (formulas (35)–(36),
printed p. 186). All constants in Evans (2nd ed., p. 186) satisfy `u_t - Δ(u^γ) = 0` without
correction.

Across the free boundary `{x | b = ((γ - 1) / (2 * γ)) * β * ‖x‖² / t^{2β}}` (when `b > 0` and
`n ≥ 1`), Barenblatt's solution is **not** a classical solution in general: for `γ ≥ 2`, `u` fails
to be differentiable and `u ^ γ` fails to be `C²` across the free boundary, so globally on
`ℝⁿ × (0, ∞)` it is only a weak solution (as noted by Evans on printed p. 187). Moreover, for
`b ≤ 0` the positive part vanishes identically so the positivity set is empty, whereas for `b > 0`
it is a nonempty open cone containing `(0, t)` for every `t > 0`.

On the open positivity set `{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2 ∧ 0 < u(p.1, p.2)}`, we
prove that `x ↦ u(x, t) ^ γ` is `C²` with explicit spatial Fréchet derivative
`(-β / t * u(x, t)) • innerSL ℝ x`, that `(x, t) ↦ u(x, t)` is jointly Fréchet differentiable
(`HasFDerivAt`), and that `u_t - Δ(u^γ) = 0` holds with Mathlib's Laplacian `Δ`. We also prove
that `x ↦ u(x, t)` has compact support for every `t > 0`.

## Main declarations

* `PDEBase.Parabolic.barenblattAlpha`: temporal decay exponent `α = n / (n * (γ - 1) + 2)`.
* `PDEBase.Parabolic.barenblattBeta`: spatial scaling exponent `β = 1 / (n * (γ - 1) + 2)`.
* `PDEBase.Parabolic.barenblatt`: the Barenblatt–Kompaneetz–Zeldovich profile `u(x, t)`.
* `PDEBase.Parabolic.isOpen_barenblatt_pos`: openness of
  `{p | 0 < p.2 ∧ 0 < barenblatt γ b p.1 p.2}`.
* `PDEBase.Parabolic.barenblatt_zero_pos`: non-emptiness witness `0 < barenblatt γ b 0 t` for
  `b > 0`.
* `PDEBase.Parabolic.hasFDerivAt_barenblatt_rpow`: explicit spatial `HasFDerivAt` of `u(·, t) ^ γ`
  on the open positivity set.
* `PDEBase.Parabolic.barenblatt_porous_medium_eq`: `C²` regularity of `u(·, t) ^ γ`, spacetime
  `HasFDerivAt` of `u`, and `u_t - Δ(u^γ) = 0` at every point with `t > 0` where `u(x, t) > 0`.
* `PDEBase.Parabolic.hasCompactSupport_barenblatt`:
  `HasCompactSupport (fun x => barenblatt γ b x t)` for each `t > 0`.
-/

open Set Filter Topology Metric InnerProductSpace Laplacian
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

/-- The temporal decay exponent `α = n / (n * (γ - 1) + 2)` in the
Barenblatt–Kompaneetz–Zeldovich solution of the porous medium equation
(Evans, *Partial Differential Equations*, 2nd ed., §4.2.2, eq. (36), printed p. 186). -/
def barenblattAlpha (n : ℕ) (γ : ℝ) : ℝ :=
  (n : ℝ) / ((n : ℝ) * (γ - 1) + 2)

/-- The spatial self-similarity exponent `β = 1 / (n * (γ - 1) + 2)` in the
Barenblatt–Kompaneetz–Zeldovich solution of the porous medium equation
(Evans, *Partial Differential Equations*, 2nd ed., §4.2.2, eq. (36), printed p. 186). -/
def barenblattBeta (n : ℕ) (γ : ℝ) : ℝ :=
  1 / ((n : ℝ) * (γ - 1) + 2)

/-- The Barenblatt–Kompaneetz–Zeldovich similarity solution of the porous medium equation
`u_t - Δ(u^γ) = 0` (`γ > 1`) on `ℝⁿ × (0, ∞)`:
`u(x, t) = (1 / t ^ α) * max (b - ((γ - 1) / (2 * γ)) * β * ‖x‖² / t ^ (2 * β)) 0 ^ (1 / (γ - 1))`
(Evans, *Partial Differential Equations*, 2nd ed., §4.2.2, eqs. (35)–(36), printed p. 186).

Note that `barenblatt` is **not** a classical solution across the free boundary
`{x | b = ((γ - 1) / (2 * γ)) * β * ‖x‖² / t ^ (2 * β)}` (for `b > 0`, `n ≥ 1`): for `γ ≥ 2`,
`u` fails to be differentiable and `u ^ γ` fails to be `C²` across the free boundary, so globally
on `ℝⁿ × (0, ∞)` it must be interpreted as a weak solution (Evans §4.2.2, printed p. 187). -/
def barenblatt {n : ℕ} (γ b : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  1 / t ^ barenblattAlpha n γ *
    max (b - (γ - 1) / (2 * γ) * barenblattBeta n γ * ‖x‖ ^ 2 / t ^ (2 * barenblattBeta n γ)) 0
      ^ (1 / (γ - 1))

private lemma barenblattDenom_pos {n : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    0 < (n : ℝ) * (γ - 1) + 2 := by
  have h1 : 0 ≤ (n : ℝ) * (γ - 1) := mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr hγ).le
  linarith

private lemma barenblattBeta_pos {n : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    0 < barenblattBeta n γ :=
  div_pos zero_lt_one (barenblattDenom_pos hγ)

private lemma barenblattAlpha_eq_mul_beta (n : ℕ) (γ : ℝ) :
    barenblattAlpha n γ = (n : ℝ) * barenblattBeta n γ := by
  unfold barenblattAlpha barenblattBeta
  ring

private lemma barenblattScaling {n : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    barenblattAlpha n γ * γ + 2 * barenblattBeta n γ = barenblattAlpha n γ + 1 := by
  have hd : (n : ℝ) * (γ - 1) + 2 ≠ 0 := (barenblattDenom_pos hγ).ne'
  unfold barenblattAlpha barenblattBeta
  field_simp [hd]
  ring

private def barenblattInner {n : ℕ} (γ b : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  b - (γ - 1) / (2 * γ) * barenblattBeta n γ * ‖x‖ ^ 2 / t ^ (2 * barenblattBeta n γ)

private lemma barenblatt_nonneg {n : ℕ} (γ b : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    0 ≤ barenblatt γ b x t :=
  mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg ht.le _))
    (Real.rpow_nonneg (le_max_right _ _) _)

private lemma barenblatt_pos_iff {n : ℕ} {γ : ℝ} (hγ : 1 < γ) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    0 < barenblatt γ b x t ↔ 0 < barenblattInner γ b x t := by
  have ht_pos : 0 < 1 / t ^ barenblattAlpha n γ :=
    one_div_pos.mpr (Real.rpow_pos_of_pos ht _)
  have hp_ne : (1 : ℝ) / (γ - 1) ≠ 0 := one_div_ne_zero (sub_pos.mpr hγ).ne'
  constructor
  · intro hpos
    by_contra hnp
    have hle : barenblattInner γ b x t ≤ 0 := le_of_not_gt hnp
    have hmax : max (barenblattInner γ b x t) 0 = 0 := max_eq_right hle
    have hzero : barenblatt γ b x t = 0 := by
      change 1 / t ^ barenblattAlpha n γ *
        max (barenblattInner γ b x t) 0 ^ (1 / (γ - 1)) = 0
      rw [hmax, Real.zero_rpow hp_ne, mul_zero]
    linarith
  · intro hg
    change 0 < 1 / t ^ barenblattAlpha n γ *
      max (barenblattInner γ b x t) 0 ^ (1 / (γ - 1))
    rw [max_eq_left hg.le]
    exact mul_pos ht_pos (Real.rpow_pos_of_pos hg _)

/-- **Non-emptiness of Barenblatt's positivity set for `b > 0`** (Evans §4.2.2, eq. (35),
printed p. 186). When `γ > 1`, `b > 0`, and `t > 0`, Barenblatt's profile is strictly positive at
the spatial origin `x = 0`. -/
theorem barenblatt_zero_pos {n : ℕ} {γ b : ℝ} (hγ : 1 < γ) (hb : 0 < b)
    {t : ℝ} (ht : 0 < t) :
    0 < barenblatt γ b (0 : EuclideanSpace ℝ (Fin n)) t := by
  rw [barenblatt_pos_iff hγ b 0 ht]
  simpa [barenblattInner] using hb

private lemma continuousAt_barenblattInner {n : ℕ} (γ b : ℝ)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => barenblattInner γ b z.1 z.2) p := by
  unfold barenblattInner
  have hnum : ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
        (γ - 1) / (2 * γ) * barenblattBeta n γ * ‖z.1‖ ^ 2) p :=
    continuousAt_const.mul (continuous_fst.continuousAt.norm.pow 2)
  have hden : ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => z.2 ^ (2 * barenblattBeta n γ)) p :=
    continuous_snd.continuousAt.rpow_const (Or.inl hp.ne')
  exact continuousAt_const.sub (hnum.div hden (Real.rpow_pos_of_pos hp _).ne')

/-- **Openness of Barenblatt's spacetime positivity set** (Evans §4.2.2, eq. (35), printed p. 186).
For `γ > 1` and `b : ℝ`, the region `{p : ℝⁿ × ℝ | 0 < p.2 ∧ 0 < barenblatt γ b p.1 p.2}` where
Barenblatt's profile is strictly positive is open in `ℝⁿ × ℝ`. -/
theorem isOpen_barenblatt_pos {n : ℕ} {γ : ℝ} (hγ : 1 < γ) (b : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2 ∧ 0 < barenblatt γ b p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp1, hp2⟩
  have hg : 0 < barenblattInner γ b p.1 p.2 := (barenblatt_pos_iff hγ b p.1 hp1).mp hp2
  have hev1 : ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 p, 0 < z.2 :=
    continuous_snd.continuousAt.eventually (Ioi_mem_nhds hp1)
  have hev2 : ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 p, 0 < barenblattInner γ b z.1 z.2 :=
    (continuousAt_barenblattInner γ b hp1).eventually (Ioi_mem_nhds hg)
  filter_upwards [hev1, hev2] with z hz1 hz2
  exact ⟨hz1, (barenblatt_pos_iff hγ b z.1 hz1).mpr hz2⟩

private lemma barenblatt_eq_smooth_of_pos {n : ℕ} {γ b : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t) (hg : 0 < barenblattInner γ b x t) :
    barenblatt γ b x t =
      t ^ (-barenblattAlpha n γ) * barenblattInner γ b x t ^ (1 / (γ - 1)) := by
  change 1 / t ^ barenblattAlpha n γ *
      max (barenblattInner γ b x t) 0 ^ (1 / (γ - 1)) = _
  rw [one_div, ← Real.rpow_neg ht.le, max_eq_left hg.le]

private lemma barenblatt_rpow_eq_smooth_of_pos {n : ℕ} {γ b : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t) (hg : 0 < barenblattInner γ b x t) :
    barenblatt γ b x t ^ γ =
      t ^ (-barenblattAlpha n γ * γ) * barenblattInner γ b x t ^ (γ / (γ - 1)) := by
  rw [barenblatt_eq_smooth_of_pos ht hg,
    Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hg.le _),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul hg.le, one_div_mul_eq_div]

private lemma eventuallyEq_barenblatt_rpow {n : ℕ} {γ : ℝ} (hγ : 1 < γ) (b : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t)
    (hpos : 0 < barenblatt γ b x t) :
    (fun y => barenblatt γ b y t ^ γ) =ᶠ[𝓝 x]
      fun y => t ^ (-barenblattAlpha n γ * γ) * barenblattInner γ b y t ^ (γ / (γ - 1)) := by
  have hg : 0 < barenblattInner γ b x t := (barenblatt_pos_iff hγ b x ht).mp hpos
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) => barenblattInner γ b y t := by
    unfold barenblattInner
    exact continuous_const.sub
      ((continuous_const.mul (continuous_norm.pow 2)).div_const _)
  filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hg)] with y hy
  exact barenblatt_rpow_eq_smooth_of_pos ht hy

/-- **Spatial Fréchet derivative of `u ^ γ` on Barenblatt's positivity set** (Evans §4.2.2,
`(w^γ)' = -β r w`, printed p. 186). At every `(x, t)` with `t > 0` and `0 < barenblatt γ b x t`,
the nonlinear diffusion flux potential `y ↦ barenblatt γ b y t ^ γ` has Fréchet derivative
`(-β / t * barenblatt γ b x t) • innerSL ℝ x` at `x`. -/
theorem hasFDerivAt_barenblatt_rpow {n : ℕ} {γ : ℝ} (hγ : 1 < γ) (b : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t)
    (hpos : 0 < barenblatt γ b x t) :
    HasFDerivAt (fun y => barenblatt γ b y t ^ γ)
      ((-barenblattBeta n γ / t * barenblatt γ b x t) • innerSL ℝ x) x := by
  have hg : 0 < barenblattInner γ b x t := (barenblatt_pos_iff hγ b x ht).mp hpos
  set α := barenblattAlpha n γ
  set β := barenblattBeta n γ
  set c := (γ - 1) / (2 * γ) * β / t ^ (2 * β)
  have hinner_eq : (fun y : EuclideanSpace ℝ (Fin n) => barenblattInner γ b y t) =
      fun y => b - c * ‖y‖ ^ 2 := by
    ext y
    simp only [barenblattInner, β, c]
    ring
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hinner_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => barenblattInner γ b y t)
      ((-(2 * c)) • innerSL ℝ x) x := by
    rw [hinner_eq]
    have h1 := ((hnorm.const_mul c).const_sub b).congr_of_eventuallyEq (EventuallyEq.of_eq rfl)
    refine h1.congr_fderiv ?_
    ext v
    simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hrpow_fd := (hinner_fd.rpow_const (p := γ / (γ - 1)) (Or.inl hg.ne')).const_mul
    (t ^ (-α * γ))
  have hrpow_fd' : HasFDerivAt
      (fun y => t ^ (-α * γ) * barenblattInner γ b y t ^ (γ / (γ - 1)))
      ((-β / t * barenblatt γ b x t) • innerSL ℝ x) x := by
    refine (hrpow_fd.congr_of_eventuallyEq (EventuallyEq.of_eq rfl)).congr_fderiv ?_
    have hγ0 : γ ≠ 0 := by linarith
    have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
    have ht2β_ne : t ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hexp_sub : γ / (γ - 1) - 1 = 1 / (γ - 1) := by
      field_simp [hγ1]
      ring
    have hscale : t ^ (-α * γ) / t ^ (2 * β) = t ^ (-α) / t := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
        show -α * γ + -(2 * β) = -(α * γ + 2 * β) by ring, barenblattScaling hγ,
        show -(α + 1) = -α + (-1 : ℝ) by ring, Real.rpow_add ht, Real.rpow_neg_one,
        div_eq_mul_inv]
    have hcoef : t ^ (-α * γ) * (γ / (γ - 1) * barenblattInner γ b x t ^ (γ / (γ - 1) - 1)) *
        -(2 * c) = -β / t * barenblatt γ b x t := by
      rw [hexp_sub, barenblatt_eq_smooth_of_pos ht hg]
      have hmul : (γ / (γ - 1)) * -(2 * c) = -β / t ^ (2 * β) := by
        dsimp only [c]
        field_simp [hγ0, hγ1, ht2β_ne]
      calc
        t ^ (-α * γ) * (γ / (γ - 1) * barenblattInner γ b x t ^ (1 / (γ - 1))) * -(2 * c)
            = ((γ / (γ - 1)) * -(2 * c)) * t ^ (-α * γ) *
                barenblattInner γ b x t ^ (1 / (γ - 1)) := by ring
        _ = (-β * (t ^ (-α * γ) / t ^ (2 * β))) *
                barenblattInner γ b x t ^ (1 / (γ - 1)) := by
              rw [hmul]
              ring
        _ = -β / t * (t ^ (-α) * barenblattInner γ b x t ^ (1 / (γ - 1))) := by
              rw [hscale]
              ring
    ext v
    simp only [smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, hcoef]
  exact hrpow_fd'.congr_of_eventuallyEq (eventuallyEq_barenblatt_rpow hγ b ht hpos)

/-- **Barenblatt's solution solves the porous medium equation on its open positivity set**
(Evans, *Partial Differential Equations*, 2nd ed., §4.2.2, Example, eqs. (35)–(36),
printed pp. 185–186).

For `γ > 1`, `b : ℝ`, `t > 0`, and `x ∈ ℝⁿ` with `0 < barenblatt γ b x t`:
1. `y ↦ barenblatt γ b y t ^ γ` is `C²` at `x` (`ContDiffAt ℝ 2`), so Mathlib's Laplacian
   `Δ (fun y => barenblatt γ b y t ^ γ) x` is a genuine classical second-order differential
   operator;
2. `z ↦ barenblatt γ b z.1 z.2` is jointly Fréchet differentiable at `(x, t)` (`HasFDerivAt`) with
   spatial gradient `du` and time partial derivative `ut`;
3. `ut - Δ (fun y => barenblatt γ b y t ^ γ) x = 0`.

Note that across the free boundary `{x | b = ((γ - 1) / (2 * γ)) * β * ‖x‖² / t ^ (2 * β)}`
(when `b > 0` and `n ≥ 1`), `barenblatt` is **not** a classical solution in general (for `γ ≥ 2`,
`u` fails to be differentiable and `u ^ γ` fails to be `C²`), so Evans's global PDE (27) on
`ℝⁿ × (0, ∞)` holds classically on the open positivity set and in the weak sense globally
(printed p. 187). -/
theorem barenblatt_porous_medium_eq {n : ℕ} {γ : ℝ} (hγ : 1 < γ) (b : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t)
    (hpos : 0 < barenblatt γ b x t) :
    ContDiffAt ℝ 2 (fun y => barenblatt γ b y t ^ γ) x ∧
      ∃ (du : EuclideanSpace ℝ (Fin n)) (ut : ℝ),
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => barenblatt γ b z.1 z.2)
          ((innerSL ℝ du).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x, t) ∧
        ut - Δ (fun y => barenblatt γ b y t ^ γ) x = 0 := by
  have hg : 0 < barenblattInner γ b x t := (barenblatt_pos_iff hγ b x ht).mp hpos
  set α := barenblattAlpha n γ
  set β := barenblattBeta n γ
  -- 1. C² regularity of y ↦ barenblatt γ b y t ^ γ at x
  have hcontDiff_inner : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin n) => barenblattInner γ b y t) := by
    unfold barenblattInner
    exact contDiff_const.sub
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _)
  have hcontDiff_rpow : ContDiffAt ℝ 2 (fun y => barenblatt γ b y t ^ γ) x := by
    have hs : ContDiffAt ℝ 2
        (fun y => t ^ (-α * γ) * barenblattInner γ b y t ^ (γ / (γ - 1))) x :=
      contDiffAt_const.mul (hcontDiff_inner.contDiffAt.rpow_const_of_ne hg.ne')
    exact hs.congr_of_eventuallyEq (eventuallyEq_barenblatt_rpow hγ b ht hpos)
  -- 2. Joint spacetime HasFDerivAt of barenblatt γ b at (x, t)
  set k := (γ - 1) / (2 * γ) * β
  set g0 := barenblattInner γ b x t
  set q := t ^ (-α) * ((1 / (γ - 1)) * g0 ^ (1 / (γ - 1) - 1))
  set dg_x : EuclideanSpace ℝ (Fin n) := (-2 * k * t ^ (-2 * β)) • x
  set dg_t : ℝ := 2 * β * k * ‖x‖ ^ 2 * t ^ (-2 * β - 1)
  set du : EuclideanSpace ℝ (Fin n) := q • dg_x
  set ut : ℝ := -α * t ^ (-α - 1) * g0 ^ (1 / (γ - 1)) + q * dg_t
  have hfst : HasFDerivAt Prod.fst
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (x, t) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
  have hsnd : HasFDerivAt Prod.snd
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (x, t) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
  have hnorm_st : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => ‖z.1‖ ^ 2)
      ((2 • innerSL ℝ x).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (x, t) :=
    hfst.norm_sq
  have ht2β_st : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => z.2 ^ (-2 * β))
      ((-2 * β * t ^ (-2 * β - 1)) •
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (x, t) :=
    hsnd.rpow_const (p := -2 * β) (Or.inl ht.ne')
  have hg_smooth_fd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => b - k * (‖z.1‖ ^ 2 * z.2 ^ (-2 * β)))
      ((innerSL ℝ dg_x).coprod (dg_t • ContinuousLinearMap.id ℝ ℝ)) (x, t) := by
    have hm := ((hnorm_st.mul ht2β_st).const_mul k).const_sub b
    refine (hm.congr_of_eventuallyEq (EventuallyEq.of_eq rfl)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨v, τ⟩
    simp only [neg_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coprod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_left, dg_x, dg_t, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hg_val : b - k * (‖x‖ ^ 2 * t ^ (-2 * β)) = g0 := by
    rw [show -2 * β = -(2 * β) by ring, Real.rpow_neg ht.le]
    simp only [g0, barenblattInner, k, β, div_eq_mul_inv]
    ring
  have hg_ne : b - k * (‖x‖ ^ 2 * t ^ (-2 * β)) ≠ 0 := by
    rw [hg_val]
    exact hg.ne'
  have htα_st : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => z.2 ^ (-α))
      ((-α * t ^ (-α - 1)) •
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (x, t) :=
    hsnd.rpow_const (p := -α) (Or.inl ht.ne')
  have hu_smooth_fd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
        z.2 ^ (-α) * (b - k * (‖z.1‖ ^ 2 * z.2 ^ (-2 * β))) ^ (1 / (γ - 1)))
      ((innerSL ℝ du).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x, t) := by
    have hr := hg_smooth_fd.rpow_const (p := 1 / (γ - 1)) (Or.inl hg_ne)
    have hprod := htα_st.mul hr
    refine (hprod.congr_of_eventuallyEq (EventuallyEq.of_eq rfl)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨v, τ⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coprod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_left, du, ut, q, smul_eq_mul]
    rw [hg_val]
    ring
  have hev_st : (fun z : EuclideanSpace ℝ (Fin n) × ℝ => barenblatt γ b z.1 z.2) =ᶠ[𝓝 (x, t)]
      fun z => z.2 ^ (-α) * (b - k * (‖z.1‖ ^ 2 * z.2 ^ (-2 * β))) ^ (1 / (γ - 1)) := by
    have hopen := isOpen_barenblatt_pos (n := n) hγ b
    filter_upwards [hopen.mem_nhds ⟨ht, hpos⟩] with z ⟨hz_t, hz_pos⟩
    have hz_g : 0 < barenblattInner γ b z.1 z.2 := (barenblatt_pos_iff hγ b z.1 hz_t).mp hz_pos
    rw [barenblatt_eq_smooth_of_pos hz_t hz_g]
    congr 2
    rw [show -2 * β = -(2 * β) by ring, Real.rpow_neg hz_t.le]
    simp only [barenblattInner, k, β, div_eq_mul_inv]
    ring
  have hu_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => barenblatt γ b z.1 z.2)
      ((innerSL ℝ du).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x, t) :=
    hu_smooth_fd.congr_of_eventuallyEq hev_st
  -- 3. Identify spatial slice HasFDerivAt and compute Δ(u^γ)(x) = ut
  have hu_x_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => barenblatt γ b y t)
      (innerSL ℝ du) x := by
    have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hc := hu_fd.comp x hinl
    refine (hc.congr_of_eventuallyEq (EventuallyEq.of_eq rfl)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hev_fderiv_rpow :
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => barenblatt γ b z t ^ γ) =ᶠ[𝓝 x]
        fun y => (-β / t * barenblatt γ b y t) • innerSL ℝ y := by
    have hcont_x : Continuous fun y : EuclideanSpace ℝ (Fin n) => (y, t) :=
      continuous_id.prodMk continuous_const
    filter_upwards [hcont_x.continuousAt.preimage_mem_nhds
      ((isOpen_barenblatt_pos hγ b).mem_nhds ⟨ht, hpos⟩)] with y ⟨_, hy⟩
    exact (hasFDerivAt_barenblatt_rpow hγ b ht hy).fderiv
  have hfd2_eq :
      fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => barenblatt γ b z t ^ γ)) x =
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
          (-β / t * barenblatt γ b y t) • innerSL ℝ y) x :=
    Filter.EventuallyEq.fderiv_eq hev_fderiv_rpow
  have hscalar_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => -β / t * barenblatt γ b y t)
      ((-β / t) • innerSL ℝ du) x :=
    (hu_x_fd.const_mul (-β / t)).congr_of_eventuallyEq (EventuallyEq.of_eq rfl)
  let innerCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    innerSL ℝ
  have hsmul_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => (-β / t * barenblatt γ b y t) • innerSL ℝ y)
      ((-β / t * barenblatt γ b x t) • innerCLM +
        ((-β / t) • innerSL ℝ du).smulRight (innerSL ℝ x)) x :=
    (hscalar_fd.smul innerCLM.hasFDerivAt).congr_of_eventuallyEq (EventuallyEq.of_eq rfl)
  have hlap_eq : Δ (fun y => barenblatt γ b y t ^ γ) x =
      -α / t * barenblatt γ b x t - β / t * ⟪du, x⟫ := by
    rw [laplacian_eq_sum_fderiv_euclidean, hfd2_eq, hsmul_fd.fderiv]
    have hsum_split :
        (∑ i : Fin n,
          ((-β / t * barenblatt γ b x t) • innerCLM +
            ((-β / t) • innerSL ℝ du).smulRight (innerSL ℝ x))
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
        (∑ i : Fin n, (-β / t * barenblatt γ b x t) *
          ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫) +
        (∑ i : Fin n, (-β / t) * (du i * x i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx_i : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
        rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]
      have hdu_i : ⟪du, EuclideanSpace.single i (1 : ℝ)⟫ = du i := by
        rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]
      have he_i : innerCLM (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ := rfl
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, he_i, hx_i, hdu_i]
      ring
    rw [hsum_split]
    have h1 : (∑ i : Fin n, (-β / t * barenblatt γ b x t) *
        ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫) =
        -α / t * barenblatt γ b x t := by
      have hon : ∀ i : Fin n,
          ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = 1 := fun i => by
        rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real,
          EuclideanSpace.basisFun_apply]
        simp
      simp_rw [hon, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show α = (n : ℝ) * β from barenblattAlpha_eq_mul_beta n γ]
      ring
    have h2 : (∑ i : Fin n, (-β / t) * (du i * x i)) = -(β / t * ⟪du, x⟫) := by
      rw [← Finset.mul_sum, ← inner_euclid_eq_sum du x]
      ring
    rw [h1, h2]
    ring
  have hut_eq : ut = -α / t * barenblatt γ b x t - β / t * ⟪du, x⟫ := by
    have ht_pow1 : t ^ (-α - 1) = t ^ (-α) / t := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]
    have ht_pow2 : t ^ (-2 * β - 1) = t ^ (-2 * β) / t := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]
    have hdu_inner : ⟪du, x⟫ = q * (-2 * k * t ^ (-2 * β) * ‖x‖ ^ 2) := by
      simp only [du, dg_x, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc]
    dsimp only [ut, dg_t]
    rw [ht_pow1, ht_pow2, hdu_inner, barenblatt_eq_smooth_of_pos ht hg]
    dsimp only [g0]
    ring
  exact ⟨hcontDiff_rpow, du, ut, hu_fd, by rw [hlap_eq, hut_eq, sub_self]⟩

/-- **Compact support of Barenblatt's solution at each positive time** (Evans, *Partial Differential
Equations*, 2nd ed., §4.2.2–4.3, printed pp. 186–187). For every `γ > 1`, `b : ℝ`, and `t > 0`,
the spatial profile `x ↦ barenblatt γ b x t` has compact support in `ℝⁿ`. -/
theorem hasCompactSupport_barenblatt {n : ℕ} {γ : ℝ} (hγ : 1 < γ) (b : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => barenblatt γ b x t) := by
  set β := barenblattBeta n γ
  have hβ : 0 < β := barenblattBeta_pos hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < 2 * γ := by linarith
  have ht2β : 0 < t ^ (2 * β) := Real.rpow_pos_of_pos ht _
  set R2 := max 0 (b * (2 * γ) * t ^ (2 * β) / ((γ - 1) * β))
  set R := Real.sqrt R2
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hpos : 0 < barenblatt γ b x t :=
    lt_of_le_of_ne (barenblatt_nonneg γ b x ht) (Ne.symm hx)
  have hg : 0 < barenblattInner γ b x t := (barenblatt_pos_iff hγ b x ht).mp hpos
  unfold barenblattInner at hg
  have hlt : (γ - 1) / (2 * γ) * β * ‖x‖ ^ 2 / t ^ (2 * β) < b := sub_pos.mp hg
  have hden_pos : 0 < (γ - 1) * β := mul_pos hγ1 hβ
  have hnorm_sq : ‖x‖ ^ 2 ≤ R2 := by
    have h1 : (γ - 1) * β * ‖x‖ ^ 2 < b * (2 * γ) * t ^ (2 * β) := by
      have hmul := (div_lt_iff₀ ht2β).mp hlt
      have heq : (γ - 1) / (2 * γ) * β * ‖x‖ ^ 2 = (γ - 1) * β * ‖x‖ ^ 2 / (2 * γ) := by ring
      rw [heq] at hmul
      have hmul2 := (div_lt_iff₀ hγ0).mp hmul
      linarith
    have h2 : ‖x‖ ^ 2 < b * (2 * γ) * t ^ (2 * β) / ((γ - 1) * β) := by
      rw [lt_div_iff₀ hden_pos]
      linarith
    exact le_trans h2.le (le_max_right 0 _)
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt R2 := Real.sqrt_le_sqrt hnorm_sq
    _ = R := rfl

end PDEBase.Parabolic
