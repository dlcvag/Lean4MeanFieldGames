/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.PowerMap
import AnalysisBase.Convex.GammaPower

/-!
# Monotonicity, continuity, and Young bounds for the `p`-power duality map

For a real exponent `p > 1` and a real inner product space `E`, the power map
`powerMap p v = ‖v‖ ^ (p - 2) • v` (which satisfies `powerMap p 0 = 0` for all `p : ℝ`) is the
pointwise form of the duality map of `L^p` and of the `p`-Laplacian. Norm growth, non-strict
monotonicity, and continuity delegate directly to `AnalysisBase.Convex.GammaPower`; this module
adds strict monotonicity, the exact unshifted radial lower bound, scalar (`ℝ`) corollaries, and
sharp Young-inequality bounds:

* `AnalysisBase.Monotone.powerMap`: `v ↦ ‖v‖ ^ (p - 2) • v`, defined in
  `AnalysisBase.Spec.Monotone.PowerMap`.
* `AnalysisBase.Monotone.powerMap_zero`: `powerMap p 0 = 0`.
* `AnalysisBase.Monotone.norm_powerMap`: `‖powerMap p v‖ = ‖v‖ ^ (p - 1)`.
* `AnalysisBase.Monotone.inner_powerMap_self`: `⟪powerMap p v, v⟫ = ‖v‖ ^ p`.
* `AnalysisBase.Monotone.inner_powerMap_sub_ge`:
  `(‖v‖ ^ (p - 1) - ‖w‖ ^ (p - 1)) * (‖v‖ - ‖w‖) ≤ ⟪powerMap p v - powerMap p w, v - w⟫`.
* `AnalysisBase.Monotone.inner_powerMap_sub_nonneg`:
  `0 ≤ ⟪powerMap p v - powerMap p w, v - w⟫`.
* `AnalysisBase.Monotone.inner_powerMap_sub_eq_zero_iff` and
  `AnalysisBase.Monotone.inner_powerMap_sub_pos`: strict monotonicity (`equality ↔ v = w`).
* `AnalysisBase.Monotone.continuous_powerMap`: continuity of `powerMap p` on `E` for all `1 < p`.
* `AnalysisBase.Monotone.powerMap_real`, `AnalysisBase.Monotone.abs_rpow_sub_two_mul`,
  `AnalysisBase.Monotone.rpow_sub_two_mul_mul_self`,
  `AnalysisBase.Monotone.rpow_sub_two_mul_sub_ge`,
  `AnalysisBase.Monotone.rpow_sub_two_mul_sub_nonneg`,
  `AnalysisBase.Monotone.rpow_sub_two_mul_sub_eq_zero_iff`,
  `AnalysisBase.Monotone.rpow_sub_two_mul_strictMono`, and
  `AnalysisBase.Monotone.continuous_rpow_sub_two_mul`: scalar (`E = ℝ`) corollaries for
  `t ↦ |t| ^ (p - 2) * t`.
* `AnalysisBase.Monotone.abs_inner_powerMap_le`,
  `AnalysisBase.Monotone.abs_inner_powerMap_le_young`, and
  `AnalysisBase.Monotone.inner_powerMap_le_young`: Cauchy–Schwarz and Young bounds with the
  conjugate exponent `q`.
-/

noncomputable section

open scoped Topology RealInnerProductSpace

namespace AnalysisBase.Monotone

/-- **Value of the power map at zero.** For every real exponent `p`, `powerMap p 0 = 0`. -/
@[simp]
theorem powerMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) :
    powerMap p (0 : E) = 0 :=
  smul_zero _

/-- **Norm of the power map.** For `1 < p`, `‖powerMap p v‖ = ‖v‖ ^ (p - 1)`. -/
theorem norm_powerMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (v : E) :
    ‖powerMap p v‖ = ‖v‖ ^ (p - 1) :=
  AnalysisBase.Convex.norm_norm_rpow_smul hp v

/-- **Inner product of the power map with its argument.** For `1 < p`,
`⟪powerMap p v, v⟫ = ‖v‖ ^ p`. -/
theorem inner_powerMap_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (v : E) :
    inner ℝ (powerMap p v) v = ‖v‖ ^ p := by
  rw [powerMap, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
    ← Real.rpow_add_one' (norm_nonneg v) (by linarith),
    ← Real.rpow_add_one' (norm_nonneg v) (by linarith)]
  congr 1
  ring

/-- **Quantitative radial lower bound for the power map.** For `1 < p` and `v, w : E`,
`(‖v‖ ^ (p - 1) - ‖w‖ ^ (p - 1)) * (‖v‖ - ‖w‖) ≤ ⟪powerMap p v - powerMap p w, v - w⟫`. -/
theorem inner_powerMap_sub_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (v w : E) :
    (‖v‖ ^ (p - 1) - ‖w‖ ^ (p - 1)) * (‖v‖ - ‖w‖) ≤
      inner ℝ (powerMap p v - powerMap p w) (v - w) := by
  have hvw : inner ℝ (powerMap p v) w ≤ ‖v‖ ^ (p - 1) * ‖w‖ := by
    simpa [norm_powerMap hp v] using real_inner_le_norm (powerMap p v) w
  have hwv : inner ℝ (powerMap p w) v ≤ ‖w‖ ^ (p - 1) * ‖v‖ := by
    simpa [norm_powerMap hp w] using real_inner_le_norm (powerMap p w) v
  have hp_norm (z : E) : ‖z‖ ^ (p - 1) * ‖z‖ = ‖z‖ ^ p := by
    rw [← Real.rpow_add_one' (norm_nonneg z) (by linarith)]
    congr 1
    ring
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_powerMap_self hp v, inner_powerMap_self hp w]
  nlinarith [hp_norm v, hp_norm w]

/-- **Monotonicity of the power map.** For `1 < p` and `v, w : E`,
`0 ≤ ⟪powerMap p v - powerMap p w, v - w⟫`. -/
theorem inner_powerMap_sub_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (v w : E) :
    0 ≤ inner ℝ (powerMap p v - powerMap p w) (v - w) :=
  AnalysisBase.Convex.inner_norm_rpow_smul_sub_nonneg hp v w

/-- **Strict monotonicity of the power map (equality characterization).** For `1 < p` and
`v, w : E`, `⟪powerMap p v - powerMap p w, v - w⟫ = 0` if and only if `v = w`. -/
theorem inner_powerMap_sub_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (v w : E) :
    inner ℝ (powerMap p v - powerMap p w) (v - w) = 0 ↔ v = w := by
  constructor
  · intro hzero
    have hrad : (‖v‖ ^ (p - 1) - ‖w‖ ^ (p - 1)) * (‖v‖ - ‖w‖) ≤ 0 :=
      (inner_powerMap_sub_ge hp v w).trans_eq hzero
    have hnorm : ‖v‖ = ‖w‖ := by
      rcases lt_trichotomy ‖v‖ ‖w‖ with hlt | heq | hgt
      · have hpow : ‖v‖ ^ (p - 1) < ‖w‖ ^ (p - 1) :=
          Real.rpow_lt_rpow (norm_nonneg v) hlt (by linarith)
        have hpos : 0 < (‖v‖ ^ (p - 1) - ‖w‖ ^ (p - 1)) * (‖v‖ - ‖w‖) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr hpow) (sub_neg.mpr hlt)
        exact False.elim (hrad.not_gt hpos)
      · exact heq
      · have hpow : ‖w‖ ^ (p - 1) < ‖v‖ ^ (p - 1) :=
          Real.rpow_lt_rpow (norm_nonneg w) hgt (by linarith)
        have hpos : 0 < (‖v‖ ^ (p - 1) - ‖w‖ ^ (p - 1)) * (‖v‖ - ‖w‖) :=
          mul_pos (sub_pos.mpr hpow) (sub_pos.mpr hgt)
        exact False.elim (hrad.not_gt hpos)
    by_cases hv : v = 0
    · subst hv
      have hw0 : ‖w‖ = 0 := by simpa using hnorm.symm
      exact (norm_eq_zero.mp hw0).symm
    · have hsub : powerMap p v - powerMap p w = ‖v‖ ^ (p - 2) • (v - w) := by
        simp only [powerMap, hnorm, smul_sub]
      rw [hsub, real_inner_smul_left, mul_eq_zero] at hzero
      have hpow_ne : ‖v‖ ^ (p - 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) (p - 2)).ne'
      have hinner_zero : inner ℝ (v - w) (v - w) = 0 := hzero.resolve_left hpow_ne
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner_zero)
  · rintro rfl
    simp

/-- **Strict monotonicity of the power map.** For `1 < p` and `v ≠ w`,
`0 < ⟪powerMap p v - powerMap p w, v - w⟫`. -/
theorem inner_powerMap_sub_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) {v w : E} (hvw : v ≠ w) :
    0 < inner ℝ (powerMap p v - powerMap p w) (v - w) :=
  lt_of_le_of_ne (inner_powerMap_sub_nonneg hp v w)
    (Ne.symm ((inner_powerMap_sub_eq_zero_iff hp v w).not.mpr hvw))

/-- **Continuity of the power map.** For `1 < p`, `powerMap p : E → E` is continuous on `E`
(including at `0` when `1 < p < 2`). -/
theorem continuous_powerMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) :
    Continuous (powerMap p : E → E) :=
  AnalysisBase.Convex.continuous_norm_rpow_smul hp

/-- **Scalar form of the power map on `ℝ`.** For any `p, t : ℝ`,
`powerMap p t = |t| ^ (p - 2) * t`. -/
theorem powerMap_real (p t : ℝ) :
    powerMap p t = |t| ^ (p - 2) * t := by
  simp [powerMap, Real.norm_eq_abs]

/-- **Absolute value of the scalar power map.** For `1 < p` and `t : ℝ`,
`|(|t| ^ (p - 2) * t)| = |t| ^ (p - 1)`. -/
theorem abs_rpow_sub_two_mul {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |(|t| ^ (p - 2) * t)| = |t| ^ (p - 1) := by
  simpa [powerMap_real, Real.norm_eq_abs] using norm_powerMap hp t

/-- **Product of the scalar power map with its argument.** For `1 < p` and `t : ℝ`,
`(|t| ^ (p - 2) * t) * t = |t| ^ p`. -/
theorem rpow_sub_two_mul_mul_self {p : ℝ} (hp : 1 < p) (t : ℝ) :
    (|t| ^ (p - 2) * t) * t = |t| ^ p := by
  have h := inner_powerMap_self hp t
  simpa [powerMap_real, Real.norm_eq_abs, mul_comm] using h

/-- **Quantitative lower bound for the scalar power map.** For `1 < p` and `t, s : ℝ`,
`(|t| ^ (p - 1) - |s| ^ (p - 1)) * (|t| - |s|) ≤
  (|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s)`. -/
theorem rpow_sub_two_mul_sub_ge {p : ℝ} (hp : 1 < p) (t s : ℝ) :
    (|t| ^ (p - 1) - |s| ^ (p - 1)) * (|t| - |s|) ≤
      (|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s) := by
  have h := inner_powerMap_sub_ge hp t s
  simpa [powerMap_real, Real.norm_eq_abs, mul_comm] using h

/-- **Monotonicity of the scalar power map.** For `1 < p` and `t, s : ℝ`,
`0 ≤ (|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s)`. -/
theorem rpow_sub_two_mul_sub_nonneg {p : ℝ} (hp : 1 < p) (t s : ℝ) :
    0 ≤ (|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s) := by
  have h := inner_powerMap_sub_nonneg hp t s
  simpa [powerMap_real, mul_comm] using h

/-- **Equality in scalar power-map monotonicity.** For `1 < p` and `t, s : ℝ`,
`(|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s) = 0 ↔ t = s`. -/
theorem rpow_sub_two_mul_sub_eq_zero_iff {p : ℝ} (hp : 1 < p) (t s : ℝ) :
    (|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s) = 0 ↔ t = s := by
  have h := inner_powerMap_sub_eq_zero_iff hp t s
  simpa [powerMap_real, mul_comm] using h

/-- **Strict monotonicity of the scalar power map `t ↦ |t| ^ (p - 2) * t`.** -/
theorem rpow_sub_two_mul_strictMono {p : ℝ} (hp : 1 < p) :
    StrictMono (fun t : ℝ => |t| ^ (p - 2) * t) := by
  intro s t hst
  have hpos : 0 < (|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s) := by
    have h := inner_powerMap_sub_pos hp (ne_of_gt hst)
    simpa [powerMap_real, mul_comm] using h
  have hts : 0 < t - s := sub_pos.mpr hst
  have hsub : 0 < |t| ^ (p - 2) * t - |s| ^ (p - 2) * s :=
    pos_of_mul_pos_left hpos hts.le
  exact sub_pos.mp hsub

/-- **Continuity of the scalar power map `t ↦ |t| ^ (p - 2) * t`.** -/
theorem continuous_rpow_sub_two_mul {p : ℝ} (hp : 1 < p) :
    Continuous (fun t : ℝ => |t| ^ (p - 2) * t) := by
  simpa only [← powerMap_real] using (continuous_powerMap hp : Continuous (powerMap p : ℝ → ℝ))

/-- **Cauchy–Schwarz bound for the power map.** For `1 < p` and `v, w : E`,
`|⟪powerMap p v, w⟫| ≤ ‖v‖ ^ (p - 1) * ‖w‖`. -/
theorem abs_inner_powerMap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (v w : E) :
    |inner ℝ (powerMap p v) w| ≤ ‖v‖ ^ (p - 1) * ‖w‖ := by
  simpa [norm_powerMap hp v] using abs_real_inner_le_norm (powerMap p v) w

/-- **Two-sided Young inequality for the power map.** For Hölder conjugate exponents `p, q : ℝ`
(`p.HolderConjugate q`) and `v, w : E`,
`|⟪powerMap p v, w⟫| ≤ ‖v‖ ^ p / q + ‖w‖ ^ p / p`. -/
theorem abs_inner_powerMap_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : ℝ} (hpq : p.HolderConjugate q) (v w : E) :
    |inner ℝ (powerMap p v) w| ≤ ‖v‖ ^ p / q + ‖w‖ ^ p / p := by
  have hp : 1 < p := hpq.lt
  have hcs := abs_inner_powerMap_le hp v w
  have hyoung := Real.young_inequality_of_nonneg
    (Real.rpow_nonneg (norm_nonneg v) (p - 1)) (norm_nonneg w) hpq.symm
  have hexp : (‖v‖ ^ (p - 1)) ^ q = ‖v‖ ^ p := by
    rw [← Real.rpow_mul (norm_nonneg v), hpq.sub_one_mul_conj]
  rw [hexp] at hyoung
  exact hcs.trans hyoung

/-- **Young inequality for the power map.** For Hölder conjugate exponents `p, q : ℝ`
(`p.HolderConjugate q`) and `v, w : E`,
`⟪powerMap p v, w⟫ ≤ ‖v‖ ^ p / q + ‖w‖ ^ p / p`. -/
theorem inner_powerMap_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : ℝ} (hpq : p.HolderConjugate q) (v w : E) :
    inner ℝ (powerMap p v) w ≤ ‖v‖ ^ p / q + ‖w‖ ^ p / p :=
  (le_abs_self _).trans (abs_inner_powerMap_le_young hpq v w)

end AnalysisBase.Monotone
