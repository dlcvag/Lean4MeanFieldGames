/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatKernel
import PDEBase.Parabolic.HeatCauchy

/-!
# Integral and gradient estimates for the heat kernel

We establish the standard `L^q` and `W^{1,1}` integral estimates for the fundamental solution
`Φ = PDEBase.Parabolic.heatKernel` of the heat equation on `ℝⁿ` (Evans, *Partial Differential
Equations*, 2nd ed., §2.3.1, pp. 46–47):

1. Exact `L^q` integral (`integral_heatKernel_rpow`) and `L^∞` supremum (`iSup_heatKernel`) of
   `Φ(·, t)` for `t > 0` and `1 ≤ q < ∞`, together with `MemLp` and `eLpNorm` bounds for all
   `1 ≤ q ≤ ∞`.
2. Spatial Fréchet derivative `D_x Φ(x, t) = -(Φ(x, t) / (2t)) • innerSL ℝ x`
   (`hasFDerivAt_heatKernel`), pointwise domination by `Φ(·, 2t)` (`norm_fderiv_heatKernel_le`),
   integrability (`integrable_fderiv_heatKernel`), and the explicit `L¹` gradient bound
   `∫ ‖D_x Φ(x, t)‖ dx ≤ 2 ^ (n / 2) / √t` (`integral_norm_fderiv_heatKernel_le`).

## Main declarations

* `PDEBase.Parabolic.integrable_heatKernel_rpow`: `x ↦ Φ(x, t) ^ q` is integrable for `t > 0`,
  `1 ≤ q`.
* `PDEBase.Parabolic.integral_heatKernel_rpow`: exact value of `∫ Φ(x, t) ^ q dx`.
* `PDEBase.Parabolic.iSup_heatKernel`: `⨆ x, Φ(x, t) = (4 π t) ^ (-n / 2)`.
* `PDEBase.Parabolic.memLp_heatKernel`: `Φ(·, t) ∈ L^q(ℝⁿ)` for all `1 ≤ q ≤ ∞`.
* `PDEBase.Parabolic.eLpNorm_heatKernel_le`: unified `L^q` norm bound for all `1 ≤ q ≤ ∞`.
* `PDEBase.Parabolic.hasFDerivAt_heatKernel`: spatial Fréchet derivative of `Φ(·, t)`.
* `PDEBase.Parabolic.integrable_fderiv_heatKernel`: `x ↦ D_x Φ(x, t)` is Bochner integrable.
* `PDEBase.Parabolic.integral_norm_fderiv_heatKernel_le`: `∫ ‖D_x Φ(x, t)‖ dx ≤ 2 ^ (n / 2) / √t`.
-/

open MeasureTheory Real Set Filter Topology Metric ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic

/-! ### Exact `L^q` integrals and supremum of the heat kernel -/

/-- Pointwise rescaling identity: for `t > 0` and `q > 0`,
`Φ(x, t) ^ q = q ^ (-n / 2) * (4 π t) ^ (-(n / 2) * (q - 1)) * Φ(x, t / q)`. -/
theorem heatKernel_rpow_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t q : ℝ}
    (ht : 0 < t) (hq : 0 < q) :
    (heatKernel n x t) ^ q =
      q ^ (-(n : ℝ) / 2) * (4 * π * t) ^ (-(n : ℝ) / 2 * (q - 1)) *
        heatKernel n x (t / q) := by
  have h4pt : 0 < 4 * π * t := by positivity
  have h4ptq : 0 < 4 * π * (t / q) := by positivity
  unfold heatKernel
  rw [Real.mul_rpow (Real.rpow_nonneg h4pt.le _) (Real.exp_pos _).le,
    ← Real.rpow_mul h4pt.le, ← Real.exp_mul]
  have hexp : -‖x‖ ^ 2 / (4 * t) * q = -‖x‖ ^ 2 / (4 * (t / q)) := by
    field_simp
  rw [hexp]
  have hdiv : 4 * π * (t / q) = (4 * π * t) / q := by ring
  rw [hdiv, Real.div_rpow h4pt.le hq.le]
  have hcoeff :
      (4 * π * t) ^ (-(n : ℝ) / 2 * q) =
        q ^ (-(n : ℝ) / 2) * (4 * π * t) ^ (-(n : ℝ) / 2 * (q - 1)) *
          ((4 * π * t) ^ (-(n : ℝ) / 2) / q ^ (-(n : ℝ) / 2)) := by
    have hq_ne : q ^ (-(n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hpow_add : (4 * π * t) ^ (-(n : ℝ) / 2 * (q - 1)) * (4 * π * t) ^ (-(n : ℝ) / 2) =
        (4 * π * t) ^ (-(n : ℝ) / 2 * q) := by
      rw [← Real.rpow_add h4pt]
      congr 1
      ring
    calc (4 * π * t) ^ (-(n : ℝ) / 2 * q)
        = (4 * π * t) ^ (-(n : ℝ) / 2 * (q - 1)) * (4 * π * t) ^ (-(n : ℝ) / 2) :=
          hpow_add.symm
      _ = q ^ (-(n : ℝ) / 2) * (4 * π * t) ^ (-(n : ℝ) / 2 * (q - 1)) *
            ((4 * π * t) ^ (-(n : ℝ) / 2) / q ^ (-(n : ℝ) / 2)) := by
          field_simp [hq_ne]
  rw [hcoeff]
  ring

/-- For `t > 0` and `1 ≤ q`, the function `x ↦ Φ(x, t) ^ q` is Bochner integrable on `ℝⁿ`. -/
theorem integrable_heatKernel_rpow {n : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => (heatKernel n x t) ^ q) volume := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => (heatKernel n x t) ^ q) =
      fun x => (q ^ (-(n : ℝ) / 2) * (4 * π * t) ^ (-(n : ℝ) / 2 * (q - 1))) *
        heatKernel n x (t / q) :=
    funext fun x => heatKernel_rpow_eq x ht hq_pos
  rw [heq]
  exact (integrable_heatKernel (n := n) (div_pos ht hq_pos)).const_mul _

/-- Exact `L^q` integral of the heat kernel: for `t > 0` and `1 ≤ q`,
`∫_{ℝⁿ} Φ(x, t) ^ q dx = q ^ (-n / 2) * (4 π t) ^ (-(n / 2) * (q - 1))`. -/
theorem integral_heatKernel_rpow {n : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q) :
    ∫ x : EuclideanSpace ℝ (Fin n), (heatKernel n x t) ^ q =
      q ^ (-(n : ℝ) / 2) * (4 * π * t) ^ (-(n : ℝ) / 2 * (q - 1)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => (heatKernel n x t) ^ q) =
      fun x => (q ^ (-(n : ℝ) / 2) * (4 * π * t) ^ (-(n : ℝ) / 2 * (q - 1))) *
        heatKernel n x (t / q) :=
    funext fun x => heatKernel_rpow_eq x ht hq_pos
  rw [heq, integral_const_mul, integral_heatKernel (n := n) (div_pos ht hq_pos), mul_one]

/-- Pointwise upper bound on the heat kernel: `Φ(x, t) ≤ (4 π t) ^ (-n / 2)` for all `x ∈ ℝⁿ`
and `t > 0`. -/
theorem heatKernel_le_const {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatKernel n x t ≤ (4 * π * t) ^ (-(n : ℝ) / 2) := by
  unfold heatKernel
  have hle : rexp (-‖x‖ ^ 2 / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hcoeff : 0 ≤ (4 * π * t) ^ (-(n : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  simpa using mul_le_mul_of_nonneg_left hle hcoeff

/-- Exact supremum of the heat kernel: `⨆ x, Φ(x, t) = (4 π t) ^ (-n / 2)` for every `t > 0`. -/
theorem iSup_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ⨆ x : EuclideanSpace ℝ (Fin n), heatKernel n x t = (4 * π * t) ^ (-(n : ℝ) / 2) := by
  have hbdd : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) :=
    ⟨(4 * π * t) ^ (-(n : ℝ) / 2), fun _ ⟨x, hx⟩ => hx ▸ heatKernel_le_const x ht⟩
  refine le_antisymm (ciSup_le fun x => heatKernel_le_const x ht) ?_
  have h0 : heatKernel n 0 t = (4 * π * t) ^ (-(n : ℝ) / 2) := by
    simp [heatKernel]
  rw [← h0]
  exact le_ciSup hbdd 0

/-- Continuity of `x ↦ Φ(x, t)` for `t > 0`. -/
theorem continuous_heatKernel {n : ℕ} {t : ℝ} :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) := by
  unfold heatKernel
  fun_prop

/-- Exact `eLpNorm` of `Φ(·, t)` for finite `1 ≤ q < ∞`. -/
theorem eLpNorm_heatKernel_of_ne_top {n : ℕ} {t : ℝ} (ht : 0 < t)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) q volume =
      ENNReal.ofReal
        (q.toReal ^ (-(n : ℝ) / (2 * q.toReal)) *
          (4 * π * t) ^ (-(n : ℝ) / 2 * (1 - 1 / q.toReal))) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq1
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq_real
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) volume :=
    continuous_heatKernel.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hmeas]
  have hint := integrable_heatKernel_rpow (n := n) ht hq_real
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖heatKernel n x t‖ₑ ^ q.toReal =
      ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n), (heatKernel n x t) ^ q.toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => Real.rpow_nonneg (heatKernel_nonneg x ht) _)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (heatKernel_nonneg x ht),
      ENNReal.ofReal_rpow_of_nonneg (heatKernel_nonneg x ht) hq_pos.le]
  rw [hlint, integral_heatKernel_rpow ht hq_real,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq_pos.le)]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul (by positivity)]
  congr 1
  · congr 1
    field_simp [hq_pos.ne']
  · congr 1
    field_simp [hq_pos.ne']

/-- `eLpNorm` of `Φ(·, t)` in `L¹` is `1`. -/
theorem eLpNorm_heatKernel_one {n : ℕ} {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) 1 volume = 1 := by
  have h := eLpNorm_heatKernel_of_ne_top (n := n) ht le_rfl ENNReal.one_ne_top
  simpa using h

/-- `eLpNorm` of `Φ(·, t)` in `L^∞` is `(4 π t) ^ (-n / 2)`. -/
theorem eLpNorm_heatKernel_top {n : ℕ} {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) ⊤ volume =
      ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2)) := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) volume :=
    continuous_heatKernel.aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine le_antisymm ?_ ?_
  · refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => ?_)
    rw [Real.enorm_eq_ofReal (heatKernel_nonneg x ht)]
    exact ENNReal.ofReal_le_ofReal (heatKernel_le_const x ht)
  · refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hc
    have hc_lt : c.toReal < (4 * π * t) ^ (-(n : ℝ) / 2) := by
      rw [← ENNReal.ofReal_toReal hc_ne_top] at hc
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by positivity) _)).mp hc
    have h0 : heatKernel n 0 t = (4 * π * t) ^ (-(n : ℝ) / 2) := by simp [heatKernel]
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | c.toReal < heatKernel n x t} :=
      isOpen_lt continuous_const continuous_heatKernel
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        {x : EuclideanSpace ℝ (Fin n) | c.toReal < heatKernel n x t} := by
      simpa [h0] using hc_lt
    have hvol_pos : 0 < volume {x : EuclideanSpace ℝ (Fin n) | c.toReal < heatKernel n x t} :=
      hopen.measure_pos volume ⟨0, h0_mem⟩
    by_contra hnot
    have hlt_c : eLpNormEssSup (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) volume < c :=
      lt_of_not_ge hnot
    have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, ‖heatKernel n x t‖ₑ ≤ c :=
      ae_le_eLpNormEssSup.mono fun x hx => hx.trans hlt_c.le
    have hsub : {x : EuclideanSpace ℝ (Fin n) | c.toReal < heatKernel n x t} ⊆
        {x : EuclideanSpace ℝ (Fin n) | ¬ ‖heatKernel n x t‖ₑ ≤ c} := by
      intro x hx hle
      have h1 : heatKernel n x t ≤ c.toReal := by
        rw [Real.enorm_eq_ofReal (heatKernel_nonneg x ht)] at hle
        exact (ENNReal.ofReal_le_iff_le_toReal hc_ne_top).mp hle
      exact not_lt_of_ge h1 hx
    have hzero : volume {x : EuclideanSpace ℝ (Fin n) | ¬ ‖heatKernel n x t‖ₑ ≤ c} = 0 :=
      ae_iff.mp hae
    have : volume {x : EuclideanSpace ℝ (Fin n) | c.toReal < heatKernel n x t} ≤ 0 :=
      (measure_mono hsub).trans_eq hzero
    exact not_lt_of_ge this hvol_pos

/-- Unified `L^q` norm bound for the heat kernel for all `1 ≤ q ≤ ∞` (including `q = ∞`):
`‖Φ(·, t)‖_{L^q} ≤ (4 π t) ^ (-(n / 2) * (1 - 1 / q))`. -/
theorem eLpNorm_heatKernel_le {n : ℕ} {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) q volume ≤
      ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2 * (1 - q⁻¹.toReal))) := by
  by_cases hqtop : q = ⊤
  · subst hqtop
    rw [eLpNorm_heatKernel_top ht]
    simp
  · rw [eLpNorm_heatKernel_of_ne_top ht hq hqtop]
    have hq_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
    have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq_real
    have hinv : q⁻¹.toReal = 1 / q.toReal := by
      rw [ENNReal.toReal_inv, one_div]
    rw [hinv]
    refine ENNReal.ofReal_le_ofReal ?_
    have hqpow_le : q.toReal ^ (-(n : ℝ) / (2 * q.toReal)) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hq_real ?_
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by positivity)
    have h4pt_nn : 0 ≤ (4 * π * t) ^ (-(n : ℝ) / 2 * (1 - 1 / q.toReal)) :=
      Real.rpow_nonneg (by positivity) _
    simpa using mul_le_mul_of_nonneg_right hqpow_le h4pt_nn

/-- For every `t > 0` and every `1 ≤ q ≤ ∞`, `Φ(·, t) ∈ L^q(ℝⁿ)`. -/
theorem memLp_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) q volume :=
  (eLpNorm_heatKernel_le ht hq).trans_lt ENNReal.ofReal_lt_top

/-! ### Spatial gradient of the heat kernel and `L¹` gradient bound -/

/-- Spatial Fréchet derivative of the heat kernel (Evans §2.3.1, p. 46):
for `t > 0` and `x ∈ ℝⁿ`, `D_x Φ(x, t) = -(Φ(x, t) / (2t)) • innerSL ℝ x`. -/
theorem hasFDerivAt_heatKernel {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (_ht : 0 < t) :
    HasFDerivAt (fun y => heatKernel n y t)
      ((-(heatKernel n x t / (2 * t))) • innerSL ℝ x) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => -‖y‖ ^ 2 / (4 * t))
      ((-(1 / (2 * t))) • innerSL ℝ x) x := by
    have h_eq : (fun y : EuclideanSpace ℝ (Fin n) => -‖y‖ ^ 2 / (4 * t)) =
        fun y => (-(1 / (4 * t))) * ‖y‖ ^ 2 := by
      ext y; ring
    rw [h_eq]
    have hc := hsq.const_mul (-(1 / (4 * t)))
    have hclm : (-(1 / (4 * t))) • ((2 : ℕ) • innerSL ℝ x) =
        (-(1 / (2 * t))) • innerSL ℝ x := by
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rwa [hclm] at hc
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => rexp (-‖y‖ ^ 2 / (4 * t)))
      (rexp (-‖x‖ ^ 2 / (4 * t)) • ((-(1 / (2 * t))) • innerSL ℝ x)) x :=
    harg.exp
  have hc2 := hexp.const_mul ((4 * π * t) ^ (-(n : ℝ) / 2))
  have hclm2 : ((4 * π * t) ^ (-(n : ℝ) / 2)) •
        (rexp (-‖x‖ ^ 2 / (4 * t)) • ((-(1 / (2 * t))) • innerSL ℝ x)) =
      (-(heatKernel n x t / (2 * t))) • innerSL ℝ x := by
    ext v
    simp only [heatKernel, smul_apply, smul_eq_mul]
    ring
  rwa [hclm2] at hc2

/-- Exact operator norm of the spatial gradient of the heat kernel:
`‖D_x Φ(x, t)‖ = (‖x‖ / (2t)) * Φ(x, t)` for `t > 0`. -/
theorem norm_fderiv_heatKernel {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fun y => heatKernel n y t) x‖ = ‖x‖ / (2 * t) * heatKernel n x t := by
  rw [(hasFDerivAt_heatKernel x ht).fderiv, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (div_pos (heatKernel_pos x ht) (by positivity)), innerSL_apply_norm]
  ring

/-- Pointwise domination of the spatial gradient of `Φ(·, t)` by `Φ(·, 2t)`:
`‖D_x Φ(x, t)‖ ≤ (2 ^ (n / 2) / √t) * Φ(x, 2t)` for all `x ∈ ℝⁿ` and `t > 0`. -/
theorem norm_fderiv_heatKernel_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fun y => heatKernel n y t) x‖ ≤
      (2 ^ ((n : ℝ) / 2) / √t) * heatKernel n x (2 * t) := by
  rw [norm_fderiv_heatKernel x ht]
  let r : ℝ := ‖x‖ / (2 * √t)
  have hr_nn : 0 ≤ r := by positivity
  have hr_le_exp : r ≤ rexp (r ^ 2 / 2) := by
    have h1 : r ≤ r ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (r - 1)]
    exact h1.trans (Real.add_one_le_exp (r ^ 2 / 2))
  have hr_exp_le : r * rexp (-(r ^ 2)) ≤ rexp (-(r ^ 2 / 2)) := by
    have hsplit : rexp (-(r ^ 2)) = rexp (-(r ^ 2 / 2)) * rexp (-(r ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcancel : rexp (r ^ 2 / 2) * rexp (-(r ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc r * rexp (-(r ^ 2))
        = (r * rexp (-(r ^ 2 / 2))) * rexp (-(r ^ 2 / 2)) := by rw [hsplit]; ring
      _ ≤ (rexp (r ^ 2 / 2) * rexp (-(r ^ 2 / 2))) * rexp (-(r ^ 2 / 2)) := by
          gcongr
      _ = rexp (-(r ^ 2 / 2)) := by rw [hcancel, one_mul]
  have hr_sq : r ^ 2 = ‖x‖ ^ 2 / (4 * t) := by
    dsimp [r]
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    ring
  have hr_sq2 : r ^ 2 / 2 = ‖x‖ ^ 2 / (4 * (2 * t)) := by
    rw [hr_sq]
    ring
  have hx_over_2t : ‖x‖ / (2 * t) = (1 / √t) * r := by
    dsimp [r]
    have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hst]
    rw [Real.sq_sqrt ht.le]
  have h4pt_eq : (4 * π * t) ^ (-(n : ℝ) / 2) =
      2 ^ ((n : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) := by
    have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
    rw [hmul, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 4 * π * t),
      ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    have h0 : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  unfold heatKernel
  calc ‖x‖ / (2 * t) * ((4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖x‖ ^ 2 / (4 * t)))
      = (1 / √t) * (4 * π * t) ^ (-(n : ℝ) / 2) * (r * rexp (-(r ^ 2))) := by
        rw [hx_over_2t, hr_sq]
        have hneg : -‖x‖ ^ 2 / (4 * t) = -(‖x‖ ^ 2 / (4 * t)) := by ring
        rw [hneg]
        ring
    _ ≤ (1 / √t) * (4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-(r ^ 2 / 2)) := by
        gcongr
    _ = (2 ^ ((n : ℝ) / 2) / √t) *
          ((4 * π * (2 * t)) ^ (-(n : ℝ) / 2) * rexp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by
        rw [h4pt_eq, hr_sq2]
        have hneg : -‖x‖ ^ 2 / (4 * (2 * t)) = -(‖x‖ ^ 2 / (4 * (2 * t))) := by ring
        rw [hneg]
        ring

/-- Continuity of `x ↦ D_x Φ(x, t)` for `t > 0`. -/
theorem continuous_fderiv_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => fderiv ℝ (fun y => heatKernel n y t) x) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => fderiv ℝ (fun y => heatKernel n y t) x) =
      fun x => (-(heatKernel n x t / (2 * t))) • innerSL ℝ x :=
    funext fun x => (hasFDerivAt_heatKernel x ht).fderiv
  rw [heq]
  exact ((continuous_heatKernel.div_const (2 * t)).neg).smul (innerSL ℝ).continuous

/-- For every `t > 0`, the spatial gradient `x ↦ D_x Φ(x, t)` is Bochner integrable on `ℝⁿ`. -/
theorem integrable_fderiv_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => fderiv ℝ (fun y => heatKernel n y t) x)
      volume := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (2 ^ ((n : ℝ) / 2) / √t) * heatKernel n x (2 * t)) volume :=
    (integrable_heatKernel (n := n) (by positivity : 0 < 2 * t)).const_mul _
  exact hdom.mono' (continuous_fderiv_heatKernel ht).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_fderiv_heatKernel_le x ht)

/-- Explicit `L¹` gradient bound for the heat kernel:
`∫_{ℝⁿ} ‖D_x Φ(x, t)‖ dx ≤ 2 ^ (n / 2) / √t` for every `t > 0`. -/
theorem integral_norm_fderiv_heatKernel_le {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fun y => heatKernel n y t) x‖ ≤
      2 ^ ((n : ℝ) / 2) / √t := by
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ (fun y => heatKernel n y t) x‖) volume :=
    (integrable_fderiv_heatKernel ht).norm
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (2 ^ ((n : ℝ) / 2) / √t) * heatKernel n x (2 * t)) volume :=
    (integrable_heatKernel (n := n) (by positivity : 0 < 2 * t)).const_mul _
  calc ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fun y => heatKernel n y t) x‖
      ≤ ∫ x : EuclideanSpace ℝ (Fin n), (2 ^ ((n : ℝ) / 2) / √t) * heatKernel n x (2 * t) :=
        integral_mono hint1 hint2 (fun x => norm_fderiv_heatKernel_le x ht)
    _ = 2 ^ ((n : ℝ) / 2) / √t := by
        rw [integral_const_mul, integral_heatKernel (n := n) (by positivity : 0 < 2 * t), mul_one]

/-- `L¹` `eLpNorm` bound for the spatial gradient of the heat kernel:
`eLpNorm (fun x => D_x Φ(x, t)) 1 volume ≤ ENNReal.ofReal (2 ^ (n / 2) / √t)`. -/
theorem eLpNorm_fderiv_heatKernel_one_le {n : ℕ} {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => fderiv ℝ (fun y => heatKernel n y t) x) 1 volume ≤
      ENNReal.ofReal (2 ^ ((n : ℝ) / 2) / √t) := by
  rw [eLpNorm_one_eq_lintegral_enorm (continuous_fderiv_heatKernel ht).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm (integrable_fderiv_heatKernel ht)]
  exact ENNReal.ofReal_le_ofReal (integral_norm_fderiv_heatKernel_le ht)

end PDEBase.Parabolic
