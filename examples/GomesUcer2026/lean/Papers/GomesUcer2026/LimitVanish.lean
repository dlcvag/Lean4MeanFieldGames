/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicEnergy

/-!
# The regularizing terms vanish in the limit (`main.tex` lines 2077 and 2080)

`regularization_vanishes`: if `ε_n → 0` and `ε_n ∫ (|Dv_n|^γ + |(v_n)_t|^γ) ≤ C`, then for each
fixed `v` in the Sobolev graph, `ε_n ∫ (|Dv|^γ - |Dv|^{γ-2} Dv · Dv_n + |v_t|^γ - |v_t|^{γ-2} v_t
(v_n)_t) → 0` (the paper: "the `ε`-regularization terms vanish by `ut-minus-bound`, `ut-plus-bound`
and `Du.bound`"). The cross terms are handled by Hölder's inequality with exponents `γ′, γ`: `ε ∫ f
w ≤ ‖f‖_{γ′} ε^{1/γ′} (ε ∫ w^γ)^{1/γ}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- `ε ∫ f w → 0` when `f ∈ L^{γ′}` is fixed and `ε ∫ w^γ` stays bounded. -/
theorem tendsto_eps_mul_pairing {γ C0 : ℝ} (hγ : 1 < γ) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f)
    (hf : MemLp f (ENNReal.ofReal γ.conjExponent) μ) {w : ℕ → Ω → ℝ}
    (hw0 : ∀ n, 0 ≤ᵐ[μ] w n) (hw : ∀ n, MemLp (w n) (ENNReal.ofReal γ) μ)
    (hbound : ∀ n, ε n * ∫ z, (w n z) ^ γ ∂μ ≤ C0) :
    Tendsto (fun n => ε n * ∫ z, f z * w n z ∂μ) atTop (𝓝 0) := by
  set q := γ.conjExponent with hq
  have hpq : q.HolderConjugate γ := (Real.HolderConjugate.conjExponent hγ).symm
  have hq0 : 0 < q := by linarith [hpq.lt]
  have hγ0 : 0 < γ := by linarith
  have hsum : 1 / q + 1 / γ = 1 := by
    have := hpq.inv_add_inv_eq_one
    simpa [one_div] using this
  set A := (∫ z, f z ^ q ∂μ) ^ (1 / q) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (integral_nonneg_of_ae (by
    filter_upwards [hf0] with z hz; exact Real.rpow_nonneg hz q)) _
  have hC0 : ∀ n, 0 ≤ C0 := fun n => le_trans (mul_nonneg (hε n).le (integral_nonneg_of_ae (by
    filter_upwards [hw0 n] with z hz; exact Real.rpow_nonneg hz γ))) (hbound n)
  have key : ∀ n, ‖ε n * ∫ z, f z * w n z ∂μ‖ ≤ A * (C0 ^ (1 / γ) * ε n ^ (1 / q)) := by
    intro n
    have hI0 : 0 ≤ ∫ z, f z * w n z ∂μ := integral_nonneg_of_ae (by
      filter_upwards [hf0, hw0 n] with z h1 h2; exact mul_nonneg h1 h2)
    rw [Real.norm_of_nonneg (mul_nonneg (hε n).le hI0)]
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0 (hw0 n) hf (hw n)
    set Bn := ∫ z, (w n z) ^ γ ∂μ with hBn
    have hBn0 : 0 ≤ Bn := integral_nonneg_of_ae (by
      filter_upwards [hw0 n] with z hz; exact Real.rpow_nonneg hz γ)
    have h1 : ε n * ∫ z, f z * w n z ∂μ ≤ ε n * (A * Bn ^ (1 / γ)) :=
      mul_le_mul_of_nonneg_left hH (hε n).le
    have h2 : ε n = ε n ^ (1 / q) * ε n ^ (1 / γ) := by
      rw [← Real.rpow_add (hε n), hsum, Real.rpow_one]
    have h3 : ε n * (A * Bn ^ (1 / γ)) = A * (ε n ^ (1 / q) * (ε n * Bn) ^ (1 / γ)) := by
      rw [Real.mul_rpow (hε n).le hBn0]
      conv_lhs => rw [h2]
      ring
    have h4 : (ε n * Bn) ^ (1 / γ) ≤ C0 ^ (1 / γ) :=
      Real.rpow_le_rpow (mul_nonneg (hε n).le hBn0) (hbound n) (by positivity)
    calc ε n * ∫ z, f z * w n z ∂μ ≤ ε n * (A * Bn ^ (1 / γ)) := h1
      _ = A * (ε n ^ (1 / q) * (ε n * Bn) ^ (1 / γ)) := h3
      _ ≤ A * (ε n ^ (1 / q) * C0 ^ (1 / γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4
          (Real.rpow_nonneg (hε n).le _)) hA0
      _ = A * (C0 ^ (1 / γ) * ε n ^ (1 / q)) := by ring
  have hlim : Tendsto (fun n => A * (C0 ^ (1 / γ) * ε n ^ (1 / q))) atTop (𝓝 0) := by
    have h := hε0.rpow_const (p := 1 / q) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h
    simpa using (h.const_mul (C0 ^ (1 / γ))).const_mul A
  exact squeeze_zero_norm key hlim

end Abstract

section Pointwise

variable {d : ℕ} {γ : ℝ}

theorem rpow_sub_two_mul (hγ : 1 < γ) {t : ℝ} (ht : 0 ≤ t) : t ^ (γ - 2) * t = t ^ (γ - 1) := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [mul_zero, Real.zero_rpow (by linarith : (0:ℝ) < γ - 1).ne']
  · rw [← Real.rpow_add_one h.ne']
    ring_nf

theorem rpow_sub_one_mul (hγ : 1 < γ) {t : ℝ} (ht : 0 ≤ t) : t ^ (γ - 1) * t = t ^ γ := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by linarith : (0:ℝ) < γ - 1).ne', zero_mul,
      Real.zero_rpow (by linarith : (0:ℝ) < γ).ne']
  · rw [← Real.rpow_add_one h.ne']
    ring_nf

theorem abs_vector_term_le (hγ : 1 < γ) (x y : E d) :
    |inner ℝ (‖x‖ ^ (γ - 2) • x) (x - y)| ≤ ‖x‖ ^ γ + ‖x‖ ^ (γ - 1) * ‖y‖ := by
  have h0 : 0 ≤ ‖x‖ ^ (γ - 2) := Real.rpow_nonneg (norm_nonneg _) _
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg h0]
  have h1 : |inner ℝ x (x - y)| ≤ ‖x‖ * (‖x‖ + ‖y‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    exact (norm_sub_le _ _)
  calc ‖x‖ ^ (γ - 2) * |inner ℝ x (x - y)| ≤ ‖x‖ ^ (γ - 2) * (‖x‖ * (‖x‖ + ‖y‖)) := by gcongr
    _ = (‖x‖ ^ (γ - 2) * ‖x‖) * ‖x‖ + (‖x‖ ^ (γ - 2) * ‖x‖) * ‖y‖ := by ring
    _ = ‖x‖ ^ γ + ‖x‖ ^ (γ - 1) * ‖y‖ := by
      rw [rpow_sub_two_mul hγ (norm_nonneg _), rpow_sub_one_mul hγ (norm_nonneg _)]

theorem abs_scalar_term_le (hγ : 1 < γ) (a c : ℝ) :
    |(|a| ^ (γ - 2) * a * (a - c))| ≤ |a| ^ γ + |a| ^ (γ - 1) * |c| := by
  have h0 : 0 ≤ |a| ^ (γ - 2) := Real.rpow_nonneg (abs_nonneg _) _
  rw [abs_mul, abs_mul, abs_of_nonneg h0]
  have h1 : |a - c| ≤ |a| + |c| := abs_sub _ _
  calc |a| ^ (γ - 2) * |a| * |a - c| ≤ |a| ^ (γ - 2) * |a| * (|a| + |c|) := by gcongr
    _ = (|a| ^ (γ - 2) * |a|) * |a| + (|a| ^ (γ - 2) * |a|) * |c| := by ring
    _ = |a| ^ γ + |a| ^ (γ - 1) * |c| := by
      rw [rpow_sub_two_mul hγ (abs_nonneg _), rpow_sub_one_mul hγ (abs_nonneg _)]

end Pointwise

section Main

variable {d : ℕ} {T : ℝ}

theorem memLp_norm_rpow_conj {γ : ℝ} (hγ : 1 < γ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Type*} [NormedAddCommGroup F] {f : Ω → F}
    (hf : MemLp f (ENNReal.ofReal γ) μ) :
    MemLp (fun z => ‖f z‖ ^ (γ - 1)) (ENNReal.ofReal γ.conjExponent) μ := by
  have h := hf.norm.norm_rpow_div (ENNReal.ofReal (γ - 1))
  have h1 : 0 < γ - 1 := by linarith
  rw [ENNReal.toReal_ofReal h1.le, ← ENNReal.ofReal_div_of_pos h1] at h
  simpa only [norm_norm, Real.conjExponent] using h

/-- **The regularizing terms vanish** (`main.tex` 2077, 2080). -/
theorem regularization_vanishes {g : ℝ≥0∞} [Fact (1 ≤ g)] {γ C : ℝ} (hγ : 1 < γ)
    (hg : g = ENNReal.ofReal γ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (u : ℕ → SobolevGraph d T g)
    (hu : ∀ n, ε n * (∫ z, (‖dx (u n) z‖ ^ γ + |dt (u n) z| ^ γ) ∂cylinderMeasure d T) ≤ C)
    (v : SobolevGraph d T g) :
    Tendsto (fun n => ε n * ∫ z, regularizer γ v (v - u n) z ∂cylinderMeasure d T)
      atTop (𝓝 0) := by
  subst hg
  set μ := cylinderMeasure d T with hμ
  have hγ0 : 0 < γ := by linarith
  have hdx : ∀ w : SobolevGraph d T (ENNReal.ofReal γ), MemLp (dx w) (ENNReal.ofReal γ) μ :=
    fun w => memLp_piLp_iff.2 fun i => Lp.memLp _
  have hdt : ∀ w : SobolevGraph d T (ENNReal.ofReal γ), MemLp (dt w) (ENNReal.ofReal γ) μ :=
    fun w => Lp.memLp _
  have hint_pow : ∀ {F : Type} [NormedAddCommGroup F] {f : Q d → F},
      MemLp f (ENNReal.ofReal γ) μ → Integrable (fun z => ‖f z‖ ^ γ) μ := fun h => by
    have := h.integrable_norm_rpow'
    rwa [ENNReal.toReal_ofReal hγ0.le] at this
  set fX : Q d → ℝ := fun z => ‖dx v z‖ ^ (γ - 1) with hfX
  set fT : Q d → ℝ := fun z => ‖dt v z‖ ^ (γ - 1) with hfT
  have hfXm : MemLp fX (ENNReal.ofReal γ.conjExponent) μ := memLp_norm_rpow_conj hγ (hdx v)
  have hfTm : MemLp fT (ENNReal.ofReal γ.conjExponent) μ := memLp_norm_rpow_conj hγ (hdt v)
  have hfX0 : 0 ≤ᵐ[μ] fX := Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hfT0 : 0 ≤ᵐ[μ] fT := Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
  set wX : ℕ → Q d → ℝ := fun n z => ‖dx (u n) z‖ with hwX
  set wT : ℕ → Q d → ℝ := fun n z => ‖dt (u n) z‖ with hwT
  have hwXm : ∀ n, MemLp (wX n) (ENNReal.ofReal γ) μ := fun n => (hdx (u n)).norm
  have hwTm : ∀ n, MemLp (wT n) (ENNReal.ofReal γ) μ := fun n => (hdt (u n)).norm
  have hwX0 : ∀ n, 0 ≤ᵐ[μ] wX n := fun n => Eventually.of_forall fun z => norm_nonneg _
  have hwT0 : ∀ n, 0 ≤ᵐ[μ] wT n := fun n => Eventually.of_forall fun z => norm_nonneg _
  have hcX : ∀ n, ε n * ∫ z, (wX n z) ^ γ ∂μ ≤ C := fun n => by
    refine le_trans ?_ (hu n)
    refine mul_le_mul_of_nonneg_left ?_ (hε n).le
    have h1 := hint_pow (hdx (u n))
    have h2 : Integrable (fun z => |dt (u n) z| ^ γ) μ := by
      simpa only [Real.norm_eq_abs] using hint_pow (hdt (u n))
    rw [integral_add h1 h2]
    have : 0 ≤ ∫ z, |dt (u n) z| ^ γ ∂μ :=
      integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
    simp only [hwX]
    linarith
  have hcT : ∀ n, ε n * ∫ z, (wT n z) ^ γ ∂μ ≤ C := fun n => by
    refine le_trans ?_ (hu n)
    refine mul_le_mul_of_nonneg_left ?_ (hε n).le
    have h1 := hint_pow (hdx (u n))
    have h2 : Integrable (fun z => |dt (u n) z| ^ γ) μ := by
      simpa only [Real.norm_eq_abs] using hint_pow (hdt (u n))
    rw [integral_add h1 h2]
    have : 0 ≤ ∫ z, ‖dx (u n) z‖ ^ γ ∂μ :=
      integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
    simp only [hwT, Real.norm_eq_abs]
    linarith
  set P : ℝ := ∫ z, (‖dx v z‖ ^ γ + ‖dt v z‖ ^ γ) ∂μ with hP
  have hlim : Tendsto (fun n => ε n * P + ε n * ∫ z, fX z * wX n z ∂μ +
      ε n * ∫ z, fT z * wT n z ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ε n * P) atTop (𝓝 0) := by simpa using hε0.mul_const P
    have h2 := tendsto_eps_mul_pairing hγ ε hε hε0 hfX0 hfXm hwX0 hwXm hcX
    have h3 := tendsto_eps_mul_pairing hγ ε hε hε0 hfT0 hfTm hwT0 hwTm hcT
    simpa using (h1.add h2).add h3
  refine squeeze_zero_norm (fun n => ?_) hlim
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hε n)]
  have hX := hint_pow (hdx v)
  have hT' := hint_pow (hdt v)
  have hpair : ∀ {f w : Q d → ℝ}, MemLp f (ENNReal.ofReal γ.conjExponent) μ →
      MemLp w (ENNReal.ofReal γ) μ → Integrable (fun z => f z * w z) μ := fun hf hw => by
    have := (Real.HolderConjugate.conjExponent hγ).symm.ennrealOfReal
    exact hf.integrable_mul hw
  have hIX := hpair hfXm (hwXm n)
  have hIT := hpair hfTm (hwTm n)
  set B : Q d → ℝ := fun z => (‖dx v z‖ ^ γ + ‖dt v z‖ ^ γ) + fX z * wX n z + fT z * wT n z
    with hB
  have hBint : Integrable B μ := (hX.add hT').add hIX |>.add hIT
  have hae : ∀ᵐ z ∂μ, |regularizer γ v (v - u n) z| ≤ B z := by
    filter_upwards [dx_sub v (u n), dt_sub v (u n)] with z h1 h2
    simp only [regularizer, h1, h2, hB, hfX, hfT, hwX, hwT, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have e1 := abs_vector_term_le hγ (dx v z) (dx (u n) z)
    have e2 := abs_scalar_term_le hγ (dt v z) (dt (u n) z)
    linarith
  have hI : |∫ z, regularizer γ v (v - u n) z ∂μ| ≤ ∫ z, B z ∂μ := by
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hBint hae
  have hBeq : (∫ z, B z ∂μ) = P + (∫ z, fX z * wX n z ∂μ) + ∫ z, fT z * wT n z ∂μ := by
    have i1 : Integrable (fun z => ‖dx v z‖ ^ γ + ‖dt v z‖ ^ γ) μ := hX.add hT'
    have i2 : Integrable (fun z => (‖dx v z‖ ^ γ + ‖dt v z‖ ^ γ) + fX z * wX n z) μ :=
      i1.add hIX
    simp only [hB, hP]
    rw [integral_add i2 hIT, integral_add i1 hIX]
  calc ε n * |∫ z, regularizer γ v (v - u n) z ∂μ| ≤ ε n * ∫ z, B z ∂μ :=
        mul_le_mul_of_nonneg_left hI (hε n).le
    _ = ε n * P + ε n * ∫ z, fX z * wX n z ∂μ + ε n * ∫ z, fT z * wT n z ∂μ := by
        rw [hBeq]; ring

end Main

end

end Papers.GomesUcer2026
