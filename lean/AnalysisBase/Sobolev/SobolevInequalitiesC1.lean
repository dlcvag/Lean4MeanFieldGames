/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Lyapunov
import AnalysisBase.Sobolev.BoxEndpointBounds

/-!
# The Gagliardo–Nirenberg–Sobolev inequality and its corollaries for $C^1$ functions

This module proves the Gagliardo–Nirenberg–Sobolev inequality and its classical corollaries for
compactly supported $C^1$ functions on `EuclideanSpace ℝ (Fin n)`:

* `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1` (`Gagliardo-Nirenberg-Sobolev-C1`):
  for $1 \le p < n$ and $p^* = np / (n - p)$, there is $C(n, p) > 0$ such that
  $\|u\|_{L^{p^*}(\mathbb{R}^n)} \le C \|Du\|_{L^p(\mathbb{R}^n)}$ for every compactly supported
  $C^1$ function $u : \mathbb{R}^n \to \mathbb{R}$ (Evans, §5.6.1, Theorem 1, p. 277; Brezis,
  Theorem 9.9, p. 278).
* `AnalysisBase.Sobolev.sobolev_bounded_support_c1` (`Sobolev-Bounded-Support-C1`):
  for a bounded open set $U \subset \mathbb{R}^n$, $1 \le p < n$, and $q \in [1, p^*]$, there is
  $C > 0$ such that $\|u\|_{L^q(U)} \le C \|Du\|_{L^p(U)}$ for every $C^1$ function $u$ with
  compact support in $U$ (Evans, §5.6.1, Theorem 3, p. 279).
* `AnalysisBase.Sobolev.sobolev_interpolated_c1` (`Sobolev-Interpolated-C1`):
  for $1 \le p < n$ and $q \in [p, p^*]$, there is $C > 0$ such that
  $\|u\|_{L^q(\mathbb{R}^n)} \le C (\|u\|_{L^p(\mathbb{R}^n)} + \|Du\|_{L^p(\mathbb{R}^n)})$ for
  every compactly supported $C^1$ function $u$ (Brezis, Corollary 9.10, p. 281).
* `AnalysisBase.Sobolev.poincare_bounded_support_c1` (`Poincare-Bounded-Support-C1`):
  for $n \ge 1$, a bounded open set $U \subset \mathbb{R}^n$, and $1 \le p \le \infty$, there is
  $C > 0$ such that $\|u\|_{L^p(U)} \le C \|Du\|_{L^p(U)}$ for every $C^1$ function $u$ with
  compact support in $U$ (Brezis, Corollary 9.19, p. 290).
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function Finset Module
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Sobolev

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Gagliardo–Nirenberg–Sobolev inequality on $\mathbb{R}^n$ -/

private lemma p_star_eq_coe {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpn : p < n) :
    let p₀ : ℝ≥0 := p.toNNReal
    let p' : ℝ≥0 := (n : ℝ≥0) * p₀ / ((n : ℝ≥0) - p₀)
    (n : ℝ≥0∞) * p / ((n : ℝ≥0∞) - p) = (p' : ℝ≥0∞) ∧
      ((p' : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - (n : ℝ)⁻¹) ∧
      1 ≤ p₀ ∧ p₀ < n ∧ 0 < n := by
  have hp_top : p ≠ ⊤ := hpn.ne_top
  set p₀ : ℝ≥0 := p.toNNReal
  have hp₀_coe : (p₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hp₀_one : 1 ≤ p₀ := by exact_mod_cast hp₀_coe ▸ hp
  have hp₀_lt : p₀ < (n : ℝ≥0) := by
    rw [← ENNReal.coe_lt_coe, hp₀_coe, ENNReal.coe_natCast]
    exact hpn
  have hp₀_lt_nat : (p₀ : ℝ) < (n : ℝ) := by exact_mod_cast hp₀_lt
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) :=
      (zero_lt_one.trans_le (by exact_mod_cast hp₀_one)).trans hp₀_lt_nat
    exact_mod_cast this
  set p' : ℝ≥0 := (n : ℝ≥0) * p₀ / ((n : ℝ≥0) - p₀)
  have hsub_pos : (0 : ℝ≥0) < (n : ℝ≥0) - p₀ := tsub_pos_of_lt hp₀_lt
  have hp'_coe : (n : ℝ≥0∞) * p / ((n : ℝ≥0∞) - p) = (p' : ℝ≥0∞) := by
    rw [← hp₀_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_sub,
      ← ENNReal.coe_div hsub_pos.ne']
  have hp'_inv : (p' : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hp₀_one)
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hsub_real : ((n : ℝ≥0) - p₀ : ℝ≥0) = (n : ℝ) - (p₀ : ℝ) := NNReal.coe_sub hp₀_lt.le
    change (((n : ℝ≥0) * p₀ / ((n : ℝ≥0) - p₀) : ℝ≥0) : ℝ)⁻¹ = _
    rw [NNReal.coe_div, NNReal.coe_mul, hsub_real, NNReal.coe_natCast]
    field_simp
  exact ⟨hp'_coe, hp'_inv, hp₀_one, hp₀_lt, hn_pos⟩

/-- **Gagliardo–Nirenberg–Sobolev inequality for $C^1$ functions** (Evans, §5.6.1, Theorem 1,
p. 277; Brezis, Theorem 9.9, p. 278). For $1 \le p < n$ and $p^* = np / (n - p)$, there exists a
constant $C > 0$, depending only on $n$ and $p$, such that every compactly supported $C^1$
function $u : \mathbb{R}^n \to \mathbb{R}$ satisfies
$\|u\|_{L^{p^*}(\mathbb{R}^n)} \le C \|Du\|_{L^p(\mathbb{R}^n)}$. -/
theorem gagliardo_nirenberg_sobolev_c1 {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpn : p < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 u → HasCompactSupport u →
        eLpNorm u (n * p / (n - p)) volume ≤
          ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p volume := by
  obtain ⟨hp'_coe, hp'_inv, hp₀_one, _, hn_pos⟩ := p_star_eq_coe hp hpn
  set p₀ : ℝ≥0 := p.toNNReal
  set p' : ℝ≥0 := (n : ℝ≥0) * p₀ / ((n : ℝ≥0) - p₀)
  have hp₀_coe : (p₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hpn.ne_top
  let C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (E n)) p₀
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun {u} hu hu_supp => ?_⟩
  have hfin : finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hn_fin : 0 < finrank ℝ (E n) := hfin.symm ▸ hn_pos
  have hp'_fin : (p' : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - (finrank ℝ (E n) : ℝ)⁻¹ := by
    simpa [hfin] using hp'_inv
  have h_gns :=
    eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure (E n)) hu hu_supp hp₀_one hn_fin hp'_fin
  rw [hp'_coe, ← hp₀_coe]
  refine h_gns.trans ?_
  gcongr
  rw [ENNReal.ofReal_add (by positivity) zero_le_one]
  simp only [ENNReal.ofReal_coe_nnreal]
  exact le_self_add

/-! ### Section 2: Bounded-support Sobolev embedding for $q \in [1, p^*]$ -/

private lemma eLpNorm_restrict_eq_of_tsupport_subset {n : ℕ} {U : Set (E n)} {r₁ r₂ : ℝ≥0∞}
    {u : E n → ℝ} (hu : ContDiff ℝ 1 u) (huU : tsupport u ⊆ U) :
    eLpNorm u r₁ (volume.restrict U) = eLpNorm u r₁ volume ∧
      eLpNorm (fderiv ℝ u) r₂ (volume.restrict U) = eLpNorm (fderiv ℝ u) r₂ volume := by
  have hsupp_u : support u ⊆ U := (subset_tsupport u).trans huU
  have hsupp_du : support (fderiv ℝ u) ⊆ U := by
    intro x hx
    rw [mem_support] at hx
    by_contra hxU
    have hx_tsupp : x ∉ tsupport u := fun h => hxU (huU h)
    exact hx (fderiv_of_notMem_tsupport ℝ hx_tsupp)
  exact ⟨eLpNorm_restrict_eq_of_support_subset hu.continuous.aestronglyMeasurable hsupp_u,
    eLpNorm_restrict_eq_of_support_subset
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable hsupp_du⟩

/-- **Sobolev inequality on a bounded open set for $C^1$ functions with compact support**
(Evans, §5.6.1, Theorem 3, p. 279). For a bounded open set $U \subset \mathbb{R}^n$, $1 \le p < n$,
and $q \in [1, p^*]$ where $p^* = np / (n - p)$, there exists a constant $C > 0$, depending on
$n, p, q$ and the measure of $U$, such that every $C^1$ function $u : \mathbb{R}^n \to \mathbb{R}$
with compact support contained in $U$ satisfies $\|u\|_{L^q(U)} \le C \|Du\|_{L^p(U)}$. -/
theorem sobolev_bounded_support_c1 {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpn : p < n)
    (hq : 1 ≤ q) (hq_le : q ≤ n * p / (n - p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
        eLpNorm u q (volume.restrict U) ≤
          ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (volume.restrict U) := by
  let _ := hU_open
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := gagliardo_nirenberg_sobolev_c1 (n := n) hp hpn
  set p_star : ℝ≥0∞ := n * p / (n - p)
  have hU_lt_top : volume U < ⊤ := hU_bdd.measure_lt_top
  set m : ℝ := (volume U).toReal ^ (1 / q.toReal - 1 / p_star.toReal)
  have hm_nonneg : 0 ≤ m := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨C₀ * m + 1, by positivity, fun {u} hu hu_supp huU => ?_⟩
  obtain ⟨hu_eq, hdu_eq⟩ :=
    eLpNorm_restrict_eq_of_tsupport_subset (r₁ := p_star) (r₂ := p) hu huU
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have h_holder : eLpNorm u q (volume.restrict U) ≤
      eLpNorm u p_star (volume.restrict U) *
        (volume.restrict U univ) ^ (1 / q.toReal - 1 / p_star.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq_le hu.continuous.aestronglyMeasurable
  have h_meas_univ : volume.restrict U univ = volume U := Measure.restrict_apply_univ U
  have h_exp_nonneg : 0 ≤ 1 / q.toReal - 1 / p_star.toReal := by
    obtain ⟨hp'_coe, _, _, _, _⟩ := p_star_eq_coe hp hpn
    have hp_star_ne_top : p_star ≠ ⊤ := by
      change (n : ℝ≥0∞) * p / ((n : ℝ≥0∞) - p) ≠ ⊤
      rw [hp'_coe]
      exact ENNReal.coe_ne_top
    have hq_ne_top : q ≠ ⊤ := (hq_le.trans_lt hp_star_ne_top.lt_top).ne
    have hq_toReal_pos : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_ne_top
    have hq_le_real : q.toReal ≤ p_star.toReal :=
      (ENNReal.toReal_le_toReal hq_ne_top hp_star_ne_top).mpr hq_le
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hq_toReal_pos hq_le_real
  have h_rpow : (volume U) ^ (1 / q.toReal - 1 / p_star.toReal) ≤ ENNReal.ofReal m := by
    dsimp [m]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h_exp_nonneg,
      ENNReal.ofReal_toReal hU_lt_top.ne]
  calc eLpNorm u q (volume.restrict U)
      ≤ eLpNorm u p_star (volume.restrict U) * ENNReal.ofReal m := by
        rw [h_meas_univ] at h_holder
        exact h_holder.trans (by gcongr)
    _ = eLpNorm u p_star volume * ENNReal.ofReal m := by rw [hu_eq]
    _ ≤ (ENNReal.ofReal C₀ * eLpNorm (fderiv ℝ u) p volume) * ENNReal.ofReal m := by
        gcongr
        exact hC₀ hu hu_supp
    _ = (ENNReal.ofReal C₀ * ENNReal.ofReal m) * eLpNorm (fderiv ℝ u) p (volume.restrict U) := by
        rw [← hdu_eq, mul_right_comm]
    _ ≤ ENNReal.ofReal (C₀ * m + 1) * eLpNorm (fderiv ℝ u) p (volume.restrict U) := by
        gcongr
        rw [← ENNReal.ofReal_mul hC₀_pos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Section 3: Interpolated Sobolev inequality on $\mathbb{R}^n$ for $q \in [p, p^*]$ -/

/-- **Interpolated Sobolev embedding for $C^1$ functions** (Brezis, Corollary 9.10, p. 281).
For $1 \le p < n$ and $q \in [p, p^*]$ where $p^* = np / (n - p)$, there exists a constant
$C > 0$, depending only on $n, p$ and $q$, such that every compactly supported $C^1$ function
$u : \mathbb{R}^n \to \mathbb{R}$ satisfies
$\|u\|_{L^q(\mathbb{R}^n)} \le C (\|u\|_{L^p(\mathbb{R}^n)} + \|Du\|_{L^p(\mathbb{R}^n)})$. -/
theorem sobolev_interpolated_c1 {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpn : p < n)
    (hpq : p ≤ q) (hq_le : q ≤ n * p / (n - p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 u → HasCompactSupport u →
        eLpNorm u q volume ≤
          ENNReal.ofReal C * (eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := gagliardo_nirenberg_sobolev_c1 (n := n) hp hpn
  set p_star : ℝ≥0∞ := n * p / (n - p)
  obtain ⟨hp'_coe, hp'_inv, hp₀_one, hp₀_lt, hn_pos⟩ := p_star_eq_coe hp hpn
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_ne_top : p ≠ ⊤ := hpn.ne_top
  have hp_star_ne_zero : p_star ≠ 0 := by
    change (n : ℝ≥0∞) * p / ((n : ℝ≥0∞) - p) ≠ 0
    rw [hp'_coe, ENNReal.coe_ne_zero]
    have hsub_pos : (0 : ℝ≥0) < (n : ℝ≥0) - p.toNNReal := tsub_pos_of_lt hp₀_lt
    have hn_nnreal : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast hn_pos
    have hp₀_pos : (0 : ℝ≥0) < p.toNNReal := zero_lt_one.trans_le hp₀_one
    exact div_ne_zero (mul_ne_zero hn_nnreal.ne' hp₀_pos.ne') hsub_pos.ne'
  have hp_star_ne_top : p_star ≠ ⊤ := by
    change (n : ℝ≥0∞) * p / ((n : ℝ≥0∞) - p) ≠ ⊤
    rw [hp'_coe]
    exact ENNReal.coe_ne_top
  have hq_ne_zero : q ≠ 0 := ((zero_lt_one.trans_le hp).trans_le hpq).ne'
  have hq_ne_top : q ≠ ⊤ := (hq_le.trans_lt hp_star_ne_top.lt_top).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_ne_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne_zero hq_ne_top
  have hpstar_pos : 0 < p_star.toReal := ENNReal.toReal_pos hp_star_ne_zero hp_star_ne_top
  have hp_lt_pstar : p.toReal < p_star.toReal := by
    rw [← inv_lt_inv₀ hpstar_pos hp_pos]
    have hpstar_real :
        p_star.toReal = (((n : ℝ≥0) * p.toNNReal / ((n : ℝ≥0) - p.toNNReal) : ℝ≥0) : ℝ) := by
      change ((n : ℝ≥0∞) * p / ((n : ℝ≥0∞) - p)).toReal = _
      rw [hp'_coe, ENNReal.coe_toReal]
    have hp_real : p.toReal = (p.toNNReal : ℝ) := rfl
    rw [hpstar_real, hp_real, hp'_inv]
    have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    linarith [inv_pos.mpr hn_real]
  have h_inv_lt : p_star.toReal⁻¹ < p.toReal⁻¹ := (inv_lt_inv₀ hpstar_pos hp_pos).mpr hp_lt_pstar
  have h_inv_q_le : q.toReal⁻¹ ≤ p.toReal⁻¹ :=
    inv_anti₀ hp_pos ((ENNReal.toReal_le_toReal hp_ne_top hq_ne_top).mpr hpq)
  have h_inv_pstar_le : p_star.toReal⁻¹ ≤ q.toReal⁻¹ :=
    inv_anti₀ hq_pos ((ENNReal.toReal_le_toReal hq_ne_top hp_star_ne_top).mpr hq_le)
  let θ : ℝ := (p.toReal⁻¹ - q.toReal⁻¹) / (p.toReal⁻¹ - p_star.toReal⁻¹)
  have hθ_nonneg : 0 ≤ θ :=
    div_nonneg (sub_nonneg.mpr h_inv_q_le) (sub_nonneg.mpr h_inv_lt.le)
  have hθ_le_one : θ ≤ 1 := by
    rw [div_le_one (sub_pos.mpr h_inv_lt)]
    linarith
  have hp_rel : q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * p_star⁻¹ := by
    have h_alg : q.toReal⁻¹ = (1 - θ) * p.toReal⁻¹ + θ * p_star.toReal⁻¹ := by
      have h_denom : p.toReal⁻¹ - p_star.toReal⁻¹ ≠ 0 := (sub_pos.mpr h_inv_lt).ne'
      dsimp [θ]
      field_simp [h_denom]
      ring
    have hq_inv : q⁻¹ = ENNReal.ofReal (q.toReal⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hq_pos, ENNReal.ofReal_toReal hq_ne_top]
    have hp_inv : p⁻¹ = ENNReal.ofReal (p.toReal⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_toReal hp_ne_top]
    have hpstar_inv : p_star⁻¹ = ENNReal.ofReal (p_star.toReal⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hpstar_pos, ENNReal.ofReal_toReal hp_star_ne_top]
    rw [hq_inv, hp_inv, hpstar_inv, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ_le_one),
      ← ENNReal.ofReal_mul hθ_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ_le_one) (by positivity))
        (mul_nonneg hθ_nonneg (by positivity)),
      h_alg]
  refine ⟨C₀ + 1, by positivity, fun {u} hu hu_supp => ?_⟩
  have h_lyap := AnalysisBase.Lp.eLpNorm_lyapunov (μ := volume) hp_ne_zero hp_star_ne_zero
    hθ_nonneg hθ_le_one hp_rel hu.continuous.aestronglyMeasurable
  let A := eLpNorm u p volume
  let B := eLpNorm u p_star volume
  have h_ab : A ^ (1 - θ) * B ^ θ ≤ A + B := by
    calc A ^ (1 - θ) * B ^ θ
        ≤ (A + B) ^ (1 - θ) * (A + B) ^ θ :=
          mul_le_mul' (ENNReal.rpow_le_rpow le_self_add (sub_nonneg.mpr hθ_le_one))
            (ENNReal.rpow_le_rpow le_add_self hθ_nonneg)
      _ = (A + B) ^ (1 - θ + θ) :=
          (ENNReal.rpow_add_of_nonneg (1 - θ) θ (sub_nonneg.mpr hθ_le_one) hθ_nonneg).symm
      _ = A + B := by simp
  have h1 : eLpNorm u p volume ≤ ENNReal.ofReal (C₀ + 1) * eLpNorm u p volume := by
    conv_lhs => rw [← one_mul (eLpNorm u p volume), ← ENNReal.ofReal_one]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  have h2 : ENNReal.ofReal C₀ * eLpNorm (fderiv ℝ u) p volume ≤
      ENNReal.ofReal (C₀ + 1) * eLpNorm (fderiv ℝ u) p volume :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  calc eLpNorm u q volume
      ≤ A + B := h_lyap.trans h_ab
    _ ≤ eLpNorm u p volume + ENNReal.ofReal C₀ * eLpNorm (fderiv ℝ u) p volume :=
        add_le_add le_rfl (hC₀ hu hu_supp)
    _ ≤ ENNReal.ofReal (C₀ + 1) * eLpNorm u p volume +
          ENNReal.ofReal (C₀ + 1) * eLpNorm (fderiv ℝ u) p volume :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (C₀ + 1) * (eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume) := by
        rw [mul_add]

/-! ### Section 4: Poincaré inequality on a bounded open set for $1 \le p \le \infty$ -/

private lemma hasDerivAt_toLp_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => WithLp.toLp 2 (update x i s)) (EuclideanSpace.single i 1) t := by
  let e : (Fin n → ℝ) ≃L[ℝ] E n := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)

private lemma enorm_deriv_toLp_update_le {n : ℕ} {u : E n → ℝ} (hu : ContDiff ℝ 1 u)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ‖deriv (fun s : ℝ => u (WithLp.toLp 2 (update x i s))) t‖ₑ ≤
      ‖fderiv ℝ u (WithLp.toLp 2 (update x i t))‖ₑ := by
  have hd : HasDerivAt (fun s : ℝ => u (WithLp.toLp 2 (update x i s)))
      (fderiv ℝ u (WithLp.toLp 2 (update x i t)) (EuclideanSpace.single i 1)) t :=
    ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_toLp_update x i t)
  have h_enorm_one : ‖(EuclideanSpace.single i (1 : ℝ) : E n)‖ₑ = 1 := by
    rw [← ofReal_norm, (EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℝ)).1 i,
      ENNReal.ofReal_one]
  rw [hd.deriv]
  calc ‖fderiv ℝ u (WithLp.toLp 2 (update x i t)) (EuclideanSpace.single i 1)‖ₑ
      ≤ ‖fderiv ℝ u (WithLp.toLp 2 (update x i t))‖ₑ *
          ‖(EuclideanSpace.single i (1 : ℝ) : E n)‖ₑ :=
        ContinuousLinearMap.le_opENorm _ _
    _ = ‖fderiv ℝ u (WithLp.toLp 2 (update x i t))‖ₑ := by
        rw [h_enorm_one, mul_one]

private lemma slice_lintegral_rpow_le {a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {g G : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hG_cont : Continuous G)
    (h_supp_g : ∀ s, s ∉ Icc a b → g s = 0)
    (h_supp_G : ∀ s, s ∉ Icc a b → G s = 0)
    (h_deriv : ∀ s, ‖deriv g s‖ₑ ≤ ‖G s‖ₑ) :
    (∫⁻ t, ‖g t‖ₑ ^ p.toReal) ≤
      ENNReal.ofReal (b - a) ^ p.toReal * ∫⁻ t, ‖G t‖ₑ ^ p.toReal := by
  let _ := hab
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q : ℝ := p.toReal
  have hq_one : 1 ≤ q := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_one
  have hsupp_G_sub : support G ⊆ Icc a b := fun s hs => by
    by_contra hsI
    exact hs (h_supp_G s hsI)
  have h_pt : ∀ t, ‖g t‖ₑ ≤ eLpNorm G 1 (volume.restrict (Icc a b)) := fun t => by
    calc ‖g t‖ₑ
        ≤ ∫⁻ s in Iic t, ‖deriv g s‖ₑ := by
          exact (le_of_eq (by simp)).trans
            (HasCompactSupport.enorm_le_lintegral_Ici_deriv hg hg_supp t)
      _ ≤ ∫⁻ s, ‖deriv g s‖ₑ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ ∫⁻ s, ‖G s‖ₑ := lintegral_mono h_deriv
      _ = eLpNorm G 1 volume :=
          (eLpNorm_one_eq_lintegral_enorm hG_cont.aestronglyMeasurable).symm
      _ = eLpNorm G 1 (volume.restrict (Icc a b)) :=
          (eLpNorm_restrict_eq_of_support_subset hG_cont.aestronglyMeasurable hsupp_G_sub).symm
  have h_holder : eLpNorm G 1 (volume.restrict (Icc a b)) ≤
      eLpNorm G p (volume.restrict (Icc a b)) *
        (volume (Icc a b)) ^ (1 - 1 / q) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      (μ := volume.restrict (Icc a b)) hG_cont.aestronglyMeasurable
    simpa [q, Measure.restrict_apply_univ] using h1
  have h_G_rest : eLpNorm G p (volume.restrict (Icc a b)) = eLpNorm G p volume :=
    eLpNorm_restrict_eq_of_support_subset hG_cont.aestronglyMeasurable hsupp_G_sub
  set M : ℝ≥0∞ := eLpNorm G p volume * (volume (Icc a b)) ^ (1 - 1 / q)
  have h_holder_M : eLpNorm G 1 (volume.restrict (Icc a b)) ≤ M := by
    dsimp [M]
    rw [← h_G_rest]
    exact h_holder
  have h_pt_M : ∀ t, ‖g t‖ₑ ≤ M := fun t => (h_pt t).trans h_holder_M
  have h_ind : ∀ t, ‖g t‖ₑ ^ q ≤ (Icc a b).indicator (fun _ => M ^ q) t := fun t => by
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
      exact ENNReal.rpow_le_rpow (h_pt_M t) hq_pos.le
    · rw [indicator_of_notMem ht, h_supp_g t ht, enorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
  have h_vol : volume (Icc a b) = ENNReal.ofReal (b - a) := Real.volume_Icc
  have h_eLp_pow : eLpNorm G p volume ^ q = ∫⁻ t, ‖G t‖ₑ ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top hG_cont.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
  calc ∫⁻ t, ‖g t‖ₑ ^ q
      ≤ ∫⁻ t, (Icc a b).indicator (fun _ => M ^ q) t := lintegral_mono h_ind
    _ = M ^ q * volume (Icc a b) := lintegral_indicator_const measurableSet_Icc (M ^ q)
    _ = (eLpNorm G p volume ^ q * ((volume (Icc a b)) ^ (1 - 1 / q)) ^ q) *
          volume (Icc a b) := by
        dsimp [M]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
    _ = eLpNorm G p volume ^ q *
          ((volume (Icc a b)) ^ ((1 - 1 / q) * q) * (volume (Icc a b)) ^ (1 : ℝ)) := by
        rw [← ENNReal.rpow_mul, ENNReal.rpow_one, mul_assoc]
    _ = eLpNorm G p volume ^ q * (volume (Icc a b)) ^ q := by
        congr 1
        have h_sub_nonneg : 0 ≤ (1 - 1 / q) * q :=
          mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hq_one hq_pos.le)) hq_pos.le
        rw [← ENNReal.rpow_add_of_nonneg _ _ h_sub_nonneg zero_le_one]
        congr 1
        field_simp [hq_pos.ne']
        ring
    _ = ENNReal.ofReal (b - a) ^ q * ∫⁻ t, ‖G t‖ₑ ^ q := by
        rw [h_eLp_pow, h_vol, mul_comm]

/-- The endpoint case $p = \infty$ of the Poincaré inequality: if $u$ is $C^1$ and vanishes
outside the slab where the `i₀`-th coordinate lies in `[a, b]`, with `b - a = 2 D`, then
$\|u\|_{L^\infty} \le (2 D + 1) \|Du\|_{L^\infty}$. The proof applies the mean value
theorem along the `i₀`-th axis, from a point of the support to a point outside the slab. -/
private lemma eLpNorm_top_le_of_out {n : ℕ} {u : E n → ℝ} (hu : ContDiff ℝ 1 u) {D : ℝ}
    (hD : 0 ≤ D) {a b : ℝ} (i₀ : Fin n) (hba : b - a = 2 * D)
    (h_out : ∀ y : E n, y i₀ ∉ Icc a b → y ∉ tsupport u) :
    eLpNorm u ⊤ (volume : Measure (E n)) ≤
      ENNReal.ofReal (2 * D + 1) * eLpNorm (fderiv ℝ u) ⊤ (volume : Measure (E n)) := by
  by_cases hM : eLpNorm (fderiv ℝ u) ⊤ (volume : Measure (E n)) = ⊤
  · rw [hM, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hdu_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hbound : ∀ z, ‖fderiv ℝ u z‖ ≤ (eLpNorm (fderiv ℝ u) ⊤ (volume : Measure (E n))).toReal :=
    fun z => by
    have h := BoxEndpoint.enorm_le_eLpNorm_top_restrict (μ := (volume : Measure (E n)))
      (s := Set.univ) hdu_cont.continuousOn (Set.mem_univ z) (by simp)
    rw [Measure.restrict_univ] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hM).mp (by rwa [ofReal_norm])
  set M : ℝ := (eLpNorm (fderiv ℝ u) ⊤ (volume : Measure (E n))).toReal with hM_def
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hpt : ∀ x, ‖u x‖ ≤ M * (2 * D + 1) := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have hx_I : x i₀ ∈ Icc a b := by
        by_contra h
        exact h_out x h hx
      set y : E n := x + (b + 1 - x i₀) • EuclideanSpace.single i₀ (1 : ℝ) with hy
      have hy_i : y i₀ = b + 1 := by simp [hy]
      have hy0 : u y = 0 :=
        image_eq_zero_of_notMem_tsupport
          (h_out y (by rw [hy_i]; intro h; linarith [h.2]))
      have hyx : y - x = (b + 1 - x i₀) • EuclideanSpace.single i₀ (1 : ℝ) := by
        simp [hy]
      have hdist : ‖y - x‖ ≤ 2 * D + 1 := by
        rw [hyx, norm_smul,
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i₀, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [hx_I.2])]
        linarith [hx_I.1]
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u) (s := Set.univ)
        (C := M) (fun z _ => hu.differentiable one_ne_zero z) (fun z _ => hbound z)
        convex_univ (Set.mem_univ x) (Set.mem_univ y)
      rw [hy0, zero_sub, norm_neg] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hM_nonneg)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact mul_nonneg hM_nonneg (by positivity)
  rw [eLpNorm_exponent_top hu.continuous.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖u x‖ ≤ ENNReal.ofReal (M * (2 * D + 1)) := ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (2 * D + 1) * eLpNorm (fderiv ℝ u) ⊤ (volume : Measure (E n)) := by
        rw [mul_comm M, ENNReal.ofReal_mul (by positivity), hM_def,
          ENNReal.ofReal_toReal hM]

/-- **Poincaré's inequality on a bounded open set for $C^1$ functions with compact support**
(Brezis, Corollary 9.19, p. 290; Evans, §5.6.1, p. 280). For $n \ge 1$, a bounded open set
$U \subset \mathbb{R}^n$, and $1 \le p \le \infty$, there exists a constant $C > 0$, depending on
$n, p$ and the diameter of $U$, such that every $C^1$ function $u : \mathbb{R}^n \to \mathbb{R}$
with compact support contained in $U$ satisfies $\|u\|_{L^p(U)} \le C \|Du\|_{L^p(U)}$. -/
theorem poincare_bounded_support_c1 {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
        eLpNorm u p (volume.restrict U) ≤
          ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (volume.restrict U) := by
  let _ := hU_open
  set D : ℝ := Metric.diam U
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  refine ⟨2 * D + 1, by positivity, fun {u} hu hu_supp huU => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [Measure.restrict_empty]
  obtain ⟨hu_eq, hdu_eq⟩ := eLpNorm_restrict_eq_of_tsupport_subset (r₁ := p) (r₂ := p) hu huU
  rw [hu_eq, hdu_eq]
  let i₀ : Fin n := ⟨0, hn⟩
  let a : ℝ := x₀ i₀ - D
  let b : ℝ := x₀ i₀ + D
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = 2 * D := by dsimp [a, b]; ring
  have h_out : ∀ y : E n, y i₀ ∉ Icc a b → y ∉ tsupport u := by
    intro y hyI hy_tsupp
    have hyU : y ∈ U := huU hy_tsupp
    have hdist : dist y x₀ ≤ D := Metric.dist_le_diam_of_mem hU_bdd hyU hx₀
    have hcoord : |y i₀ - x₀ i₀| ≤ D := by
      have h1 : ‖(y - x₀) i₀‖ ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) i₀
      simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hdist
    rw [abs_sub_le_iff] at hcoord
    exact hyI ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact eLpNorm_top_le_of_out hu hD_nonneg i₀ hba h_out
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q : ℝ := p.toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos hp_zero hp_top
  let e : (Fin n → ℝ) ≃L[ℝ] E n := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have he_cont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → E n) := e.continuous
  have he_mp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → E n) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  let f₁ : (Fin n → ℝ) → ℝ≥0∞ := fun x => ‖u (WithLp.toLp 2 x)‖ₑ ^ q
  let f₂ : (Fin n → ℝ) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (2 * D) ^ q * ‖fderiv ℝ u (WithLp.toLp 2 x)‖ₑ ^ q
  have hf₁_meas : Measurable f₁ :=
    (hu.continuous.comp he_cont).measurable.enorm.pow_const q
  have hf₂_meas : Measurable f₂ :=
    (((hu.continuous_fderiv one_ne_zero).comp he_cont).measurable.enorm.pow_const q).const_mul _
  have h_marg :
      lmarginal (fun _ => volume) {i₀} f₁ ≤ lmarginal (fun _ => volume) {i₀} f₂ := by
    intro x
    rw [lmarginal_singleton, lmarginal_singleton]
    dsimp [f₁, f₂]
    have h_upd_cont : Continuous (update x i₀) := (contDiff_update (𝕜 := ℝ) 1 x i₀).continuous
    have h_meas_slice :
        Measurable (fun xᵢ : ℝ => ‖fderiv ℝ u (WithLp.toLp 2 (update x i₀ xᵢ))‖ₑ ^ q) :=
      ((hu.continuous_fderiv one_ne_zero).comp
        (he_cont.comp h_upd_cont)).measurable.enorm.pow_const q
    rw [lintegral_const_mul _ h_meas_slice]
    let g : ℝ → ℝ := fun s => u (WithLp.toLp 2 (update x i₀ s))
    let G : ℝ → ℝ := fun s => ‖fderiv ℝ u (WithLp.toLp 2 (update x i₀ s))‖
    have hg_cd : ContDiff ℝ 1 g := hu.comp (e.contDiff.comp (contDiff_update 1 x i₀))
    have hg_supp : HasCompactSupport g :=
      (hu_supp.comp_homeomorph e.toHomeomorph).comp_isClosedEmbedding
        (isClosedEmbedding_update x i₀)
    have hG_cont : Continuous G :=
      ((hu.continuous_fderiv one_ne_zero).comp (he_cont.comp h_upd_cont)).norm
    have h_supp_g : ∀ s, s ∉ Icc a b → g s = 0 := fun s hs => by
      dsimp [g]
      exact image_eq_zero_of_notMem_tsupport
        (h_out (WithLp.toLp 2 (update x i₀ s)) (by simpa using hs))
    have h_supp_G : ∀ s, s ∉ Icc a b → G s = 0 := fun s hs => by
      dsimp [G]
      rw [fderiv_of_notMem_tsupport ℝ (h_out (WithLp.toLp 2 (update x i₀ s)) (by simpa using hs)),
        norm_zero]
    have h_deriv : ∀ s, ‖deriv g s‖ₑ ≤ ‖G s‖ₑ := fun s => by
      simpa [G, enorm_norm] using enorm_deriv_toLp_update_le hu x i₀ s
    have h_slice := slice_lintegral_rpow_le hab hp hp_top hg_cd hg_supp hG_cont
      h_supp_g h_supp_G h_deriv
    rw [hba] at h_slice
    simpa [g, G, q, enorm_norm] using h_slice
  have h_lint : (∫⁻ x : Fin n → ℝ, f₁ x) ≤ ∫⁻ x : Fin n → ℝ, f₂ x :=
    lintegral_le_of_lmarginal_le {i₀} hf₁_meas hf₂_meas h_marg
  have h_eLp_u : eLpNorm u p volume = (∫⁻ x : Fin n → ℝ, f₁ x) ^ (1 / q) := by
    rw [← eLpNorm_comp_measurePreserving hu.continuous.aestronglyMeasurable he_mp,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top
        (hu.continuous.comp he_cont).aestronglyMeasurable]
    rfl
  have h_eLp_du :
      ENNReal.ofReal (2 * D) * eLpNorm (fderiv ℝ u) p volume =
        (∫⁻ x : Fin n → ℝ, f₂ x) ^ (1 / q) := by
    have h_meas_du : Measurable (fun x : Fin n → ℝ => ‖fderiv ℝ u (WithLp.toLp 2 x)‖ₑ ^ q) :=
      ((hu.continuous_fderiv one_ne_zero).comp he_cont).measurable.enorm.pow_const q
    dsimp [f₂]
    rw [lintegral_const_mul _ h_meas_du, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
      ← eLpNorm_comp_measurePreserving
        (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable he_mp,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top
        ((hu.continuous_fderiv one_ne_zero).comp he_cont).aestronglyMeasurable]
    rfl
  calc eLpNorm u p volume
      = (∫⁻ x : Fin n → ℝ, f₁ x) ^ (1 / q) := h_eLp_u
    _ ≤ (∫⁻ x : Fin n → ℝ, f₂ x) ^ (1 / q) := ENNReal.rpow_le_rpow h_lint (by positivity)
    _ = ENNReal.ofReal (2 * D) * eLpNorm (fderiv ℝ u) p volume := h_eLp_du.symm
    _ ≤ ENNReal.ofReal (2 * D + 1) * eLpNorm (fderiv ℝ u) p volume :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

end

end AnalysisBase.Sobolev
