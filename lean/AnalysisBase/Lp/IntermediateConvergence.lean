/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Lyapunov

/-!
# Convergence in intermediate Lebesgue spaces

This module proves that strong `L^p` convergence combined with uniform `L^r` boundedness implies
strong `L^q` convergence for every intermediate exponent `p ≤ q < r` in `[1, ∞]`, on an arbitrary
measure space and for arbitrary Banach-space-valued (or `NormedAddCommGroup`-valued) functions.

## Main results

* `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le`: for `1 ≤ p ≤ q < r ≤ ∞` and
  `C ≠ ⊤`, if `eLpNorm (f n - g) p μ → 0` and `eLpNorm (f n - g) r μ ≤ C` for all `n`, then
  `eLpNorm (f n - g) q μ → 0`.
* `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le`: application form assuming a common
  finite `L^r` bound `eLpNorm (f n) r μ ≤ C` and `eLpNorm g r μ ≤ C`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Convergence in intermediate Lebesgue spaces (difference-bound form).** On any measure space
`(α, μ)`, for exponents `1 ≤ p ≤ q < r ≤ ∞` and a finite constant `C ≠ ⊤`, if `f n → g` in `L^p(μ)`
and `‖f n - g‖_{L^r(μ)} ≤ C` for every `n`, then `f n → g` in `L^q(μ)`. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {p q r C : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q < r) (hC : C ≠ ⊤)
    {f : ℕ → α → E} {g : α → E}
    (hconv : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0))
    (hbdd : ∀ n, eLpNorm (f n - g) r μ ≤ C) :
    Tendsto (fun n => eLpNorm (f n - g) q μ) atTop (𝓝 0) := by
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · exact hconv
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq_lt.le)).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le ((hp.trans hpq_lt.le).trans hqr.le)).ne'
  have hq_top : q ≠ ⊤ := hqr.ne_top
  have hp_top : p ≠ ⊤ := (hpq_lt.trans hqr).ne_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).mpr hpq_lt
  set ip : ℝ := p.toReal⁻¹
  set iq : ℝ := q.toReal⁻¹
  set ir : ℝ := r.toReal⁻¹
  have hiq_pos : 0 < iq := inv_pos.mpr hq_pos
  have hiq_lt_ip : iq < ip := inv_strictAnti₀ hp_pos hpq_real
  have hir_info : 0 ≤ ir ∧ ir < iq ∧ r⁻¹ = ENNReal.ofReal ir := by
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · simp [ir, hiq_pos]
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
      have hqr_real : q.toReal < r.toReal := (ENNReal.toReal_lt_toReal hq_top hr_top).mpr hqr
      refine ⟨(inv_pos.mpr hr_pos).le, inv_strictAnti₀ hq_pos hqr_real, ?_⟩
      rw [ENNReal.ofReal_inv_of_pos hr_pos, ENNReal.ofReal_toReal hr_top]
  obtain ⟨hir_nonneg, hir_lt_iq, hr_inv⟩ := hir_info
  have hip_ir : 0 < ip - ir := sub_pos.mpr (hir_lt_iq.trans hiq_lt_ip)
  have hip_iq : 0 < ip - iq := sub_pos.mpr hiq_lt_ip
  set θ : ℝ := (ip - iq) / (ip - ir)
  have hθ_pos : 0 < θ := div_pos hip_iq hip_ir
  have h1θ_eq : 1 - θ = (iq - ir) / (ip - ir) := by
    rw [one_sub_div hip_ir.ne']
    ring
  have h1θ_pos : 0 < 1 - θ := by
    rw [h1θ_eq]
    exact div_pos (sub_pos.mpr hir_lt_iq) hip_ir
  have hθ_le : θ ≤ 1 := by linarith
  have hp_inv : p⁻¹ = ENNReal.ofReal ip := by
    rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_toReal hp_top]
  have hq_inv : q⁻¹ = ENNReal.ofReal iq := by
    rw [ENNReal.ofReal_inv_of_pos hq_pos, ENNReal.ofReal_toReal hq_top]
  have hrel_real : iq = (1 - θ) * ip + θ * ir := by
    rw [h1θ_eq]
    dsimp only [θ]
    field_simp [hip_ir.ne']
    ring
  have hp_rel : q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * r⁻¹ := by
    rw [hq_inv, hp_inv, hr_inv, ← ENNReal.ofReal_mul h1θ_pos.le, ← ENNReal.ofReal_mul hθ_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg h1θ_pos.le (inv_pos.mpr hp_pos).le)
        (mul_nonneg hθ_pos.le hir_nonneg),
      ← hrel_real]
  have hbound (n : ℕ) :
      eLpNorm (f n - g) q μ ≤ eLpNorm (f n - g) p μ ^ (1 - θ) * C ^ θ := by
    have hmeas : AEStronglyMeasurable (f n - g) μ :=
      aestronglyMeasurable_of_eLpNorm_ne_top ((hbdd n).trans_lt hC.lt_top).ne
    refine (eLpNorm_lyapunov hp0 hr0 hθ_pos.le hθ_le hp_rel hmeas).trans ?_
    gcongr
    exact hbdd n
  have hrpow : Tendsto (fun n => eLpNorm (f n - g) p μ ^ (1 - θ)) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto (0 : ℝ≥0∞)).comp hconv
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos h1θ_pos] using h
  have hCθ_ne_top : C ^ θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hθ_pos.le hC
  have hmaj : Tendsto (fun n => eLpNorm (f n - g) p μ ^ (1 - θ) * C ^ θ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hrpow (Or.inr hCθ_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
    (fun _ => zero_le) hbound

/-- **Convergence in intermediate Lebesgue spaces.** On any measure space `(α, μ)`, for exponents
`1 ≤ p ≤ q < r ≤ ∞` and a finite constant `C ≠ ⊤`, if `f n → g` in `L^p(μ)` and both `f n` and `g`
satisfy `‖f n‖_{L^r(μ)} ≤ C` and `‖g‖_{L^r(μ)} ≤ C` for every `n`, then `f n → g` in `L^q(μ)`. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_of_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {p q r C : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q < r) (hC : C ≠ ⊤)
    {f : ℕ → α → E} {g : α → E}
    (hconv : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0))
    (hf : ∀ n, eLpNorm (f n) r μ ≤ C)
    (hg : eLpNorm g r μ ≤ C) :
    Tendsto (fun n => eLpNorm (f n - g) q μ) atTop (𝓝 0) := by
  have hr : 1 ≤ r := (hp.trans hpq).trans hqr.le
  refine tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le hp hpq hqr
    (ENNReal.add_ne_top.mpr ⟨hC, hC⟩) hconv fun n => ?_
  exact (eLpNorm_sub_le hr).trans (add_le_add (hf n) hg)

end AnalysisBase.Lp
