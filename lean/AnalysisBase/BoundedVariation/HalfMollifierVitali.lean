/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Vitali's theorem for a weight (`main.tex` 2535-2540)

"To lift this `𝐦`-a.e. convergence to convergence in `L¹(Q, m)`, we show that the sequence is
bounded in `L^q(Q, m)`, `q > 1`. [...] the Vitali convergence theorem upgrades the `𝐦`-a.e.
convergence to convergence in `L¹(Q, m)`." Here:

* `integrable_mul_of_lq`: `m I` is integrable if `∫ m |I|^q` is finite;
* `tendsto_lintegral_weighted_of_lq`: if `f_n → f` a.e., with `∫ m |f_n|^q ≤ K` uniformly, then
  `∫ m |f_n - f| → 0`. The proof is direct: Fatou for `f ∈ L^q(m)`, truncation at height `M`,
  dominated convergence for the truncated part and the `L^q` bound for the tail (no use of
  `UnifIntegrable`).

All the integrals are in `ℝ≥0∞`, so that no integrability assumption is needed.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem abs_le_one_add_rpow {q : ℝ} (hq : 1 < q) (x : ℝ) : |x| ≤ 1 + |x| ^ q := by
  by_cases h : |x| ≤ 1
  · have : 0 ≤ |x| ^ q := Real.rpow_nonneg (abs_nonneg _) _
    linarith
  · have h := not_le.1 h
    have := Real.self_le_rpow_of_one_le h.le hq.le
    linarith

/-- If `∫ m |I|^q < ∞` for some `q > 1`, then `m I` is integrable. -/
theorem integrable_mul_of_lq {m I : X → ℝ} (hm : Integrable m μ) (hm0 : ∀ᵐ x ∂μ, 0 ≤ m x)
    (hI : AEStronglyMeasurable I μ) {q : ℝ} (hq : 1 < q) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (|I x| ^ q) ∂μ ≤ K) :
    Integrable (fun x => m x * I x) μ := by
  refine ⟨hm.aestronglyMeasurable.mul hI, ?_⟩
  rw [HasFiniteIntegral]
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (m x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hm.aestronglyMeasurable.aemeasurable
  have h1 : ∫⁻ x, ‖m x * I x‖ₑ ∂μ ≤ ∫⁻ x, ENNReal.ofReal (m x) ∂μ +
      ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (|I x| ^ q) ∂μ := by
    rw [← lintegral_add_left' hmeas]
    refine lintegral_mono_ae ?_
    filter_upwards [hm0] with x hx
    have e : ‖m x * I x‖ₑ = ENNReal.ofReal (m x) * ENNReal.ofReal |I x| := by
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hx, ENNReal.ofReal_mul hx]
    rw [e]
    have h2 : ENNReal.ofReal |I x| ≤ 1 + ENNReal.ofReal (|I x| ^ q) :=
      (ENNReal.ofReal_le_ofReal (abs_le_one_add_rpow hq _)).trans
        (ENNReal.ofReal_add_le.trans (by rw [ENNReal.ofReal_one]))
    calc ENNReal.ofReal (m x) * ENNReal.ofReal |I x|
        ≤ ENNReal.ofReal (m x) * (1 + ENNReal.ofReal (|I x| ^ q)) := mul_le_mul' le_rfl h2
      _ = ENNReal.ofReal (m x) + ENNReal.ofReal (m x) * ENNReal.ofReal (|I x| ^ q) := by
          rw [mul_add, mul_one]
  exact lt_of_le_of_lt (h1.trans (add_le_add le_rfl h)) (ENNReal.add_lt_top.2
    ⟨hm.lintegral_lt_top, lt_top_iff_ne_top.2 hK⟩)


theorem rpow_add_le_two_pow {p : ℝ} (hp : 1 ≤ p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p) := by
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow x y hp

theorem rpow_sub_le {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    |a - b| ^ q ≤ 2 ^ (q - 1) * (|a| ^ q + |b| ^ q) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by linarith)).trans
    (rpow_add_le_two_pow hq.le (abs_nonneg _) (abs_nonneg _))

theorem ofReal_le_trunc_add {q M g : ℝ} (hq : 1 < q) (hM : 0 < M) (hg : 0 ≤ g) :
    ENNReal.ofReal g ≤ ENNReal.ofReal (min g M) +
      ENNReal.ofReal (M ^ (1 - q)) * ENNReal.ofReal (g ^ q) := by
  by_cases h : g ≤ M
  · rw [min_eq_left h]; exact le_self_add
  · have h := not_le.1 h
    have hmin : min g M = M := min_eq_right h.le
    have key : g ≤ M ^ (1 - q) * g ^ q := by
      have hg0 : 0 < g := hM.trans h
      have e1 : g ^ q = g * g ^ (q - 1) := by
        rw [← Real.rpow_one_add' hg0.le (by linarith)]; ring_nf
      have e2 : M ^ (1 - q) * g ^ (q - 1) = (g / M) ^ (q - 1) := by
        have h1q : (1 - q) = -(q - 1) := by ring
        rw [Real.div_rpow hg0.le hM.le, h1q, Real.rpow_neg hM.le]
        field_simp
      have h3 : 1 ≤ (g / M) ^ (q - 1) :=
        Real.one_le_rpow ((one_le_div hM).2 h.le) (by linarith)
      calc g = g * 1 := (mul_one g).symm
        _ ≤ g * (M ^ (1 - q) * g ^ (q - 1)) := by rw [e2]; exact mul_le_mul_of_nonneg_left h3 hg0.le
        _ = M ^ (1 - q) * g ^ q := by rw [e1]; ring
    calc ENNReal.ofReal g ≤ ENNReal.ofReal (M ^ (1 - q) * g ^ q) := ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal (M ^ (1 - q)) * ENNReal.ofReal (g ^ q) :=
          ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)
      _ ≤ _ := le_add_self

/-- **Vitali with a weight**: a.e. convergence and a uniform `L^q(m)` bound, `q > 1`, give
convergence in `L¹(m)`. -/
theorem tendsto_lintegral_weighted_of_lq {m : X → ℝ} (hm : Integrable m μ)
    (hm0 : ∀ᵐ x ∂μ, 0 ≤ m x) {f : ℕ → X → ℝ} {f₀ : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hf₀ : AEStronglyMeasurable f₀ μ) {q : ℝ}
    (hq : 1 < q) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hbound : ∀ n, ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (|f n x| ^ q) ∂μ ≤ K)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal |f n x - f₀ x| ∂μ) atTop
      (𝓝 0) := by
  have hq0 : 0 ≤ q := by linarith
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (m x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hm.aestronglyMeasurable.aemeasurable
  have hpowm : ∀ g : X → ℝ, AEStronglyMeasurable g μ →
      AEMeasurable (fun x => ENNReal.ofReal (|g x| ^ q)) μ := fun g hg =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable hg.aemeasurable).pow_const q)
  have hg : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (m x) * ENNReal.ofReal (|f n x| ^ q)) μ :=
    fun n => hmeas.mul (hpowm _ (hf n))
  -- Fatou
  have hfatou : ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (|f₀ x| ^ q) ∂μ ≤ K := by
    calc ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (|f₀ x| ^ q) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (m x) * ENNReal.ofReal (|f n x| ^ q)) atTop
            ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with x hx
          symm
          refine Tendsto.liminf_eq ?_
          refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
          exact (ENNReal.continuous_ofReal.tendsto _).comp
            ((continuous_abs.tendsto _).comp hx |>.rpow_const (Or.inr hq0))
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (|f n x| ^ q) ∂μ) atTop :=
          lintegral_liminf_le' hg
      _ ≤ K := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  set K₂ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (q - 1)) * (K + K) with hK₂def
  have hK₂ : K₂ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hK, hK⟩)
  have hdiff : ∀ n, ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (|f n x - f₀ x| ^ q) ∂μ ≤ K₂ := by
    intro n
    calc ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (|f n x - f₀ x| ^ q) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (q - 1)) * (ENNReal.ofReal (m x) *
            ENNReal.ofReal (|f n x| ^ q) + ENNReal.ofReal (m x) *
            ENNReal.ofReal (|f₀ x| ^ q)) ∂μ := by
          refine lintegral_mono fun x => ?_
          have h1 := rpow_sub_le hq (f n x) (f₀ x)
          have h2 : ENNReal.ofReal (|f n x - f₀ x| ^ q) ≤ ENNReal.ofReal (2 ^ (q - 1)) *
              (ENNReal.ofReal (|f n x| ^ q) + ENNReal.ofReal (|f₀ x| ^ q)) := by
            rw [← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_mul
              (Real.rpow_nonneg (by norm_num) _)]
            exact ENNReal.ofReal_le_ofReal h1
          calc ENNReal.ofReal (m x) * ENNReal.ofReal (|f n x - f₀ x| ^ q)
              ≤ ENNReal.ofReal (m x) * (ENNReal.ofReal (2 ^ (q - 1)) *
                (ENNReal.ofReal (|f n x| ^ q) + ENNReal.ofReal (|f₀ x| ^ q))) :=
                mul_le_mul' le_rfl h2
            _ = _ := by ring
      _ = ENNReal.ofReal (2 ^ (q - 1)) * ((∫⁻ x, ENNReal.ofReal (m x) *
            ENNReal.ofReal (|f n x| ^ q) ∂μ) + ∫⁻ x, ENNReal.ofReal (m x) *
            ENNReal.ofReal (|f₀ x| ^ q) ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hg n)]
      _ ≤ K₂ := mul_le_mul' le_rfl (add_le_add (hbound n) hfatou)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- choice of the truncation height
  have hMt : Tendsto (fun M : ℝ => ENNReal.ofReal (M ^ (1 - q)) * K₂) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => M ^ (1 - q)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := q - 1) (by linarith)
      simpa [neg_sub] using this
    have h2 : Tendsto (fun M : ℝ => ENNReal.ofReal (M ^ (1 - q))) atTop (𝓝 0) := by
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      rw [ENNReal.ofReal_zero] at h3
      exact h3
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hK₂)
  obtain ⟨M, hM1, hM0⟩ :=
    ((hMt.eventually (gt_mem_nhds hε2)).and (eventually_gt_atTop (0 : ℝ))).exists
  have hFm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (m x) *
      ENNReal.ofReal (min |f n x - f₀ x| M)) μ := fun n =>
    hmeas.mul (ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable
        ((hf n).aemeasurable.sub hf₀.aemeasurable)).min aemeasurable_const))
  have hpt : ∀ n, ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal |f n x - f₀ x| ∂μ ≤
      (∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (min |f n x - f₀ x| M) ∂μ) +
        ENNReal.ofReal (M ^ (1 - q)) * K₂ := by
    intro n
    calc ∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal |f n x - f₀ x| ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (m x) * ENNReal.ofReal (min |f n x - f₀ x| M) +
            ENNReal.ofReal (M ^ (1 - q)) * (ENNReal.ofReal (m x) *
              ENNReal.ofReal (|f n x - f₀ x| ^ q))) ∂μ := by
          refine lintegral_mono fun x => ?_
          have := ofReal_le_trunc_add hq hM0 (abs_nonneg (f n x - f₀ x))
          calc ENNReal.ofReal (m x) * ENNReal.ofReal |f n x - f₀ x|
              ≤ ENNReal.ofReal (m x) * (ENNReal.ofReal (min |f n x - f₀ x| M) +
                ENNReal.ofReal (M ^ (1 - q)) * ENNReal.ofReal (|f n x - f₀ x| ^ q)) :=
                mul_le_mul' le_rfl this
            _ = _ := by ring
      _ = (∫⁻ x, ENNReal.ofReal (m x) * ENNReal.ofReal (min |f n x - f₀ x| M) ∂μ) +
            ENNReal.ofReal (M ^ (1 - q)) * ∫⁻ x, ENNReal.ofReal (m x) *
              ENNReal.ofReal (|f n x - f₀ x| ^ q) ∂μ := by
          rw [lintegral_add_left' (hFm n), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (hdiff n))
  have hdom : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (m x) *
      ENNReal.ofReal (min |f n x - f₀ x| M) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n x => ENNReal.ofReal (m x) * ENNReal.ofReal (min |f n x - f₀ x| M))
      (f := fun _ => (0 : ℝ≥0∞)) (bound := fun x => ENNReal.ofReal (m x) * ENNReal.ofReal M)
      hFm (fun n => Eventually.of_forall fun x =>
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (min_le_right _ _))) ?_ ?_
    · simpa using this
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact (ENNReal.mul_lt_top hm.lintegral_lt_top ENNReal.ofReal_lt_top).ne
    · filter_upwards [hlim] with x hx
      have h0 : Tendsto (fun n => f n x - f₀ x) atTop (𝓝 0) := by
        simpa using hx.sub_const (f₀ x)
      have h1 : Tendsto (fun n => |f n x - f₀ x|) atTop (𝓝 0) := by
        have h3 := (continuous_abs.tendsto (0 : ℝ)).comp h0
        rw [abs_zero] at h3
        exact h3
      have h2 : Tendsto (fun n => ENNReal.ofReal (min |f n x - f₀ x| M)) atTop (𝓝 0) := by
        have h3 := (ENNReal.continuous_ofReal.tendsto (min 0 M)).comp
          (h1.min (tendsto_const_nhds (x := M)))
        rw [min_eq_left hM0.le, ENNReal.ofReal_zero] at h3
        exact h3
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hdom.eventually (gt_mem_nhds hε2)] with n hn
  calc _ ≤ _ := hpt n
    _ ≤ ε / 2 + ε / 2 := add_le_add hn.le hM1.le
    _ = ε := ENNReal.add_halves ε

end

end AnalysisBase.BoundedVariation
