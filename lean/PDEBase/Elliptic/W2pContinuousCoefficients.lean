/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Interface.Sobolev.Interpolation
import PDEBase.Interface.HessianLp

/-!
# Interior `W^{2,p}` estimates for nondivergence elliptic equations with continuous coefficients

This module proves the interior `W^{2,p}` Calderón–Zygmund estimate for nondivergence second-order
elliptic equations with continuous leading coefficients and bounded lower-order coefficients,
corresponding to D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order* (2001), Theorem 9.11 (p. 235).

For `n ≥ 3`, `1 < p < ∞`, an open set `Ω ⊆ ℝⁿ`, an interior subdomain `Ω' ⋐ Ω` (written as
`IsCompact (closure Ω')` and `closure Ω' ⊆ Ω`), uniformly elliptic continuous leading coefficients
`a` with lower ellipticity `λ > 0`, and essentially bounded measurable lower-order coefficients
`‖b‖_{L^∞(Ω)} ≤ M_b` and `‖c‖_{L^∞(Ω)} ≤ M_c`, any `u ∈ W^{2,p}(Ω)` solving

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u = f` a.e. on `Ω`

with `f ∈ Lᵖ(Ω)` satisfies

`‖u‖_{W^{2,p}(Ω')} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

Two versions are provided:
* `PDEBase.Elliptic.interior_w2p_estimate_of_modulus`: quantifies `C` before `a, b, c, u, f`, so
  one constant applies uniformly to all coefficients sharing `n, p, λ, Λ`, a modulus of
  continuity `ω` of `a`, the bounds `M_b, M_c`, and the domains `Ω', Ω`.
* `PDEBase.Elliptic.interior_w2p_estimate_of_continuousOn`: direct statement for any `a` continuous
  on `Ω` (requiring neither symmetry of `a` nor a global upper bound on `a` on `Ω`).

Both require `n ≥ 3`, inherited from TauCeti's Newtonian-kernel Calderón–Zygmund estimate in
`PDEBase.Interface.HessianLp`.

## Main results

* `PDEBase.Elliptic.interior_w2p_estimate_of_modulus`: uniform interior `W^{2,p}` estimate over a
  family of coefficients with a shared modulus of continuity.
* `PDEBase.Elliptic.interior_w2p_estimate_of_continuousOn`: interior `W^{2,p}` estimate for
  continuous leading coefficients on `Ω` (Gilbarg–Trudinger, Theorem 9.11).
-/

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDEBase.Elliptic

/-! ### Quadratic radial cutoffs -/

private theorem smoothTransition_deriv_bounds :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ t ≤ 0, deriv Real.smoothTransition t = 0 ∧
        deriv (deriv Real.smoothTransition) t = 0) ∧
      (∀ t ≥ 1, deriv Real.smoothTransition t = 0 ∧
        deriv (deriv Real.smoothTransition) t = 0) ∧
      (∀ t, |deriv Real.smoothTransition t| ≤ C₁) ∧
      ∀ t, |deriv (deriv Real.smoothTransition) t| ≤ C₂ := by
  let φ : ℝ → ℝ := Real.smoothTransition
  let φ' : ℝ → ℝ := deriv φ
  let φ'' : ℝ → ℝ := deriv φ'
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφ' : ContDiff ℝ ∞ φ' := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ'' : ContDiff ℝ ∞ φ'' := (contDiff_infty_iff_deriv.mp hφ').2
  have hφ'_le0 : EqOn φ' 0 (Iic 0) := by
    have hlt0 : EqOn φ' 0 (Iio 0) := fun t ht => by
      have hev : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      simpa [φ'] using hev.deriv_eq
    simpa [closure_Iio] using hlt0.closure hφ'.continuous continuous_const
  have hφ''_le0 : EqOn φ'' 0 (Iic 0) := by
    have hlt0 : EqOn φ'' 0 (Iio 0) := fun t ht => by
      have hev : φ' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with y hy
        exact hφ'_le0 (mem_Iic.2 hy.le)
      simpa [φ''] using hev.deriv_eq
    simpa [closure_Iio] using hlt0.closure hφ''.continuous continuous_const
  have hφ'_ge1 : EqOn φ' 0 (Ici 1) := by
    have hgt1 : EqOn φ' 0 (Ioi 1) := fun t ht => by
      have hev : φ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      have hdrv := hev.deriv_eq
      simpa [φ'] using hdrv
    simpa [closure_Ioi] using hgt1.closure hφ'.continuous continuous_const
  have hφ''_ge1 : EqOn φ'' 0 (Ici 1) := by
    have hgt1 : EqOn φ'' 0 (Ioi 1) := fun t ht => by
      have hev : φ' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
        exact hφ'_ge1 (mem_Ici.2 hy.le)
      simpa [φ''] using hev.deriv_eq
    simpa [closure_Ioi] using hgt1.closure hφ''.continuous continuous_const
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hφ'.continuous.abs.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hφ''.continuous.abs.continuousOn
  refine ⟨max 0 M₁, max 0 M₂, le_max_left _ _, le_max_left _ _,
    fun t ht => ⟨hφ'_le0 ht, hφ''_le0 ht⟩, fun t ht => ⟨hφ'_ge1 ht, hφ''_ge1 ht⟩,
    fun t => ?_, fun t => ?_⟩
  · rcases le_or_gt t 0 with ht0 | ht0
    · have h0 : φ' t = 0 := hφ'_le0 ht0
      simp [φ, φ', h0]
    · rcases le_or_gt 1 t with ht1 | ht1
      · have h0 : φ' t = 0 := hφ'_ge1 ht1
        simp [φ, φ', h0]
      · exact (hM₁ ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩).trans (le_max_right _ _)
  · rcases le_or_gt t 0 with ht0 | ht0
    · have h0 : φ'' t = 0 := hφ''_le0 ht0
      simp [φ, φ', φ'', h0]
    · rcases le_or_gt 1 t with ht1 | ht1
      · have h0 : φ'' t = 0 := hφ''_ge1 ht1
        simp [φ, φ', φ'', h0]
      · exact (hM₂ ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩).trans (le_max_right _ _)

private theorem exists_quadratic_ball_cutoff {n : ℕ} :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ}, 0 ≤ r → r < R →
        ∃ ζ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ∞ ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
          EqOn ζ 1 (Metric.closedBall x₀ r) ∧ HasCompactSupport ζ ∧
          tsupport ζ ⊆ Metric.closedBall x₀ R ∧
          (∀ x, ‖∇ ζ x‖ ≤ c₁ / (R - r)) ∧
          (∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ c₂ / (R - r) ^ 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hle0, _, hB₁, hB₂⟩ := smoothTransition_deriv_bounds
  refine ⟨2 * C₁, 4 * C₂ + 2 * C₁, by positivity, by positivity, fun x₀ {r R} hr hrR => ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  let φ : ℝ → ℝ := Real.smoothTransition
  let φ' : ℝ → ℝ := deriv φ
  let φ'' : ℝ → ℝ := deriv φ'
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφ' : ContDiff ℝ ∞ φ' := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ'' : ContDiff ℝ ∞ φ'' := (contDiff_infty_iff_deriv.mp hφ').2
  have hRr : 0 < R - r := sub_pos.2 hrR
  have hR_pos : 0 < R := hr.trans_lt hrR
  have hRpr : R ≤ R + r := by linarith
  have hRpr_pos : 0 < R + r := by linarith
  have hRmr_le : R - r ≤ R + r := by linarith
  let D : ℝ := R ^ 2 - r ^ 2
  have hD_eq : D = (R - r) * (R + r) := by simp only [D]; ring
  have hD : 0 < D := by rw [hD_eq]; positivity
  let h : E → ℝ := fun x => D⁻¹ * (R ^ 2 - ‖x - x₀‖ ^ 2)
  let ζ : E → ℝ := fun x => φ (h x)
  have hh_smooth : ContDiff ℝ ∞ h :=
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).const_smul D⁻¹
  have hζ_smooth : ContDiff ℝ ∞ ζ := hφ.comp hh_smooth
  have hh_fderiv : ∀ x, HasFDerivAt h ((-(2 / D)) • innerSL ℝ (x - x₀)) x := fun x => by
    let h0 := (hasFDerivAt_const (R ^ 2) x).sub (((hasFDerivAt_id x).sub_const x₀).norm_sq)
    refine (h0.const_smul D⁻¹).congr_fderiv ?_
    ext v
    simp
    ring
  have hζ_grad : ∀ x, ∇ ζ x = (-(2 / D) * φ' (h x)) • (x - x₀) := fun x => by
    have hd : HasDerivAt φ (φ' (h x)) (h x) := (hφ.differentiable (by simp) _).hasDerivAt
    have hf : HasFDerivAt ζ (φ' (h x) • ((-(2 / D)) • innerSL ℝ (x - x₀))) x :=
      hd.comp_hasFDerivAt x (hh_fderiv x)
    have hg : HasGradientAt ζ ((-(2 / D) * φ' (h x)) • (x - x₀)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hf.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
      ring
    exact hg.gradient
  have hζ_hess : ∀ x, fderiv ℝ (∇ ζ) x =
      ((-(2 / D) * φ' (h x)) • ContinuousLinearMap.id ℝ E) +
        (((4 / D ^ 2 * φ'' (h x)) • innerSL ℝ (x - x₀)).smulRight (x - x₀)) := fun x => by
    have hgrad_fun : ∇ ζ = fun y => (-(2 / D) * φ' (h y)) • (y - x₀) := funext hζ_grad
    have hc : HasFDerivAt (fun y => -(2 / D) * φ' (h y))
        (((4 / D ^ 2 * φ'' (h x)) • innerSL ℝ (x - x₀))) x := by
      have hd : HasDerivAt φ' (φ'' (h x)) (h x) := (hφ'.differentiable (by simp) _).hasDerivAt
      refine ((hd.comp_hasFDerivAt x (hh_fderiv x)).const_smul (-(2 / D))).congr_fderiv ?_
      ext v
      simp
      field_simp [hD.ne']
      ring
    have hs : HasFDerivAt (fun y => y - x₀) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hsmul := hc.smul hs
    change HasFDerivAt (fun y => (-(2 / D) * φ' (h y)) • (y - x₀)) _ x at hsmul
    rw [← hgrad_fun] at hsmul
    exact hsmul.fderiv
  have hsupp : Function.support ζ ⊆ Metric.closedBall x₀ R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    rw [not_le] at hlt
    have hsq : R ^ 2 < ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    have hle : h x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hD.le) (by linarith)
    exact hx (Real.smoothTransition.zero_of_nonpos hle)
  refine ⟨ζ, hζ_smooth, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => ?_, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R) hsupp,
    closure_minimal hsupp Metric.isClosed_closedBall, fun x => ?_, fun x => ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hsq : ‖x - x₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    have h1 : 1 ≤ h x := by
      dsimp only [h]
      rw [inv_mul_eq_div, one_le_div hD]
      dsimp only [D]
      linarith
    exact Real.smoothTransition.one_of_one_le h1
  · by_cases hx : ‖x - x₀‖ ≤ R
    · rw [hζ_grad x, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos two_pos,
        abs_of_pos hD]
      have hRD : R / D ≤ 1 / (R - r) := by
        rw [hD_eq, div_le_div_iff₀ (mul_pos hRr hRpr_pos) hRr]
        nlinarith
      calc 2 / D * |φ' (h x)| * ‖x - x₀‖
          ≤ 2 / D * C₁ * R := by gcongr; exact hB₁ _
        _ = (2 * C₁) * (R / D) := by ring
        _ ≤ (2 * C₁) * (1 / (R - r)) := by gcongr
        _ = (2 * C₁) / (R - r) := by ring
    · rw [not_le] at hx
      have hsq : R ^ 2 < ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
      have hneg : h x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hD.le) (by linarith)
      rw [hζ_grad x]
      dsimp only [φ, φ']
      rw [(hle0 _ hneg).1, mul_zero, zero_smul, norm_zero]
      positivity
  · by_cases hx : ‖x - x₀‖ ≤ R
    · rw [hζ_hess x]
      have hnorm1 : ‖(-(2 / D) * φ' (h x)) • ContinuousLinearMap.id ℝ E‖ ≤ 2 / D * C₁ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos two_pos,
          abs_of_pos hD]
        exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
          (by gcongr; exact hB₁ _)
      have hnorm2 : ‖((4 / D ^ 2 * φ'' (h x)) • innerSL ℝ (x - x₀)).smulRight (x - x₀)‖ ≤
          4 / D ^ 2 * C₂ * R ^ 2 := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / D ^ 2)]
        have hsq : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
        calc 4 / D ^ 2 * |φ'' (h x)| * ‖x - x₀‖ * ‖x - x₀‖
            = 4 / D ^ 2 * |φ'' (h x)| * ‖x - x₀‖ ^ 2 := by ring
          _ ≤ 4 / D ^ 2 * C₂ * R ^ 2 := by gcongr; exact hB₂ _
      have hD_inv : 1 / D ≤ 1 / (R - r) ^ 2 := by
        rw [hD_eq, div_le_div_iff₀ (mul_pos hRr hRpr_pos) (sq_pos_of_pos hRr)]
        nlinarith
      have hRD_sq : R ^ 2 / D ^ 2 ≤ 1 / (R - r) ^ 2 := by
        have hRD : R / D ≤ 1 / (R - r) := by
          rw [hD_eq, div_le_div_iff₀ (mul_pos hRr hRpr_pos) hRr]
          nlinarith
        have hsq := sq_le_sq₀ (div_nonneg hR_pos.le hD.le) (one_div_nonneg.2 hRr.le) |>.2 hRD
        simpa [div_pow, one_pow] using hsq
      calc ‖((-(2 / D) * φ' (h x)) • ContinuousLinearMap.id ℝ E) +
            (((4 / D ^ 2 * φ'' (h x)) • innerSL ℝ (x - x₀)).smulRight (x - x₀))‖
          ≤ ‖(-(2 / D) * φ' (h x)) • ContinuousLinearMap.id ℝ E‖ +
            ‖((4 / D ^ 2 * φ'' (h x)) • innerSL ℝ (x - x₀)).smulRight (x - x₀)‖ :=
            norm_add_le _ _
        _ ≤ 2 / D * C₁ + 4 / D ^ 2 * C₂ * R ^ 2 := add_le_add hnorm1 hnorm2
        _ = (2 * C₁) * (1 / D) + (4 * C₂) * (R ^ 2 / D ^ 2) := by ring
        _ ≤ (2 * C₁) * (1 / (R - r) ^ 2) + (4 * C₂) * (1 / (R - r) ^ 2) := by gcongr
        _ = (4 * C₂ + 2 * C₁) / (R - r) ^ 2 := by ring
    · rw [not_le] at hx
      have hsq : R ^ 2 < ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
      have hneg : h x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hD.le) (by linarith)
      rw [hζ_hess x]
      dsimp only [φ, φ', φ'']
      rw [(hle0 _ hneg).1, (hle0 _ hneg).2, mul_zero, mul_zero, zero_smul, zero_smul,
        ContinuousLinearMap.zero_smulRight, add_zero, norm_zero]
      positivity

/-! ### Sobolev and `Lᵖ` norm helpers -/

private theorem norm_w2p_le_sum {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : AnalysisBase.Sobolev.Wkp mu Omega p 2) :
    ‖u‖ ≤ ‖TauCeti.Wkp.value 2 u‖ +
      ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ +
      ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have hsq : ‖u‖ ^ 2 =
      ‖TauCeti.Wkp.lowerOrder 1 u‖ ^ 2 + ‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 :=
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 u
  have h1 : ‖u‖ ≤ ‖TauCeti.Wkp.lowerOrder 1 u‖ + ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
    have hprod := mul_nonneg (norm_nonneg (TauCeti.Wkp.lowerOrder 1 u))
      (norm_nonneg (TauCeti.Wkp.iteratedGradient 1 u))
    nlinarith [norm_nonneg u, norm_nonneg (TauCeti.Wkp.lowerOrder 1 u),
      norm_nonneg (TauCeti.Wkp.iteratedGradient 1 u)]
  have h2 : ‖TauCeti.Wkp.lowerOrder 1 u‖ ≤
      ‖TauCeti.Wkp.value 2 u‖ +
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ := by
    let v : AnalysisBase.Sobolev.W1p mu Omega p := TauCeti.Wkp.lowerOrder 1 u
    have hv := TauCeti.W1p.norm_le_norm_value_add_norm_gradient v
    have hv_val : TauCeti.W1p.value v = TauCeti.Wkp.value 2 u := by
      rw [TauCeti.Wkp.value_succ 1 u]
      exact (TauCeti.Wkp.value_one (TauCeti.Wkp.lowerOrder 1 u)).symm
    have hv_grad : TauCeti.W1p.gradient v =
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) :=
      (TauCeti.Wkp.iteratedGradient_zero (TauCeti.Wkp.lowerOrder 1 u)).symm
    rw [hv_val, hv_grad] at hv
    exact hv
  linarith

private theorem norm_value_restrictL_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hV : V ≤ U) (u : AnalysisBase.Sobolev.Wkp mu U p 2) :
    ‖TauCeti.Wkp.value 2 (AnalysisBase.Sobolev.wkp_restrictL hV 2 u)‖ ≤
      ‖TauCeti.Wkp.value 2 u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (TauCeti.Wkp.value_restrictL_ae hV 2 u)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV) le_rfl)

private theorem norm_grad_restrictL_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hV : V ≤ U) (u : AnalysisBase.Sobolev.Wkp mu U p 2) :
    ‖TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 (AnalysisBase.Sobolev.wkp_restrictL hV 2 u))‖ ≤
      ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  have h1 : TauCeti.Wkp.lowerOrder 1 (AnalysisBase.Sobolev.wkp_restrictL hV 2 u) =
      AnalysisBase.Sobolev.wkp_restrictL hV 1 (TauCeti.Wkp.lowerOrder 1 u) :=
    TauCeti.Wkp.lowerOrder_restrictL hV 1 u
  rw [h1, eLpNorm_congr_ae (TauCeti.Wkp.iteratedGradient_restrictL_ae hV 0 _)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV) le_rfl)

private theorem norm_hess_restrictL_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hV : V ≤ U) (u : AnalysisBase.Sobolev.Wkp mu U p 2) :
    ‖TauCeti.Wkp.iteratedGradient 1 (AnalysisBase.Sobolev.wkp_restrictL hV 2 u)‖ ≤
      ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (TauCeti.Wkp.iteratedGradient_restrictL_ae hV 1 u)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV) le_rfl)

private theorem norm_lp_le_sum_three {E G₁ G₂ G₃ H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] [NormedAddCommGroup G₃]
    [NormedAddCommGroup H] {m : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : Lp H p m} {f₁ : Lp G₁ p m} {f₂ : Lp G₂ p m} {f₃ : Lp G₃ p m} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hle : ∀ᵐ x ∂m, ‖g x‖ ≤ c₁ * ‖f₁ x‖ + c₂ * ‖f₂ x‖ + c₃ * ‖f₃ x‖) :
    ‖g‖ ≤ c₁ * ‖f₁‖ + c₂ * ‖f₂‖ + c₃ * ‖f₃‖ := by
  obtain ⟨A₁, hA₁n, hA₁c⟩ : ∃ A : Lp ℝ p m, ‖A‖ = ‖f₁‖ ∧ ∀ᵐ z ∂m, A z = ‖f₁ z‖ :=
    ⟨(Lp.memLp f₁).norm.toLp _,
      by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f₁), ← Lp.norm_def],
      (Lp.memLp f₁).norm.coeFn_toLp⟩
  obtain ⟨A₂, hA₂n, hA₂c⟩ : ∃ A : Lp ℝ p m, ‖A‖ = ‖f₂‖ ∧ ∀ᵐ z ∂m, A z = ‖f₂ z‖ :=
    ⟨(Lp.memLp f₂).norm.toLp _,
      by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f₂), ← Lp.norm_def],
      (Lp.memLp f₂).norm.coeFn_toLp⟩
  obtain ⟨A₃, hA₃n, hA₃c⟩ : ∃ A : Lp ℝ p m, ‖A‖ = ‖f₃‖ ∧ ∀ᵐ z ∂m, A z = ‖f₃ z‖ :=
    ⟨(Lp.memLp f₃).norm.toLp _,
      by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f₃), ← Lp.norm_def],
      (Lp.memLp f₃).norm.coeFn_toLp⟩
  calc ‖g‖ ≤ ‖c₁ • A₁ + c₂ • A₂ + c₃ • A₃‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hle, hA₁c, hA₂c, hA₃c,
          Lp.coeFn_add (c₁ • A₁ + c₂ • A₂) (c₃ • A₃),
          Lp.coeFn_add (c₁ • A₁) (c₂ • A₂),
          Lp.coeFn_smul c₁ A₁, Lp.coeFn_smul c₂ A₂, Lp.coeFn_smul c₃ A₃] with
            z hz h1 h2 h3 ha123 ha12 hs1 hs2 hs3
        rw [ha123, Pi.add_apply, ha12, Pi.add_apply, hs1, hs2, hs3,
          Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h1, h2, h3,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        exact hz
    _ ≤ ‖c₁ • A₁ + c₂ • A₂‖ + ‖c₃ • A₃‖ := norm_add_le _ _
    _ ≤ ‖c₁ • A₁‖ + ‖c₂ • A₂‖ + ‖c₃ • A₃‖ := by gcongr; exact norm_add_le _ _
    _ = c₁ * ‖f₁‖ + c₂ * ‖f₂‖ + c₃ * ‖f₃‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc₁,
          Real.norm_of_nonneg hc₂, Real.norm_of_nonneg hc₃, hA₁n, hA₂n, hA₃n]

private theorem norm_lp_restrict_le_sum_of_subset_iUnion {E G ι : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup G]
    {mu : Measure E} {Omega Omega' : Opens E} {U : ι → Opens E} {F : Finset ι}
    (hOmega' : Omega' ≤ Omega) (hU : ∀ i ∈ F, U i ≤ Omega)
    (hcov : (Omega' : Set E) ⊆ ⋃ i ∈ F, (U i : Set E)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (g : Lp G p (mu.restrict Omega)) :
    (eLpNorm g p (mu.restrict Omega')).toReal ≤
      ∑ i ∈ F, (eLpNorm g p (mu.restrict (U i))).toReal := by
  let μ₀ := mu.restrict Omega
  have hμ₀_s : mu.restrict (Omega' : Set E) = μ₀.restrict (Omega' : Set E) :=
    (Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hOmega')).symm
  have hμ₀_t : ∀ i ∈ F, mu.restrict (U i : Set E) = μ₀.restrict (U i : Set E) := fun i hi =>
    (Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr (hU i hi))).symm
  have hle : eLpNorm g p (mu.restrict Omega') ≤
      ∑ i ∈ F, eLpNorm g p (mu.restrict (U i)) := by
    rw [hμ₀_s, ← eLpNorm_indicator_eq_eLpNorm_restrict
      Omega'.isOpen.measurableSet.nullMeasurableSet]
    have hpt : ∀ x, ‖(Omega' : Set E).indicator g x‖ ≤
        ∑ i ∈ F, ‖(U i : Set E).indicator g x‖ := fun x => by
      by_cases hx : x ∈ (Omega' : Set E)
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
        calc ‖(Omega' : Set E).indicator g x‖ = ‖g x‖ := by rw [indicator_of_mem hx]
          _ = ‖(U i : Set E).indicator g x‖ := by rw [indicator_of_mem hxi]
          _ ≤ ∑ j ∈ F, ‖(U j : Set E).indicator g x‖ :=
            Finset.single_le_sum (f := fun j => ‖(U j : Set E).indicator g x‖)
              (fun _ _ => norm_nonneg _) hi
      · rw [indicator_of_notMem hx, norm_zero]
        exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc eLpNorm ((Omega' : Set E).indicator g) p μ₀
        ≤ eLpNorm (∑ i ∈ F, fun x => ‖(U i : Set E).indicator g x‖) p μ₀ :=
          eLpNorm_mono_real
            ((Lp.aestronglyMeasurable g).indicator Omega'.isOpen.measurableSet) fun x => by
              simpa [Finset.sum_apply] using hpt x
      _ ≤ ∑ i ∈ F, eLpNorm (fun x => ‖(U i : Set E).indicator g x‖) p μ₀ := eLpNorm_sum_le hp
      _ = ∑ i ∈ F, eLpNorm g p (mu.restrict (U i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [eLpNorm_norm _ ((Lp.aestronglyMeasurable g).indicator (U i).isOpen.measurableSet),
            eLpNorm_indicator_eq_eLpNorm_restrict (U i).isOpen.measurableSet.nullMeasurableSet,
            ← hμ₀_t i hi]
  have hfin : ∀ i ∈ F, eLpNorm g p (mu.restrict (U i)) ≠ ⊤ := fun i hi =>
    ((eLpNorm_mono_measure _
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (hU i hi)) le_rfl)).trans_lt
      (Lp.eLpNorm_lt_top g)).ne
  calc (eLpNorm g p (mu.restrict Omega')).toReal
      ≤ (∑ i ∈ F, eLpNorm g p (mu.restrict (U i))).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hle
    _ = ∑ i ∈ F, (eLpNorm g p (mu.restrict (U i))).toReal := ENNReal.toReal_sum hfin

/-! ### Weighted interior gradient interpolation on a ball -/

private theorem ball_weighted_gradient_interpolation
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ p 2)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcut : ∀ (y : EuclideanSpace ℝ (Fin n)) {r R' : ℝ}, 0 ≤ r → r < R' →
      ∃ ζ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        EqOn ζ 1 (Metric.closedBall y r) ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Metric.closedBall y R' ∧
        (∀ x, ‖∇ ζ x‖ ≤ c₁ / (R' - r)) ∧
        (∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ c₂ / (R' - r) ^ 2))
    {τ : ℝ} (hτ : 0 < τ) (hτ₁ : 32 * c₁ * τ ≤ 1) :
    let B : ℝ → Opens (EuclideanSpace ℝ (Fin n)) := fun r => ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    let u_sub (r : ℝ) (hr : r ≤ R) :=
      AnalysisBase.Sobolev.wkp_restrictL
        (show B r ≤ B R from Metric.ball_subset_ball hr) 2 u
    let g₁ : ℝ → ℝ := fun r => if hr : r ≤ R then
      (R - r) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (u_sub r hr))‖ else 0
    let g₂ : ℝ → ℝ := fun r => if hr : r ≤ R then
      (R - r) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 (u_sub r hr)‖ else 0
    let S₁ := sSup (g₁ '' Ioo 0 R)
    let S₂ := sSup (g₂ '' Ioo 0 R)
    S₁ ≤ 8 * τ * S₂ + (32 * c₂ * τ + 2 * (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖ := by
  intro B u_sub g₁ g₂ S₁ S₂
  have hg₁_ne : (g₁ '' Ioo 0 R).Nonempty := ⟨g₁ (R / 2), R / 2, ⟨half_pos hR, half_lt_self hR⟩, rfl⟩
  have hg₂_ne : (g₂ '' Ioo 0 R).Nonempty := ⟨g₂ (R / 2), R / 2, ⟨half_pos hR, half_lt_self hR⟩, rfl⟩
  have hg₁_bdd : BddAbove (g₁ '' Ioo 0 R) := by
    refine ⟨R * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    simp only [g₁, dite_eq_left hr.2.le]
    have hRr : 0 ≤ R - r := by linarith [hr.2]
    have hle : R - r ≤ R := by linarith [hr.1]
    exact mul_le_mul hle
      (norm_grad_restrictL_le (show B r ≤ B R from Metric.ball_subset_ball hr.2.le) u)
      (norm_nonneg _) hR.le
  have hg₂_bdd : BddAbove (g₂ '' Ioo 0 R) := by
    refine ⟨R ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 u‖, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    simp only [g₂, dite_eq_left hr.2.le]
    have hRr : 0 ≤ R - r := by linarith [hr.2]
    have hle : (R - r) ^ 2 ≤ R ^ 2 := by nlinarith [hr.1]
    exact mul_le_mul hle
      (norm_hess_restrictL_le (show B r ≤ B R from Metric.ball_subset_ball hr.2.le) u)
      (norm_nonneg _) (sq_nonneg R)
  have hS₁0 : 0 ≤ S₁ := by
    have hmem : g₁ (R / 2) ∈ g₁ '' Ioo 0 R := ⟨R / 2, ⟨half_pos hR, half_lt_self hR⟩, rfl⟩
    have h0 : 0 ≤ g₁ (R / 2) := by
      simp only [g₁, dite_eq_left (half_lt_self hR).le]
      exact mul_nonneg (by linarith) (norm_nonneg _)
    exact h0.trans (le_csSup hg₁_bdd hmem)
  have hS₁_le : S₁ ≤ 4 * τ * S₂ + 16 * c₁ * τ * S₁ +
      (16 * c₂ * τ + (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖ := by
    refine csSup_le hg₁_ne ?_
    rintro _ ⟨r, hr, rfl⟩
    simp only [g₁, dite_eq_left hr.2.le]
    let ρ : ℝ := (r + R) / 2
    let ρ₁ : ℝ := (r + ρ) / 2
    have hrρ₁ : r < ρ₁ := by dsimp [ρ₁, ρ]; linarith [hr.2]
    have hρ₁ρ : ρ₁ < ρ := by dsimp [ρ₁, ρ]; linarith [hr.2]
    have hρR : ρ < R := by dsimp [ρ]; linarith [hr.2]
    have hρ_mem : ρ ∈ Ioo 0 R := ⟨by dsimp [ρ]; linarith [hr.1, hr.2], hρR⟩
    have hRr_pos : 0 < R - r := sub_pos.2 hr.2
    have hgap₁ : ρ₁ - r = (R - r) / 4 := by dsimp [ρ₁, ρ]; ring
    have hgap₂ : R - ρ = (R - r) / 2 := by dsimp [ρ]; ring
    obtain ⟨ζ, hζ, hζ01, hζ_one, hζ_cpt, hζ_ts, hζ_M₁, hζ_M₂⟩ := hcut x₀ hr.1.le hrρ₁
    have hζ_ts_ρ : tsupport ζ ⊆ B ρ := hζ_ts.trans (Metric.closedBall_subset_ball hρ₁ρ)
    let uρ := u_sub ρ hρR.le
    let u_r := u_sub r hr.2.le
    obtain ⟨w, hw0, hw_val⟩ :=
      TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul hp_top hζ hζ_cpt hζ_ts_ρ 2 uρ
    -- Control `‖∇u_r‖ ≤ ‖∇w‖`.
    have hw_grad_eq : ∀ᵐ x ∂(volume.restrict (B r : Set (EuclideanSpace ℝ (Fin n)))),
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x =
          TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x := by
      have hleib := TauCeti.Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul
        (u := TauCeti.Wkp.lowerOrder 1 uρ) (w := TauCeti.Wkp.lowerOrder 1 w) hζ
        (by simpa only [TauCeti.Wkp.value_succ] using hw_val)
      have hres := hleib.filter_mono (ae_mono (Measure.restrict_mono
        (Metric.ball_subset_ball (hrρ₁.trans hρ₁ρ).le) le_rfl))
      filter_upwards [hres, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxr
      have hζ_nhds : ζ =ᶠ[𝓝 x] 1 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxr] with y hy
        exact hζ_one (Metric.ball_subset_closedBall hy)
      have hζ_x : ζ x = 1 := hζ_one (Metric.ball_subset_closedBall hxr)
      have hgrad0 : ∇ ζ x = 0 := by
        simpa using (hasGradientAt_const x (1 : ℝ)).congr_of_eventuallyEq hζ_nhds |>.gradient
      rw [hx, hζ_x, one_smul, hgrad0, smul_zero, add_zero]
    have hu_r_grad_eq : ∀ᵐ x ∂(volume.restrict (B r : Set (EuclideanSpace ℝ (Fin n)))),
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_r) x =
          TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x := by
      have hr_u : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_r) =ᵐ[
          volume.restrict (B r : Set (EuclideanSpace ℝ (Fin n)))]
          TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) := by
        rw [TauCeti.Wkp.lowerOrder_restrictL
          (show B r ≤ B R from Metric.ball_subset_ball hr.2.le) 1 u]
        exact TauCeti.Wkp.iteratedGradient_restrictL_ae
          (show B r ≤ B R from Metric.ball_subset_ball hr.2.le) 0 _
      have hρ_u : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) =ᵐ[
          volume.restrict (B ρ : Set (EuclideanSpace ℝ (Fin n)))]
          TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) := by
        rw [TauCeti.Wkp.lowerOrder_restrictL
          (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) 1 u]
        exact TauCeti.Wkp.iteratedGradient_restrictL_ae
          (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) 0 _
      have hρ_u_r := hρ_u.filter_mono (ae_mono (Measure.restrict_mono
        (Metric.ball_subset_ball (hrρ₁.trans hρ₁ρ).le) le_rfl))
      filter_upwards [hr_u, hρ_u_r] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hgrad_le_w :
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_r)‖ ≤
          ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      calc eLpNorm (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_r)) p
              (volume.restrict (B r))
          = eLpNorm (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)) p
              (volume.restrict (B r)) := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [hu_r_grad_eq, hw_grad_eq] with x hx1 hx2
            exact hx1.trans hx2.symm
        _ ≤ eLpNorm (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)) p
              (volume.restrict (B ρ)) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono
              (Metric.ball_subset_ball (hrρ₁.trans hρ₁ρ).le) le_rfl)
    -- Bound `‖w‖_{Lᵖ}` and `‖D²w‖_{Lᵖ}`.
    have hw_val_le : ‖TauCeti.Wkp.value 2 w‖ ≤ ‖TauCeti.Wkp.value 2 u‖ := by
      have hw_le_uρ : ‖TauCeti.Wkp.value 2 w‖ ≤ ‖TauCeti.Wkp.value 2 uρ‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hw_val] with x hx
        rw [hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ01 x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hζ01 x).2
      exact hw_le_uρ.trans
        (norm_value_restrictL_le (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) u)
    have hw_hess_le : ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤
        1 * ‖TauCeti.Wkp.iteratedGradient 1 uρ‖ +
          (8 * c₁ / (R - r)) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
          (16 * c₂ / (R - r) ^ 2) * ‖TauCeti.Wkp.value 2 uρ‖ := by
      refine norm_lp_le_sum_three zero_le_one (by positivity) (by positivity) ?_
      filter_upwards [TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hζ hw_val] with x hx
      rw [hx]
      let E := EuclideanSpace ℝ (Fin n)
      let T₁ : E →L[ℝ] E := ζ x • TauCeti.Wkp.iteratedGradient 1 uρ x
      let T₂ : E →L[ℝ] E := (innerSL ℝ (∇ ζ x)).smulRight
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x)
      let T₃ : E →L[ℝ] E := (innerSL ℝ
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x)).smulRight (∇ ζ x)
      let T₄ : E →L[ℝ] E := TauCeti.Wkp.value 2 uρ x • fderiv ℝ (∇ ζ) x
      have h1 : ‖T₁‖ ≤ 1 * ‖TauCeti.Wkp.iteratedGradient 1 uρ x‖ := by
        dsimp only [T₁]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζ01 x).1]
        exact mul_le_mul_of_nonneg_right (hζ01 x).2 (norm_nonneg _)
      have h2 : ‖T₂‖ ≤
          4 * c₁ / (R - r) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x‖ := by
        dsimp only [T₂]
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (hζ_M₁ x).trans_eq (by rw [hgap₁]; field_simp [hRr_pos.ne'])
      have h3 : ‖T₃‖ ≤
          4 * c₁ / (R - r) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x‖ := by
        dsimp only [T₃]
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (hζ_M₁ x).trans_eq (by rw [hgap₁]; field_simp [hRr_pos.ne'])
      have h4 : ‖T₄‖ ≤ 16 * c₂ / (R - r) ^ 2 * ‖TauCeti.Wkp.value 2 uρ x‖ := by
        dsimp only [T₄]
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hζ_M₂ x).trans_eq (by rw [hgap₁]; field_simp [hRr_pos.ne']; ring)) (norm_nonneg _)
      have h23_eq :
          4 * c₁ / (R - r) *
              ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x‖ +
            4 * c₁ / (R - r) *
              ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x‖ =
          8 * c₁ / (R - r) *
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) x‖ := by
        ring
      change ‖T₁ + T₂ + T₃ + T₄‖ ≤ _
      linarith [norm_add_le (T₁ + T₂ + T₃) T₄, norm_add_le (T₁ + T₂) T₃, norm_add_le T₁ T₂,
        h1, h2, h3, h4, h23_eq]
    -- Apply gradient interpolation on `w ∈ W^{2,p}_0(B ρ)`.
    have hinterp := AnalysisBase.Sobolev.wkp_norm_gradient_le_of_mem_wkp0Submodule
      hp_top hw0 (mul_pos hτ hRr_pos)
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by
      rw [finrank_euclideanSpace_fin]
    rw [hfin] at hinterp
    have huρ_val : ‖TauCeti.Wkp.value 2 uρ‖ ≤ ‖TauCeti.Wkp.value 2 u‖ :=
      norm_value_restrictL_le (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) u
    have hg₁_ρ : (R - ρ) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ ≤ S₁ :=
      le_csSup hg₁_bdd ⟨ρ, hρ_mem, by simp [g₁, dite_eq_left hρR.le, uρ]⟩
    have hg₂_ρ : (R - ρ) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 uρ‖ ≤ S₂ :=
      le_csSup hg₂_bdd ⟨ρ, hρ_mem, by simp [g₂, dite_eq_left hρR.le, uρ]⟩
    have hstep1 : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_r)‖ ≤
        τ * (R - r) * (‖TauCeti.Wkp.iteratedGradient 1 uρ‖ +
            8 * c₁ / (R - r) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
            16 * c₂ / (R - r) ^ 2 * ‖TauCeti.Wkp.value 2 u‖) +
          (n : ℝ) ^ 2 / (τ * (R - r)) * ‖TauCeti.Wkp.value 2 u‖ := by
      refine hgrad_le_w.trans (hinterp.trans ?_)
      have h_hess' : ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤
          ‖TauCeti.Wkp.iteratedGradient 1 uρ‖ +
            8 * c₁ / (R - r) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
            16 * c₂ / (R - r) ^ 2 * ‖TauCeti.Wkp.value 2 u‖ := by
        calc ‖TauCeti.Wkp.iteratedGradient 1 w‖
            ≤ 1 * ‖TauCeti.Wkp.iteratedGradient 1 uρ‖ +
                (8 * c₁ / (R - r)) *
                  ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
                (16 * c₂ / (R - r) ^ 2) * ‖TauCeti.Wkp.value 2 uρ‖ := hw_hess_le
          _ ≤ _ := by rw [one_mul]; gcongr
      gcongr
    have hmul : (R - r) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_r)‖ ≤
        τ * (4 * ((R - ρ) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 uρ‖)) +
          8 * c₁ * τ * (2 * ((R - ρ) *
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖)) +
          (16 * c₂ * τ + (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖ := by
      have hscaled := mul_le_mul_of_nonneg_left hstep1 hRr_pos.le
      refine hscaled.trans_eq ?_
      rw [hgap₂]
      field_simp [hRr_pos.ne', hτ.ne']
      ring
    calc (R - r) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_r)‖
        ≤ τ * (4 * ((R - ρ) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 uρ‖)) +
            8 * c₁ * τ * (2 * ((R - ρ) *
              ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖)) +
            (16 * c₂ * τ + (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖ := hmul
      _ ≤ τ * (4 * S₂) + 8 * c₁ * τ * (2 * S₁) +
            (16 * c₂ * τ + (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖ := by gcongr
      _ = 4 * τ * S₂ + 16 * c₁ * τ * S₁ +
            (16 * c₂ * τ + (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖ := by ring
  have h16 : 16 * c₁ * τ * S₁ ≤ 1 / 2 * S₁ := by
    have : 16 * c₁ * τ ≤ 1 / 2 := by linarith
    exact mul_le_mul_of_nonneg_right this hS₁0
  have hhalf : 1 / 2 * S₁ ≤
      4 * τ * S₂ + (16 * c₂ * τ + (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖ := by
    linarith [hS₁_le, h16]
  calc S₁ = 2 * (1 / 2 * S₁) := by ring
    _ ≤ 2 * (4 * τ * S₂ + (16 * c₂ * τ + (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖) := by
      gcongr
    _ = 8 * τ * S₂ + (32 * c₂ * τ + 2 * (n : ℝ) ^ 2 / τ) * ‖TauCeti.Wkp.value 2 u‖ := by ring

/-! ### Single-ball small-oscillation `W^{2,p}` estimate -/

private abbrev LocalizedCZBound (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (C_cz : ℝ≥0) (δ : ℝ) : Prop :=
  ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
    (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
    ∀ {Omega : Opens (EuclideanSpace ℝ (Fin n))} {zeta : EuclideanSpace ℝ (Fin n) → ℝ}
      {M₁ M₂ : ℝ}, ContDiff ℝ ∞ zeta → HasCompactSupport zeta →
      tsupport zeta ⊆ Omega → (∀ x, ‖∇ zeta x‖ ≤ M₁) →
      (∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ M₂) →
    ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {ε Λ : ℝ},
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
      ε ≤ δ * lam → (∀ᵐ x, x ∈ tsupport zeta → ∀ i j, |a x i j - A i j| ≤ ε) → 0 ≤ Λ →
      (∀ᵐ x, x ∈ tsupport zeta → ∀ i j, |a x i j| ≤ Λ) →
    ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
      (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
      (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
        ∑ i, ∑ j, a x i j *
          ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
      lpNorm (fun x => zeta x • TauCeti.Wkp.iteratedGradient 1 u x) p (volume.restrict Omega) ≤
        C_cz / lam * lpNorm (fun x => zeta x * f x) p (volume.restrict Omega) +
          (C_cz / lam * n ^ 2 * Λ + 1) *
            (2 * M₁ * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ +
              M₂ * ‖TauCeti.Wkp.value 2 u‖)

private theorem ball_small_oscillation_s2_step
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C_cz : ℝ≥0} {δ : ℝ} (hCZ : LocalizedCZBound n p C_cz δ)
    {lam Lam Mb Mc R : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (hR : 0 < R)
    {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hcut : ∀ (y : EuclideanSpace ℝ (Fin n)) {r R' : ℝ}, 0 ≤ r → r < R' →
      ∃ ζ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        EqOn ζ 1 (Metric.closedBall y r) ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Metric.closedBall y R' ∧
        (∀ x, ‖∇ ζ x‖ ≤ c₁ / (R' - r)) ∧
        (∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ c₂ / (R' - r) ^ 2))
    (x₀ : EuclideanSpace ℝ (Fin n))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Metric.ball x₀ R)))
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Metric.ball x₀ R)))
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Metric.ball x₀ R)))
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x₀).toQuadraticForm' ξ)
    (ha_bound : ∀ y ∈ Metric.ball x₀ R, ∀ i j, |a y i j| ≤ Lam)
    (ha_osc : ∀ y ∈ Metric.ball x₀ R, ∀ i j, |a y i j - a x₀ i j| ≤ δ * lam)
    (hb_bound : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ R)), ‖b y‖ ≤ Mb)
    (hc_bound : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ R)), |c y| ≤ Mc)
    (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ p 2)
    (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n)))))
    (heq : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ R)),
      ∑ i, ∑ j, a y i j *
        ⟪TauCeti.Wkp.iteratedGradient 1 u y (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ +
        ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) y⟫_ℝ +
        c y * TauCeti.Wkp.value 2 u y = f y)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    let B : ℝ → Opens (EuclideanSpace ℝ (Fin n)) := fun s => ⟨Metric.ball x₀ s, Metric.isOpen_ball⟩
    let u_r := AnalysisBase.Sobolev.wkp_restrictL
      (show B r ≤ B R from Metric.ball_subset_ball hr.2.le) 2 u
    let uρ := AnalysisBase.Sobolev.wkp_restrictL
      (show B ((r + R) / 2) ≤ B R from Metric.ball_subset_ball (by linarith [hr.2])) 2 u
    let K₀ : ℝ := (C_cz : ℝ) / lam
    let K_a : ℝ := K₀ * (n : ℝ) ^ 2 * Lam + 1
    (R - r) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 u_r‖ ≤
      K₀ * R ^ 2 * ‖f‖ +
        2 * (K₀ * Mb * R + 8 * c₁ * K_a) *
          ((R - (r + R) / 2) *
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖) +
        (K₀ * Mc * R ^ 2 + 16 * c₂ * K_a) * ‖TauCeti.Wkp.value 2 u‖ := by
  intro B u_r uρ K₀ K_a
  let ρ : ℝ := (r + R) / 2
  let ρ₁ : ℝ := (r + ρ) / 2
  have hrρ₁ : r < ρ₁ := by dsimp [ρ₁, ρ]; linarith [hr.2]
  have hρ₁ρ : ρ₁ < ρ := by dsimp [ρ₁, ρ]; linarith [hr.2]
  have hρR : ρ < R := by dsimp [ρ]; linarith [hr.2]
  have hRr_pos : 0 < R - r := sub_pos.2 hr.2
  have hRr_le : R - r ≤ R := by linarith [hr.1]
  have hgap₁ : ρ₁ - r = (R - r) / 4 := by dsimp [ρ₁, ρ]; ring
  have hgap₂ : R - ρ = (R - r) / 2 := by dsimp [ρ]; ring
  have hK₀ : 0 ≤ K₀ := div_nonneg C_cz.coe_nonneg hlam.le
  obtain ⟨ζ, hζ, hζ01, hζ_one, hζ_cpt, hζ_ts, hζ_M₁, hζ_M₂⟩ := hcut x₀ hr.1.le hrρ₁
  have hζ_ts_ρ : tsupport ζ ⊆ B ρ := hζ_ts.trans (Metric.closedBall_subset_ball hρ₁ρ)
  have hζ_ts_R : tsupport ζ ⊆ Metric.ball x₀ R :=
    hζ_ts_ρ.trans (Metric.ball_subset_ball hρR.le)
  have hμ_ρR : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (B ρ : Set _) ≤
      volume.restrict (Metric.ball x₀ R) :=
    Measure.restrict_mono (Metric.ball_subset_ball hρR.le) le_rfl
  have ha_meas_ρ : AEStronglyMeasurable a (volume.restrict (B ρ : Set _)) :=
    ha_meas.mono_measure hμ_ρR
  have hb_meas_ρ : AEStronglyMeasurable b (volume.restrict (B ρ : Set _)) :=
    hb_meas.mono_measure hμ_ρR
  have hc_meas_ρ : AEStronglyMeasurable c (volume.restrict (B ρ : Set _)) :=
    hc_meas.mono_measure hμ_ρR
  have hb_bound_ρ : ∀ᵐ y ∂(volume.restrict (B ρ : Set _)), ‖b y‖ ≤ Mb :=
    hb_bound.filter_mono (ae_mono hμ_ρR)
  have hc_bound_ρ : ∀ᵐ y ∂(volume.restrict (B ρ : Set _)), |c y| ≤ Mc :=
    hc_bound.filter_mono (ae_mono hμ_ρR)
  let f_rhs : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    f y - ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) y⟫_ℝ -
      c y * TauCeti.Wkp.value 2 uρ y
  have hf_mem_ρ : MemLp (f : EuclideanSpace ℝ (Fin n) → ℝ) p (volume.restrict (B ρ : Set _)) :=
    (Lp.memLp f).mono_measure hμ_ρR
  have hb_mem_ρ : MemLp (fun y =>
      ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) y⟫_ℝ) p
      (volume.restrict (B ρ : Set _)) := by
    refine (Lp.memLp (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ))).of_le_mul
      (c := Mb) (hb_meas_ρ.inner (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hb_bound_ρ] with y hy
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hc_mem_ρ : MemLp (fun y => c y * TauCeti.Wkp.value 2 uρ y) p
      (volume.restrict (B ρ : Set _)) := by
    refine (Lp.memLp (TauCeti.Wkp.value 2 uρ)).of_le_mul (c := Mc)
      (hc_meas_ρ.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hc_bound_ρ] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hf_rhs_mem : MemLp f_rhs p (volume.restrict (B ρ : Set _)) :=
    (hf_mem_ρ.sub hb_mem_ρ).sub hc_mem_ρ
  let f₀ : Lp ℝ p (volume.restrict (B ρ : Set _)) := hf_rhs_mem.toLp f_rhs
  have hf₀_norm : ‖f₀‖ ≤ ‖f‖ +
      Mb * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
      Mc * ‖TauCeti.Wkp.value 2 u‖ := by
    let hf_ρ : Lp ℝ p (volume.restrict (B ρ : Set _)) :=
      hf_mem_ρ.toLp (f : EuclideanSpace ℝ (Fin n) → ℝ)
    have hf_ρ_norm : ‖hf_ρ‖ ≤ ‖f‖ := by
      dsimp only [hf_ρ]
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hμ_ρR)
    have hf₀_le : ‖f₀‖ ≤ 1 * ‖hf_ρ‖ +
        Mb * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
        Mc * ‖TauCeti.Wkp.value 2 uρ‖ := by
      refine norm_lp_le_sum_three zero_le_one hMb hMc ?_
      filter_upwards [hf_rhs_mem.coeFn_toLp, hf_mem_ρ.coeFn_toLp, hb_bound_ρ, hc_bound_ρ]
        with y hy hyf hyb hyc
      rw [hy]
      dsimp only [f_rhs]
      have h1 : ‖f y‖ = ‖hf_ρ y‖ := by rw [← hyf]
      have h2 : ‖⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) y⟫_ℝ‖ ≤
          Mb * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) y‖ := by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hyb (norm_nonneg _))
      have h3 : ‖c y * TauCeti.Wkp.value 2 uρ y‖ ≤ Mc * ‖TauCeti.Wkp.value 2 uρ y‖ := by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hyc (abs_nonneg _)
      have hsub1 := norm_sub_le
        (f y - ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) y⟫_ℝ)
        (c y * TauCeti.Wkp.value 2 uρ y)
      have hsub2 := norm_sub_le (f y)
        ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) y⟫_ℝ
      linarith [h1, h2, h3, hsub1, hsub2]
    have huρ_val : ‖TauCeti.Wkp.value 2 uρ‖ ≤ ‖TauCeti.Wkp.value 2 u‖ :=
      norm_value_restrictL_le (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) u
    calc ‖f₀‖ ≤ 1 * ‖hf_ρ‖ +
          Mb * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
          Mc * ‖TauCeti.Wkp.value 2 uρ‖ := hf₀_le
      _ ≤ ‖f‖ + Mb * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
          Mc * ‖TauCeti.Wkp.value 2 u‖ := by rw [one_mul]; gcongr
  have hζf₀_norm : lpNorm (fun y => ζ y * f₀ y) p (volume.restrict (B ρ : Set _)) ≤ ‖f₀‖ := by
    rw [← toReal_eLpNorm, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f₀) (eLpNorm_mono_ae ?_ ?_)
    · exact hζ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f₀)
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ01 y).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hζ01 y).2
  have heq_ρ : ∀ᵐ y ∂(volume.restrict (B ρ : Set _)),
      ∑ i, ∑ j, a y i j *
        ⟪TauCeti.Wkp.iteratedGradient 1 uρ y (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f₀ y := by
    have heq' := heq.filter_mono (ae_mono hμ_ρR)
    have hH := TauCeti.Wkp.iteratedGradient_restrictL_ae
      (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) 1 u
    have hG : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ) =ᵐ[
        volume.restrict (B ρ : Set _)]
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) := by
      rw [TauCeti.Wkp.lowerOrder_restrictL
        (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) 1 u]
      exact TauCeti.Wkp.iteratedGradient_restrictL_ae
        (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) 0 _
    have hV := TauCeti.Wkp.value_restrictL_ae
      (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) 2 u
    filter_upwards [heq', hH, hG, hV, hf_rhs_mem.coeFn_toLp] with y hy hyH hyG hyV hyf₀
    rw [hyf₀]
    dsimp only [f_rhs]
    rw [hyH, hyG, hyV]
    linarith
  have hloc := hCZ hlam hA hζ hζ_cpt hζ_ts_ρ (M₁ := 4 * c₁ / (R - r))
    (M₂ := 16 * c₂ / (R - r) ^ 2)
    (fun x => (hζ_M₁ x).trans_eq (by rw [hgap₁]; field_simp [hRr_pos.ne']))
    (fun x => (hζ_M₂ x).trans_eq (by rw [hgap₁]; field_simp [hRr_pos.ne']; ring))
    ha_meas_ρ (le_refl (δ * lam))
    (ae_of_all _ fun y hy => ha_osc y (hζ_ts_R hy)) hLam
    (ae_of_all _ fun y hy => ha_bound y (hζ_ts_R hy)) uρ f₀ heq_ρ
  have hu_r_hess_le : ‖TauCeti.Wkp.iteratedGradient 1 u_r‖ ≤
      lpNorm (fun y => ζ y • TauCeti.Wkp.iteratedGradient 1 uρ y) p
        (volume.restrict (B ρ : Set _)) := by
    have h_mem : MemLp (fun y => ζ y • TauCeti.Wkp.iteratedGradient 1 uρ y) p
        (volume.restrict (B ρ : Set _)) :=
      (hζ.continuous.memLp_top_of_hasCompactSupport hζ_cpt _).smul (Lp.memLp _)
    have hr_u := TauCeti.Wkp.iteratedGradient_restrictL_ae
      (show B r ≤ B R from Metric.ball_subset_ball hr.2.le) 1 u
    have hρ_u := (TauCeti.Wkp.iteratedGradient_restrictL_ae
      (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) 1 u).filter_mono
      (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (hrρ₁.trans hρ₁ρ).le) le_rfl))
    rw [Lp.norm_def, ← toReal_eLpNorm]
    refine ENNReal.toReal_mono h_mem.eLpNorm_ne_top ?_
    calc eLpNorm (TauCeti.Wkp.iteratedGradient 1 u_r) p (volume.restrict (B r : Set _))
        = eLpNorm (fun y => ζ y • TauCeti.Wkp.iteratedGradient 1 uρ y) p
            (volume.restrict (B r : Set _)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [hr_u, hρ_u, ae_restrict_mem Metric.isOpen_ball.measurableSet]
            with y hy1 hy2 hyr
          have hζy : ζ y = 1 := hζ_one (Metric.ball_subset_closedBall hyr)
          rw [hy1, ← hy2, hζy, one_smul]
      _ ≤ eLpNorm (fun y => ζ y • TauCeti.Wkp.iteratedGradient 1 uρ y) p
            (volume.restrict (B ρ : Set _)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono
            (Metric.ball_subset_ball (hrρ₁.trans hρ₁ρ).le) le_rfl)
  have huρ_val : ‖TauCeti.Wkp.value 2 uρ‖ ≤ ‖TauCeti.Wkp.value 2 u‖ :=
    norm_value_restrictL_le (show B ρ ≤ B R from Metric.ball_subset_ball hρR.le) u
  have hRr_sq : (R - r) ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hRr_pos.le hR.le).2 hRr_le
  have h_u_r_le : ‖TauCeti.Wkp.iteratedGradient 1 u_r‖ ≤
      K₀ * (‖f‖ + Mb * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
        Mc * ‖TauCeti.Wkp.value 2 u‖) +
        K_a * (8 * c₁ / (R - r) *
          ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
          16 * c₂ / (R - r) ^ 2 * ‖TauCeti.Wkp.value 2 u‖) := by
    refine hu_r_hess_le.trans (hloc.trans ?_)
    have hterm1 : (C_cz : ℝ) / lam * lpNorm (fun x => ζ x * f₀ x) p (volume.restrict (B ρ)) ≤
        K₀ * (‖f‖ + Mb * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
          Mc * ‖TauCeti.Wkp.value 2 u‖) :=
      mul_le_mul_of_nonneg_left (hζf₀_norm.trans hf₀_norm) hK₀
    have hterm2 : ((C_cz : ℝ) / lam * (n : ℝ) ^ 2 * Lam + 1) *
        (2 * (4 * c₁ / (R - r)) *
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
          (16 * c₂ / (R - r) ^ 2) * ‖TauCeti.Wkp.value 2 uρ‖) ≤
        K_a * (8 * c₁ / (R - r) *
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖ +
          16 * c₂ / (R - r) ^ 2 * ‖TauCeti.Wkp.value 2 u‖) := by
      dsimp only [K_a, K₀]
      have hlin : 2 * (4 * c₁ / (R - r)) = 8 * c₁ / (R - r) := by ring
      rw [hlin]
      gcongr
    exact add_le_add hterm1 hterm2
  have hmul : (R - r) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 u_r‖ ≤
      K₀ * (R - r) ^ 2 * ‖f‖ +
        2 * (K₀ * Mb * (R - r) + 8 * c₁ * K_a) *
          ((R - ρ) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖) +
        (K₀ * Mc * (R - r) ^ 2 + 16 * c₂ * K_a) * ‖TauCeti.Wkp.value 2 u‖ := by
    have hscaled := mul_le_mul_of_nonneg_left h_u_r_le (sq_nonneg (R - r))
    refine hscaled.trans_eq ?_
    rw [hgap₂]
    field_simp [hRr_pos.ne']
    ring
  calc (R - r) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 u_r‖
      ≤ K₀ * (R - r) ^ 2 * ‖f‖ +
          2 * (K₀ * Mb * (R - r) + 8 * c₁ * K_a) *
            ((R - ρ) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖) +
          (K₀ * Mc * (R - r) ^ 2 + 16 * c₂ * K_a) * ‖TauCeti.Wkp.value 2 u‖ := hmul
    _ ≤ K₀ * R ^ 2 * ‖f‖ + 2 * (K₀ * Mb * R + 8 * c₁ * K_a) *
          ((R - (r + R) / 2) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 uρ)‖) +
          (K₀ * Mc * R ^ 2 + 16 * c₂ * K_a) * ‖TauCeti.Wkp.value 2 u‖ := by gcongr

private theorem ball_small_oscillation_w2p_estimate
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {C_cz : ℝ≥0} {δ : ℝ} (_hδ : 0 < δ) (hCZ : LocalizedCZBound n p C_cz δ)
    {lam Lam Mb Mc R : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (hR : 0 < R) :
    ∃ C_ball : ℝ, 0 ≤ C_ball ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n))
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ},
        AEStronglyMeasurable a (volume.restrict (Metric.ball x₀ R)) →
        AEStronglyMeasurable b (volume.restrict (Metric.ball x₀ R)) →
        AEStronglyMeasurable c (volume.restrict (Metric.ball x₀ R)) →
        (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x₀).toQuadraticForm' ξ) →
        (∀ y ∈ Metric.ball x₀ R, ∀ i j, |a y i j| ≤ Lam) →
        (∀ y ∈ Metric.ball x₀ R, ∀ i j, |a y i j - a x₀ i j| ≤ δ * lam) →
        (∀ᵐ y ∂(volume.restrict (Metric.ball x₀ R)), ‖b y‖ ≤ Mb) →
        (∀ᵐ y ∂(volume.restrict (Metric.ball x₀ R)), |c y| ≤ Mc) →
        ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
            ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ p 2)
          (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))))),
          (∀ᵐ y ∂(volume.restrict (Metric.ball x₀ R)),
            ∑ i, ∑ j, a y i j *
              ⟪TauCeti.Wkp.iteratedGradient 1 u y (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ +
              ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) y⟫_ℝ +
              c y * TauCeti.Wkp.value 2 u y = f y) →
          let B_half : Opens (EuclideanSpace ℝ (Fin n)) :=
            ⟨Metric.ball x₀ (R / 2), Metric.isOpen_ball⟩
          let u_half := AnalysisBase.Sobolev.wkp_restrictL
            (show B_half ≤ (⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ : Opens _) from
              Metric.ball_subset_ball (half_lt_self hR).le) 2 u
          ‖TauCeti.Wkp.iteratedGradient 1 u_half‖ ≤ C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) ∧
          ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_half)‖ ≤
            C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcut⟩ := exists_quadratic_ball_cutoff (n := n)
  let K₀ : ℝ := (C_cz : ℝ) / lam
  let K_a : ℝ := K₀ * (n : ℝ) ^ 2 * Lam + 1
  let A₁ : ℝ := 2 * (K₀ * Mb * R + 8 * c₁ * K_a)
  let B₀ : ℝ := K₀ * Mc * R ^ 2 + 16 * c₂ * K_a
  let τ : ℝ := 1 / (16 * A₁ + 32 * c₁ + 1)
  have hK₀ : 0 ≤ K₀ := div_nonneg C_cz.coe_nonneg hlam.le
  have hK_a : 0 ≤ K_a := by dsimp [K_a]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : 32 * c₁ * τ ≤ 1 := by
    dsimp [τ]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hτA₁ : 8 * τ * A₁ ≤ 1 / 2 := by
    dsimp [τ]
    rw [mul_right_comm, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  let C_grad : ℝ := 32 * c₂ * τ + 2 * (n : ℝ) ^ 2 / τ
  have hC_grad : 0 ≤ C_grad := by dsimp [C_grad]; positivity
  let C_S2_f : ℝ := 2 * K₀ * R ^ 2
  let C_S2_u : ℝ := 2 * (A₁ * C_grad + B₀)
  have hC_S2_f : 0 ≤ C_S2_f := by dsimp [C_S2_f]; positivity
  have hC_S2_u : 0 ≤ C_S2_u := by dsimp [C_S2_u]; positivity
  let C_S2 : ℝ := max C_S2_f C_S2_u
  have hC_S2 : 0 ≤ C_S2 := le_max_of_le_left hC_S2_f
  let C_S1 : ℝ := 8 * τ * C_S2 + C_grad
  have hC_S1 : 0 ≤ C_S1 := by dsimp [C_S1]; positivity
  let C_ball : ℝ := max (4 / R ^ 2 * C_S2) (2 / R * C_S1)
  have hC_ball : 0 ≤ C_ball := le_max_of_le_left (by positivity)
  refine ⟨C_ball, hC_ball, fun x₀ {a b c} ha_meas hb_meas hc_meas hA
      ha_bound ha_osc hb_bound hc_bound u f heq => ?_⟩
  let B : ℝ → Opens (EuclideanSpace ℝ (Fin n)) := fun r => ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let u_sub (r : ℝ) (hr : r ≤ R) :=
    AnalysisBase.Sobolev.wkp_restrictL
      (show B r ≤ B R from Metric.ball_subset_ball hr) 2 u
  let g₁ : ℝ → ℝ := fun r => if hr : r ≤ R then
    (R - r) * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (u_sub r hr))‖ else 0
  let g₂ : ℝ → ℝ := fun r => if hr : r ≤ R then
    (R - r) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 (u_sub r hr)‖ else 0
  let S₁ := sSup (g₁ '' Ioo 0 R)
  let S₂ := sSup (g₂ '' Ioo 0 R)
  have hg₁_bdd : BddAbove (g₁ '' Ioo 0 R) := by
    refine ⟨R * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    simp only [g₁, dite_eq_left hr.2.le]
    have hle : R - r ≤ R := by linarith [hr.1]
    exact mul_le_mul hle
      (norm_grad_restrictL_le (show B r ≤ B R from Metric.ball_subset_ball hr.2.le) u)
      (norm_nonneg _) hR.le
  have hg₂_ne : (g₂ '' Ioo 0 R).Nonempty := ⟨g₂ (R / 2), R / 2, ⟨half_pos hR, half_lt_self hR⟩, rfl⟩
  have hg₂_bdd : BddAbove (g₂ '' Ioo 0 R) := by
    refine ⟨R ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 u‖, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    simp only [g₂, dite_eq_left hr.2.le]
    have hRr : 0 ≤ R - r := by linarith [hr.2]
    have hle : (R - r) ^ 2 ≤ R ^ 2 := by nlinarith [hr.1]
    exact mul_le_mul hle
      (norm_hess_restrictL_le (show B r ≤ B R from Metric.ball_subset_ball hr.2.le) u)
      (norm_nonneg _) (sq_nonneg R)
  have hS₂0 : 0 ≤ S₂ := by
    have hmem : g₂ (R / 2) ∈ g₂ '' Ioo 0 R := ⟨R / 2, ⟨half_pos hR, half_lt_self hR⟩, rfl⟩
    have h0 : 0 ≤ g₂ (R / 2) := by
      simp only [g₂, dite_eq_left (half_lt_self hR).le]
      exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
    exact h0.trans (le_csSup hg₂_bdd hmem)
  have hS₁_bound : S₁ ≤ 8 * τ * S₂ + C_grad * ‖TauCeti.Wkp.value 2 u‖ :=
    ball_weighted_gradient_interpolation hp_top x₀ hR u hc₁ hc₂ hcut hτ hτ₁
  have hS₂_step : S₂ ≤ K₀ * R ^ 2 * ‖f‖ + A₁ * S₁ + B₀ * ‖TauCeti.Wkp.value 2 u‖ := by
    refine csSup_le hg₂_ne ?_
    rintro _ ⟨r, hr, rfl⟩
    simp only [g₂, dite_eq_left hr.2.le]
    let ρ : ℝ := (r + R) / 2
    have hρR : ρ < R := by dsimp [ρ]; linarith [hr.2]
    have hρ_mem : ρ ∈ Ioo 0 R := ⟨by dsimp [ρ]; linarith [hr.1, hr.2], hρR⟩
    have hstep := ball_small_oscillation_s2_step hCZ hlam hLam hMb hMc hR hc₂ hcut
      x₀ ha_meas hb_meas hc_meas hA ha_bound ha_osc hb_bound hc_bound u f heq hr
    dsimp only at hstep
    have hgrad_ρ : (R - ρ) *
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (u_sub ρ hρR.le))‖ ≤ S₁ :=
      le_csSup hg₁_bdd ⟨ρ, hρ_mem, by simp [g₁, dite_eq_left hρR.le, u_sub]⟩
    calc (R - r) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 (u_sub r hr.2.le)‖
        ≤ K₀ * R ^ 2 * ‖f‖ + 2 * (K₀ * Mb * R + 8 * c₁ * K_a) * ((R - ρ) *
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (u_sub ρ hρR.le))‖) +
            (K₀ * Mc * R ^ 2 + 16 * c₂ * K_a) * ‖TauCeti.Wkp.value 2 u‖ := hstep
      _ ≤ K₀ * R ^ 2 * ‖f‖ + 2 * (K₀ * Mb * R + 8 * c₁ * K_a) * S₁ +
            (K₀ * Mc * R ^ 2 + 16 * c₂ * K_a) * ‖TauCeti.Wkp.value 2 u‖ := by gcongr
      _ = K₀ * R ^ 2 * ‖f‖ + A₁ * S₁ + B₀ * ‖TauCeti.Wkp.value 2 u‖ := rfl
  -- Absorb `S₁` into `S₂`.
  have hS₂_absorb : S₂ ≤ C_S2 * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
    have hcomb : S₂ ≤ K₀ * R ^ 2 * ‖f‖ + (8 * τ * A₁) * S₂ +
        (A₁ * C_grad + B₀) * ‖TauCeti.Wkp.value 2 u‖ := by
      calc S₂ ≤ K₀ * R ^ 2 * ‖f‖ + A₁ * S₁ + B₀ * ‖TauCeti.Wkp.value 2 u‖ := hS₂_step
        _ ≤ K₀ * R ^ 2 * ‖f‖ + A₁ * (8 * τ * S₂ + C_grad * ‖TauCeti.Wkp.value 2 u‖) +
            B₀ * ‖TauCeti.Wkp.value 2 u‖ := by gcongr
        _ = K₀ * R ^ 2 * ‖f‖ + (8 * τ * A₁) * S₂ +
            (A₁ * C_grad + B₀) * ‖TauCeti.Wkp.value 2 u‖ := by ring
    have hhalf : (8 * τ * A₁) * S₂ ≤ 1 / 2 * S₂ := mul_le_mul_of_nonneg_right hτA₁ hS₂0
    have hS₂_le : S₂ ≤ C_S2_f * ‖f‖ + C_S2_u * ‖TauCeti.Wkp.value 2 u‖ := by
      dsimp only [C_S2_f, C_S2_u]
      linarith
    have h1 : C_S2_f * ‖f‖ ≤ C_S2 * ‖f‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 : C_S2_u * ‖TauCeti.Wkp.value 2 u‖ ≤ C_S2 * ‖TauCeti.Wkp.value 2 u‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  have hS₁_final : S₁ ≤ C_S1 * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
    calc S₁ ≤ 8 * τ * S₂ + C_grad * ‖TauCeti.Wkp.value 2 u‖ := hS₁_bound
      _ ≤ 8 * τ * (C_S2 * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖)) +
          C_grad * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
        gcongr
        linarith [norm_nonneg f]
      _ = C_S1 * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by dsimp [C_S1]; ring
  have hr_half : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have hgap_half : R - R / 2 = R / 2 := by ring
  have h_hess_half : ‖TauCeti.Wkp.iteratedGradient 1 (u_sub (R / 2) hr_half.2.le)‖ ≤
      C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
    have hg : (R / 2) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 (u_sub (R / 2) hr_half.2.le)‖ ≤ S₂ := by
      calc (R / 2) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 (u_sub (R / 2) hr_half.2.le)‖
          = (R - R / 2) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 (u_sub (R / 2) hr_half.2.le)‖ := by
            rw [hgap_half]
        _ ≤ S₂ := le_csSup hg₂_bdd ⟨R / 2, hr_half, by simp [g₂, dite_eq_left hr_half.2.le, u_sub]⟩
    calc ‖TauCeti.Wkp.iteratedGradient 1 (u_sub (R / 2) hr_half.2.le)‖
        = 4 / R ^ 2 * ((R / 2) ^ 2 *
            ‖TauCeti.Wkp.iteratedGradient 1 (u_sub (R / 2) hr_half.2.le)‖) := by
          field_simp [hR.ne']
          ring
      _ ≤ 4 / R ^ 2 * S₂ := by gcongr
      _ ≤ 4 / R ^ 2 * (C_S2 * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖)) := by gcongr
      _ = (4 / R ^ 2 * C_S2) * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by ring
      _ ≤ C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
        gcongr
        exact le_max_left _ _
  have h_grad_half :
      ‖TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (u_sub (R / 2) hr_half.2.le))‖ ≤
        C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
    have hg : (R / 2) * ‖TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 (u_sub (R / 2) hr_half.2.le))‖ ≤ S₁ := by
      calc (R / 2) * ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (u_sub (R / 2) hr_half.2.le))‖
          = (R - R / 2) * ‖TauCeti.Wkp.iteratedGradient 0
              (TauCeti.Wkp.lowerOrder 1 (u_sub (R / 2) hr_half.2.le))‖ := by rw [hgap_half]
        _ ≤ S₁ := le_csSup hg₁_bdd ⟨R / 2, hr_half, by simp [g₁, dite_eq_left hr_half.2.le, u_sub]⟩
    calc ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (u_sub (R / 2) hr_half.2.le))‖
        = 2 / R * ((R / 2) * ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (u_sub (R / 2) hr_half.2.le))‖) := by
          field_simp [hR.ne']
      _ ≤ 2 / R * S₁ := by gcongr
      _ ≤ 2 / R * (C_S1 * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖)) := by gcongr
      _ = (2 / R * C_S1) * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by ring
      _ ≤ C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
        gcongr
        exact le_max_right _ _
  exact ⟨h_hess_half, h_grad_half⟩

/-! ### Finite covering assembly -/

private theorem interior_w2p_estimate_of_small_oscillation_radius
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {Omega Omega' : Opens (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))))
    (hsub : closure (Omega' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {C_cz : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hCZ : LocalizedCZBound n p C_cz δ)
    {lam Lam Mb Mc R : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (hR : 0 < R)
    (hR_thick : Metric.thickening R (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ},
        AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ x ∈ closure (Omega' : Set (EuclideanSpace ℝ (Fin n))),
          ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
        (∀ x ∈ closure (Omega' : Set (EuclideanSpace ℝ (Fin n))),
          ∀ y ∈ Metric.ball x R, ∀ i j, |a y i j| ≤ Lam) →
        (∀ x ∈ closure (Omega' : Set (EuclideanSpace ℝ (Fin n))),
          ∀ y ∈ Metric.ball x R, ∀ i j, |a y i j - a x i j| ≤ δ * lam) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ Mc) →
        ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
          (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
          (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
            ∑ i, ∑ j, a x i j *
              ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ +
              ⟪b x, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ +
              c x * TauCeti.Wkp.value 2 u x = f x) →
          ‖AnalysisBase.Sobolev.wkp_restrictL (subset_closure.trans hsub) 2 u‖ ≤
            C * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
  obtain ⟨C_ball, hC_ball, hball⟩ :=
    ball_small_oscillation_w2p_estimate hp_top hδ hCZ hlam hLam hMb hMc hR
  obtain ⟨F, hF_mem, hF_cov⟩ :=
    hK.elim_nhds_subcover (fun x => Metric.ball x (R / 2))
      fun x _ => Metric.ball_mem_nhds x (half_pos hR)
  refine ⟨1 + 2 * (F.card : ℝ) * C_ball, by positivity,
    fun {a b c} ha_meas hb_meas hc_meas ha_ellip ha_bound ha_osc hb_bound hc_bound u f heq => ?_⟩
  let u' := AnalysisBase.Sobolev.wkp_restrictL (subset_closure.trans hsub) 2 u
  let B_R : EuclideanSpace ℝ (Fin n) → Opens (EuclideanSpace ℝ (Fin n)) :=
    fun x => ⟨Metric.ball x R, Metric.isOpen_ball⟩
  let B_half : EuclideanSpace ℝ (Fin n) → Opens (EuclideanSpace ℝ (Fin n)) :=
    fun x => ⟨Metric.ball x (R / 2), Metric.isOpen_ball⟩
  have hBR_sub : ∀ x ∈ F, B_R x ≤ Omega := fun x hx => fun y hy =>
    hR_thick (Metric.mem_thickening_iff.mpr ⟨x, hF_mem x hx, Metric.mem_ball.mp hy⟩)
  have hBhalf_sub : ∀ x ∈ F, B_half x ≤ Omega := fun x hx =>
    (Metric.ball_subset_ball (half_lt_self hR).le).trans (hBR_sub x hx)
  have hcov' : (Omega' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ x ∈ F, (B_half x : Set (EuclideanSpace ℝ (Fin n))) :=
    subset_closure.trans hF_cov
  have hball_est : ∀ x ∈ F,
      (eLpNorm (TauCeti.Wkp.iteratedGradient 1 u) p (volume.restrict (B_half x))).toReal ≤
        C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) ∧
      (eLpNorm (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) p
          (volume.restrict (B_half x))).toReal ≤
        C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := fun x hx => by
    have hμ_x : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball x R) ≤
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
      Measure.restrict_mono (hBR_sub x hx) le_rfl
    let ux := AnalysisBase.Sobolev.wkp_restrictL (hBR_sub x hx) 2 u
    let fx : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (B_R x)) :=
      ((Lp.memLp f).mono_measure hμ_x).toLp f
    have hfx_norm : ‖fx‖ ≤ ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hμ_x)
    have hux_val_norm : ‖TauCeti.Wkp.value 2 ux‖ ≤ ‖TauCeti.Wkp.value 2 u‖ :=
      norm_value_restrictL_le (hBR_sub x hx) u
    have heq_x : ∀ᵐ y ∂(volume.restrict (Metric.ball x R)),
        ∑ i, ∑ j, a y i j *
          ⟪TauCeti.Wkp.iteratedGradient 1 ux y (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b y, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 ux) y⟫_ℝ +
          c y * TauCeti.Wkp.value 2 ux y = fx y := by
      have heq' := heq.filter_mono (ae_mono hμ_x)
      have hH := TauCeti.Wkp.iteratedGradient_restrictL_ae (hBR_sub x hx) 1 u
      have hG : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 ux) =ᵐ[
          volume.restrict (B_R x : Set _)]
          TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) := by
        rw [TauCeti.Wkp.lowerOrder_restrictL (hBR_sub x hx) 1 u]
        exact TauCeti.Wkp.iteratedGradient_restrictL_ae (hBR_sub x hx) 0 _
      have hV := TauCeti.Wkp.value_restrictL_ae (hBR_sub x hx) 2 u
      have hfx := ((Lp.memLp f).mono_measure hμ_x).coeFn_toLp
      filter_upwards [heq', hH, hG, hV, hfx] with y hy hyH hyG hyV hyfx
      rw [hyH, hyG, hyV, hyfx]
      exact hy
    have hbx := hball x (ha_meas.mono_measure hμ_x) (hb_meas.mono_measure hμ_x)
      (hc_meas.mono_measure hμ_x) (ha_ellip x (hF_mem x hx))
      (ha_bound x (hF_mem x hx)) (ha_osc x (hF_mem x hx))
      (hb_bound.filter_mono (ae_mono hμ_x)) (hc_bound.filter_mono (ae_mono hμ_x)) ux fx heq_x
    dsimp only at hbx
    let u_half := AnalysisBase.Sobolev.wkp_restrictL
      (show B_half x ≤ B_R x from Metric.ball_subset_ball (half_lt_self hR).le) 2 ux
    have hu_half_eq : u_half = AnalysisBase.Sobolev.wkp_restrictL (hBhalf_sub x hx) 2 u :=
      TauCeti.Wkp.restrictL_restrictL (hBR_sub x hx)
        (show B_half x ≤ B_R x from Metric.ball_subset_ball (half_lt_self hR).le) 2 u
    have h_hess_eq : (eLpNorm (TauCeti.Wkp.iteratedGradient 1 u) p
        (volume.restrict (B_half x))).toReal = ‖TauCeti.Wkp.iteratedGradient 1 u_half‖ := by
      rw [hu_half_eq, Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_ae (TauCeti.Wkp.iteratedGradient_restrictL_ae (hBhalf_sub x hx) 1 u).symm)
    have h_grad_eq : (eLpNorm (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) p
        (volume.restrict (B_half x))).toReal =
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u_half)‖ := by
      rw [hu_half_eq, Lp.norm_def]
      have hG : TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (AnalysisBase.Sobolev.wkp_restrictL (hBhalf_sub x hx) 2 u)) =ᵐ[
          volume.restrict (B_half x)]
          TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) := by
        rw [TauCeti.Wkp.lowerOrder_restrictL (hBhalf_sub x hx) 1 u]
        exact TauCeti.Wkp.iteratedGradient_restrictL_ae (hBhalf_sub x hx) 0 _
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hG.symm)
    rw [h_hess_eq, h_grad_eq]
    exact ⟨hbx.1.trans (mul_le_mul_of_nonneg_left (add_le_add hfx_norm hux_val_norm) hC_ball),
      hbx.2.trans (mul_le_mul_of_nonneg_left (add_le_add hfx_norm hux_val_norm) hC_ball)⟩
  have hval_u' : ‖TauCeti.Wkp.value 2 u'‖ ≤ ‖TauCeti.Wkp.value 2 u‖ :=
    norm_value_restrictL_le (subset_closure.trans hsub) u
  have hgrad_u' : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u')‖ ≤
      (F.card : ℝ) * C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
    have hG : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u') =ᵐ[
        volume.restrict (Omega' : Set _)]
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) := by
      dsimp only [u']
      rw [TauCeti.Wkp.lowerOrder_restrictL (subset_closure.trans hsub) 1 u]
      exact TauCeti.Wkp.iteratedGradient_restrictL_ae (subset_closure.trans hsub) 0 _
    calc ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u')‖
        = (eLpNorm (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) p
            (volume.restrict (Omega' : Set _))).toReal := by
          rw [Lp.norm_def]
          exact congrArg ENNReal.toReal (eLpNorm_congr_ae hG)
      _ ≤ ∑ x ∈ F, (eLpNorm (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) p
            (volume.restrict (B_half x))).toReal :=
          norm_lp_restrict_le_sum_of_subset_iUnion (subset_closure.trans hsub) hBhalf_sub hcov'
            Fact.out _
      _ ≤ ∑ _x ∈ F, C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) :=
          Finset.sum_le_sum fun x hx => (hball_est x hx).2
      _ = (F.card : ℝ) * C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hhess_u' : ‖TauCeti.Wkp.iteratedGradient 1 u'‖ ≤
      (F.card : ℝ) * C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
    calc ‖TauCeti.Wkp.iteratedGradient 1 u'‖
        = (eLpNorm (TauCeti.Wkp.iteratedGradient 1 u) p
            (volume.restrict (Omega' : Set _))).toReal := by
          rw [Lp.norm_def]
          exact congrArg ENNReal.toReal
            (eLpNorm_congr_ae
              (TauCeti.Wkp.iteratedGradient_restrictL_ae (subset_closure.trans hsub) 1 u))
      _ ≤ ∑ x ∈ F, (eLpNorm (TauCeti.Wkp.iteratedGradient 1 u) p
            (volume.restrict (B_half x))).toReal :=
          norm_lp_restrict_le_sum_of_subset_iUnion (subset_closure.trans hsub) hBhalf_sub hcov'
            Fact.out _
      _ ≤ ∑ _x ∈ F, C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) :=
          Finset.sum_le_sum fun x hx => (hball_est x hx).1
      _ = (F.card : ℝ) * C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc ‖u'‖
      ≤ ‖TauCeti.Wkp.value 2 u'‖ +
          ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u')‖ +
          ‖TauCeti.Wkp.iteratedGradient 1 u'‖ := norm_w2p_le_sum u'
    _ ≤ ‖TauCeti.Wkp.value 2 u‖ +
          (F.card : ℝ) * C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) +
          (F.card : ℝ) * C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
        exact add_le_add (add_le_add hval_u' hgrad_u') hhess_u'
    _ ≤ (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) +
          2 * (F.card : ℝ) * C_ball * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
        linarith [norm_nonneg f]
    _ = (1 + 2 * (F.card : ℝ) * C_ball) * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by ring

/-! ### Main interior `W^{2,p}` theorems (Gilbarg–Trudinger, Theorem 9.11) -/

/-- **Uniform interior `W^{2,p}` estimate for nondivergence elliptic equations**
(Gilbarg–Trudinger, Theorem 9.11, p. 235). For `n ≥ 3`, `1 < p < ∞`, an open set `Ω ⊆ ℝⁿ`,
an interior subdomain `Ω' ⋐ Ω`, ellipticity lower bound `λ > 0`, coefficient bound `Λ ≥ 0`,
lower-order bounds `M_b, M_c ≥ 0`, and modulus of continuity `ω` (`ω(t) → 0` as `t → 0⁺`), there
is a constant `C ≥ 0` depending only on `n, p, λ, Λ, ω, M_b, M_c, Ω', Ω` such that every
`u ∈ W^{2,p}(Ω)` solving `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u = f` a.e. obeys
`‖u‖_{W^{2,p}(Ω')} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem interior_w2p_estimate_of_modulus
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega Omega' : Opens (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))))
    (hsub : closure (Omega' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {lam Lam Mb Mc : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    {modCont : ℝ → ℝ} (hmod : Filter.Tendsto modCont (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ},
        AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ∀ i j, |a x i j| ≤ Lam) →
        (∀ x ∈ closure (Omega' : Set (EuclideanSpace ℝ (Fin n))),
          ∀ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
            ∀ i j, |a x i j - a y i j| ≤ modCont (dist x y)) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ Mc) →
        ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
          (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
          (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
            ∑ i, ∑ j, a x i j *
              ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ +
              ⟪b x, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ +
              c x * TauCeti.Wkp.value 2 u x = f x) →
          ‖AnalysisBase.Sobolev.wkp_restrictL (subset_closure.trans hsub) 2 u‖ ≤
            C * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
  obtain ⟨C_cz, δ, hδ, hCZ⟩ := calderon_zygmund_hessian_localized_w2p (n := n) (p := p) hn hp hp_top
  obtain ⟨R₁, hR₁, hthick₁⟩ := hK.exists_thickening_subset_open Omega.isOpen hsub
  obtain ⟨R₂, hR₂, hmod_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hmod (δ * lam) (mul_pos hδ hlam)
  let R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hthick : Metric.thickening R (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.thickening_mono (min_le_left _ _) _).trans hthick₁
  obtain ⟨C, hC, hbase⟩ := interior_w2p_estimate_of_small_oscillation_radius hp_top hK hsub hδ
    hCZ hlam hLam hMb hMc hR hthick
  refine ⟨C, hC, fun {a b c} ha_m hb_m hc_m ha_el ha_bd ha_mod hb_bd hc_bd u f heq => ?_⟩
  refine hbase ha_m hb_m hc_m (fun x hx => ha_el x (hsub hx))
    (fun x hx y hy i j => ?_) (fun x hx y hy i j => ?_) hb_bd hc_bd u f heq
  · have hyΩ : y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
      hthick (Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_comm] using hy⟩)
    exact ha_bd y hyΩ i j
  · have hyΩ : y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
      hthick (Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_comm] using hy⟩)
    have hdist : dist (dist x y) 0 < R₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
      exact (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, abs_zero]
      positivity
    have hmod_bd := hmod_lt (mem_Ioi.2 (dist_pos.2 hxy)) hdist
    rw [Real.dist_eq, sub_zero] at hmod_bd
    rw [abs_sub_comm]
    exact ((ha_mod x hx y hyΩ i j).trans (le_abs_self _)).trans hmod_bd.le

/-- **Interior `W^{2,p}` estimate for nondivergence elliptic equations with continuous leading
coefficients** (Gilbarg–Trudinger, Theorem 9.11, p. 235). For `n ≥ 3`, `1 < p < ∞`, an open set
`Ω ⊆ ℝⁿ`, an interior subdomain `Ω' ⋐ Ω`, continuous leading coefficients `a` on `Ω` with uniform
lower ellipticity `λ > 0`, and essentially bounded measurable lower-order coefficients
`‖b‖_{L^∞(Ω)} ≤ M_b` and `‖c‖_{L^∞(Ω)} ≤ M_c`, there is a constant `C ≥ 0` depending only on
`n, p, λ, a, M_b, M_c, Ω', Ω` such that every `u ∈ W^{2,p}(Ω)` solving
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u = f` a.e. obeys
`‖u‖_{W^{2,p}(Ω')} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem interior_w2p_estimate_of_continuousOn
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega Omega' : Opens (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))))
    (hsub : closure (Omega' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam Mb Mc : ℝ} (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (ha_cont : ContinuousOn a (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (ha_ellip : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ},
        AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ Mc) →
        ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
          (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
          (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
            ∑ i, ∑ j, a x i j *
              ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ +
              ⟪b x, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ +
              c x * TauCeti.Wkp.value 2 u x = f x) →
          ‖AnalysisBase.Sobolev.wkp_restrictL (subset_closure.trans hsub) 2 u‖ ≤
            C * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
  obtain ⟨C_cz, δ, hδ, hCZ⟩ := calderon_zygmund_hessian_localized_w2p (n := n) (p := p) hn hp hp_top
  obtain ⟨δ₁, hδ₁, hcthick₁⟩ := hK.exists_cthickening_subset_open Omega.isOpen hsub
  obtain ⟨δ₂, hδ₂, hcthick₂⟩ := hK.exists_isCompact_cthickening
  let R₁ : ℝ := min δ₁ δ₂
  have hR₁ : 0 < R₁ := lt_min hδ₁ hδ₂
  let L : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.cthickening R₁ (closure (Omega' : Set (EuclideanSpace ℝ (Fin n))))
  have hL_sub : L ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.cthickening_mono (min_le_left _ _) _).trans hcthick₁
  have hL_compact : IsCompact L :=
    hcthick₂.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right _ _) _)
  have ha_elem_cont : ∀ i j : Fin n, ContinuousOn (fun y => a y i j) L := fun i j =>
    ((continuous_id.matrix_elem i j).comp_continuousOn ha_cont).mono hL_sub
  have ha_bdd_ij : ∀ i j : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ L, |a y i j| ≤ M := fun i j => by
    obtain ⟨M, hM⟩ := hL_compact.bddAbove_image (ha_elem_cont i j).abs
    exact ⟨max 0 M, le_max_left _ _, fun y hy => (hM ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
  choose M hM0 hM using ha_bdd_ij
  have ha_uc_ij : ∀ i j : Fin n, ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ L, ∀ y ∈ L, dist x y < r → |a y i j - a x i j| < δ * lam := fun i j => by
    have huc := Metric.uniformContinuousOn_iff.mp
      (hL_compact.uniformContinuousOn_of_continuous (ha_elem_cont i j))
    obtain ⟨r, hr, hdist⟩ := huc (δ * lam) (mul_pos hδ hlam)
    exact ⟨r, hr, fun x hx y hy hxy => by
      simpa [Real.dist_eq] using hdist y hy x hx (by simpa [dist_comm] using hxy)⟩
  choose r hr_pos hr_uc using ha_uc_ij
  let i₀ : Fin n := ⟨0, by omega⟩
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i₀, i₀), Finset.mem_univ _⟩
  let Lam : ℝ := Finset.univ.sup' hne (fun q : Fin n × Fin n => M q.1 q.2)
  have hLam : 0 ≤ Lam := (hM0 i₀ i₀).trans (Finset.le_sup' (fun q : Fin n × Fin n => M q.1 q.2)
    (Finset.mem_univ (i₀, i₀)))
  let R₂ : ℝ := Finset.univ.inf' hne (fun q : Fin n × Fin n => r q.1 q.2)
  have hR₂ : 0 < R₂ := (Finset.lt_inf'_iff hne).2 fun q _ => hr_pos q.1 q.2
  let R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hthick_L : Metric.thickening R (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))) ⊆ L :=
    (Metric.thickening_mono (min_le_left _ _) _).trans (Metric.thickening_subset_cthickening _ _)
  have hthick_Omega :
      Metric.thickening R (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))) ⊆
        (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    hthick_L.trans hL_sub
  have ha_meas :
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hsum : a = fun y => ∑ i : Fin n, ∑ j : Fin n, a y i j • Matrix.single i j (1 : ℝ) := by
      funext y
      conv_lhs => rw [Matrix.matrix_eq_sum_single (a y)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ext r s
      by_cases hr : r = i <;> by_cases hs : s = j <;> simp [Matrix.single, hr, hs]
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    have hij : AEStronglyMeasurable (fun y => a y i j)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
      ((continuous_id.matrix_elem i j).comp_continuousOn ha_cont).aestronglyMeasurable
        Omega.isOpen.measurableSet
    exact continuous_smul.comp_aestronglyMeasurable (hij.prodMk aestronglyMeasurable_const)
  obtain ⟨C, hC, hbase⟩ := interior_w2p_estimate_of_small_oscillation_radius hp_top hK hsub hδ
    hCZ hlam hLam hMb hMc hR hthick_Omega
  refine ⟨C, hC, fun {b c} hb_m hc_m hb_bd hc_bd u f heq => ?_⟩
  refine hbase ha_meas hb_m hc_m (fun x hx => ha_ellip x (hsub hx))
    (fun x hx y hy i j => ?_) (fun x hx y hy i j => ?_) hb_bd hc_bd u f heq
  · have hyL : y ∈ L := hthick_L
      (Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_comm] using hy⟩)
    exact (hM i j y hyL).trans
      (Finset.le_sup' (fun q : Fin n × Fin n => M q.1 q.2) (Finset.mem_univ (i, j)))
  · have hxL : x ∈ L := Metric.self_subset_cthickening _ hx
    have hyL : y ∈ L := hthick_L
      (Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_comm] using hy⟩)
    have hdist : dist x y < r i j := by
      rw [dist_comm]
      exact (Metric.mem_ball.mp hy).trans_le
        ((min_le_right R₁ R₂).trans
          (Finset.inf'_le (fun q : Fin n × Fin n => r q.1 q.2) (Finset.mem_univ (i, j))))
    exact (hr_uc i j x hxL y hyL hdist).le

end PDEBase.Elliptic
