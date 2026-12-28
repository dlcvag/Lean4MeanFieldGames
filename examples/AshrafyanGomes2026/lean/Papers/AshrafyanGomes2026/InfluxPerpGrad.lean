/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Influx
import Papers.AshrafyanGomes2026.DenseReduction

/-!
# The limit of Lemma 3.1 for the dense velocity `D^⊥ψ`

Section 4.2, lines 645–648 of the revision of 21 December 2026 of `main_lipschitz_final.tex`:
for `m ≡ 1` and `v = D^⊥ψ = (ψ_y, -ψ_x)` with `ψ ∈ C²(Ω)`, the limit
`F_r(x) / (π r²) → m(x)/π ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ` holds without Assumption A1.
The proof follows the paper: `v` is differentiable at `x`, so
`v(x + r e) - v(x) - Dv(x)(r e) = o(r)` uniformly in the direction `e = e(θ)`; the map
`s ↦ s⁺` is 1-Lipschitz; `m = 1` on the circle once `r` is small; hence
`F_r(x) = r² ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ + o(r²)`.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace InfluxPerpGrad

open Set Metric

/-- Where `m = 1` on the circle `∂B_r(x)`, the influx drops its weight `m`. -/
theorem influx_eq_of_eq_one {m : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} {r : ℝ}
    (hm : ∀ θ, m (x + r • ePlane θ) = 1) :
    influx m v x r = ∫ θ in (0 : ℝ)..2 * π,
      max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r := by
  unfold influx
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [hm θ, one_mul]

/-- If `‖v(x + r e(θ)) - v(x) - Dv(x)(r e(θ))‖ ≤ η r` for every `θ`, then the unweighted
influx differs from `r² ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ` by at most `2 η r² · 2π`. -/
theorem abs_integral_sub_le {v : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} {r η : ℝ} (hr : 0 < r)
    (hc : Continuous fun θ => v (x + r • ePlane θ))
    (hv : ∀ θ, ‖v (x + r • ePlane θ) - v x - fderiv ℝ v x (r • ePlane θ)‖ ≤ η * r) :
    |(∫ θ in (0 : ℝ)..2 * π,
      max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r) -
      r ^ 2 * influxDensity v x| ≤ 2 * η * r ^ 2 * (2 * π) := by
  have hpt : ∀ θ, |max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r -
      r ^ 2 * max (-dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)) 0| ≤ 2 * η * r ^ 2 := by
    intro θ
    set t := dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)
    set s := -dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)
    have e1 : s - -(r * t) =
        -dotPlane (v (x + r • ePlane θ) - v x - fderiv ℝ v x (r • ePlane θ)) (ePlane θ) := by
      simp only [s, t, dotPlane_sub, map_smul, dotPlane_smul]; ring
    have e2 : r * max (-t) 0 = max (-(r * t)) 0 := by
      rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_neg]
    have hs : |max s 0 - max (-(r * t)) 0| ≤ 2 * (η * r) := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [e1, abs_neg]
      exact (abs_dotPlane_ePlane_le _ θ).trans
        (mul_le_mul_of_nonneg_left (hv θ) (by norm_num))
    have e3 : max s 0 * r - r ^ 2 * max (-t) 0 = r * (max s 0 - max (-(r * t)) 0) := by
      rw [← e2]; ring
    rw [e3, abs_mul, abs_of_pos hr]
    calc r * |max s 0 - max (-(r * t)) 0| ≤ r * (2 * (η * r)) := by gcongr
      _ = 2 * η * r ^ 2 := by ring
  have hcf : Continuous fun θ =>
      max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r := by
    have : Continuous fun θ => dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ) :=
      continuous_dotPlane.comp ((hc.sub continuous_const).prodMk continuous_ePlane)
    exact (this.neg.max continuous_const).mul continuous_const
  have hcg : Continuous fun θ => max (-dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)) 0 := by
    have : Continuous fun θ => dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ) :=
      continuous_dotPlane.comp
        (((fderiv ℝ v x).continuous.comp continuous_ePlane).prodMk continuous_ePlane)
    exact this.neg.max continuous_const
  have e4 : (∫ θ in (0 : ℝ)..2 * π,
      max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r) -
      r ^ 2 * influxDensity v x =
      ∫ θ in (0 : ℝ)..2 * π, (max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r -
        r ^ 2 * max (-dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)) 0) := by
    rw [influxDensity, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_sub (hcf.intervalIntegrable _ _)
      ((continuous_const.mul hcg).intervalIntegrable _ _)).symm
  rw [e4]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    fun θ _ => (Real.norm_eq_abs _).trans_le (hpt θ)).trans ?_
  rw [sub_zero, abs_of_pos (by positivity)]

end InfluxPerpGrad

open InfluxPerpGrad Set Metric

/-- Section 4.2, lines 645–648 of the revision of 21 December 2026: for `m ≡ 1` and
`v = D^⊥ψ = (ψ_y, -ψ_x)` with `ψ ∈ C²(Ω)`, the limit of Lemma 3.1 holds without Assumption A1:
`F_r(x) / (π r²) → m(x)/π ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ` as `r ↓ 0`. -/
theorem tendsto_influx_div_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {m : ℝ × ℝ → ℝ} (hm : ∀ x ∈ Ω, m x = 1) {x : ℝ × ℝ}
    (hx : x ∈ Ω) :
    Tendsto (fun r => influx m (fun p => (dy ψ p, -dx ψ p)) x r / (π * r ^ 2)) (𝓝[>] 0)
      (𝓝 (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x)) := by
  have h2 : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt (hΩ.mem_nhds hx)
  set v : ℝ × ℝ → ℝ × ℝ := fun p => (dy ψ p, -dx ψ p) with hv_def
  have hdiff : DifferentiableAt ℝ v x :=
    (DenseReduction.differentiableAt_fderiv_apply h2 (0, 1)).prodMk
      (DenseReduction.differentiableAt_fderiv_apply h2 (1, 0)).neg
  have hcont : ContinuousOn v Ω := by
    have hf : ContinuousOn (fderiv ℝ ψ) Ω :=
      hψ.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
    have h1 : ∀ u : ℝ × ℝ, ContinuousOn (fun p => fderiv ℝ ψ p u) Ω := fun u =>
      hf.clm_apply continuousOn_const
    exact (h1 (0, 1)).prodMk (h1 (1, 0)).neg
  have hlo := hdiff.hasFDerivAt.isLittleO
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hη : 0 < ε / 8 := by positivity
  obtain ⟨δ, hδ, hδv⟩ := Metric.eventually_nhds_iff.mp (hlo.def hη)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min ρ δ) := Ioo_mem_nhdsGT (lt_min hρ hδ)
  filter_upwards [hev] with r hr
  obtain ⟨hr0, hrm⟩ := hr
  have hnorm : ∀ θ, ‖r • ePlane θ‖ ≤ r := fun θ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    simpa using mul_le_mul_of_nonneg_left (norm_ePlane_le θ) hr0.le
  have hdist : ∀ θ, dist (x + r • ePlane θ) x < min ρ δ := fun θ => by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (hnorm θ).trans_lt hrm
  have hmem : ∀ θ, x + r • ePlane θ ∈ Ω := fun θ =>
    hball (mem_ball.mpr ((hdist θ).trans_le (min_le_left _ _)))
  have hm' : ∀ θ, m (x + r • ePlane θ) = 1 := fun θ => hm _ (hmem θ)
  have hc : Continuous fun θ => v (x + r • ePlane θ) :=
    hcont.comp_continuous (continuous_const.add (continuous_ePlane.const_smul r)) hmem
  have hv' : ∀ θ, ‖v (x + r • ePlane θ) - v x - fderiv ℝ v x (r • ePlane θ)‖ ≤
      ε / 8 * r := fun θ => by
    have := hδv ((hdist θ).trans_le (min_le_right _ _))
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hnorm θ) hη.le)
  have key := abs_integral_sub_le hr0 hc hv'
  rw [influx_eq_of_eq_one hm', hm x hx]
  set I := ∫ θ in (0 : ℝ)..2 * π,
    max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r
  set D := influxDensity v x
  have hpr : 0 < π * r ^ 2 := by positivity
  have e : I / (π * r ^ 2) - 1 / π * D = (I - r ^ 2 * D) / (π * r ^ 2) := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hpr, div_lt_iff₀ hpr]
  calc |I - r ^ 2 * D| ≤ 2 * (ε / 8) * r ^ 2 * (2 * π) := key
    _ < ε * (π * r ^ 2) := by nlinarith [mul_pos hε hpr]

end CrowdCollision
