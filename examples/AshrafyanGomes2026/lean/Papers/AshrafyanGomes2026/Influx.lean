/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Lemma 3.1: the small-radius asymptotics of the influx

`lem:Fr_asymptotics`, line 443 of `main_lipschitz_final.tex`. The proof follows the paper
(lines 454–494): a first-order Taylor expansion of `v` with a Hölder remainder, the 1-Lipschitz
property of `s ↦ s⁺`, the Lipschitz bound on `m`, and integration over `θ ∈ [0, 2π]`.
-/

noncomputable section

namespace CrowdCollision

open Real Filter Topology NNReal Set Metric

theorem continuous_ePlane : Continuous ePlane := continuous_cos.prodMk continuous_sin

theorem norm_ePlane_le (θ : ℝ) : ‖ePlane θ‖ ≤ 1 := by
  rw [ePlane, Prod.norm_def]
  exact max_le (by simpa using abs_cos_le_one θ) (by simpa using abs_sin_le_one θ)

theorem continuous_dotPlane : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => dotPlane p.1 p.2 := by
  unfold dotPlane; fun_prop

theorem dotPlane_sub (a b c : ℝ × ℝ) : dotPlane (a - b) c = dotPlane a c - dotPlane b c := by
  simp only [dotPlane, Prod.fst_sub, Prod.snd_sub]; ring

theorem dotPlane_smul (t : ℝ) (a c : ℝ × ℝ) : dotPlane (t • a) c = t * dotPlane a c := by
  simp only [dotPlane, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- `|a · e(θ)| ≤ 2 ‖a‖` for the sup norm on `ℝ × ℝ`. -/
theorem abs_dotPlane_ePlane_le (a : ℝ × ℝ) (θ : ℝ) : |dotPlane a (ePlane θ)| ≤ 2 * ‖a‖ := by
  have h1 : |a.1| ≤ ‖a‖ := by simpa using norm_fst_le a
  have h2 : |a.2| ≤ ‖a‖ := by simpa using norm_snd_le a
  have hc := abs_cos_le_one θ
  have hs := abs_sin_le_one θ
  simp only [dotPlane, ePlane]
  calc |a.1 * cos θ + a.2 * sin θ| ≤ |a.1| * |cos θ| + |a.2| * |sin θ| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖a‖ * 1 + ‖a‖ * 1 := by gcongr
    _ = 2 * ‖a‖ := by ring

/-- **Lemma 3.1** (`lem:Fr_asymptotics`, line 443), the uniform estimate `eq:Fr_asymptotics`:
under Assumption A1 (`v ∈ C^{1,α}_loc`, `m ∈ C^{0,1}_loc`, `m ≥ 0`, `0 < α ≤ 1`),
`F_r(x) = r² m(x) ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ + O(r^{2+α})` uniformly for `x ∈ K` and
`0 < r < ρ`, for every compact `K ⊆ Ω` and every `ρ > 0` whose closed `ρ`-neighbourhood lies in
`Ω`. The paper's `ρ_K = dist(K, ∂Ω)/2` is such a `ρ`. -/
theorem influx_asymptotics {Ω : Set (ℝ × ℝ)} {m : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ} {α : ℝ≥0}
    (hΩ : IsOpen Ω) (hA1 : LocalRegularity Ω m v α)
    {K : Set (ℝ × ℝ)} (hKΩ : K ⊆ Ω) (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (hKρ : Metric.cthickening ρ K ⊆ Ω) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < ρ →
      |influx m v x r - r ^ 2 * m x * influxDensity v x| ≤ C * r ^ (2 + (α : ℝ)) := by
  obtain ⟨hα, hα1, hv, hDv, hm, hm0⟩ := hA1
  -- the compact neighbourhood `K_ρ` and the constants of the paper
  set L := cthickening ρ K
  have hLc : IsCompact L := hK.cthickening
  obtain ⟨Cv, hCv⟩ := hDv L hKρ hLc
  obtain ⟨Cm, hCm⟩ := hm L hKρ hLc
  obtain ⟨Mm, hMm⟩ := hLc.exists_bound_of_continuousOn hCm.continuousOn
  have hDvc : ContinuousOn (fderiv ℝ v) Ω := hv.continuousOn_fderiv_of_isOpen hΩ le_rfl
  obtain ⟨Mv, hMv⟩ := hK.exists_bound_of_continuousOn (hDvc.mono hKΩ)
  have hα1' : (0 : ℝ) ≤ 1 - (α : ℝ) := by
    have : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
    linarith
  set B := ρ ^ (1 - (α : ℝ))
  set C' := 2 * Mm * Cv + 2 * Cm * Mv * B
  refine ⟨C' * (2 * π), fun x hx r hr hrρ => ?_⟩
  have hball : closedBall x r ⊆ L :=
    (closedBall_subset_closedBall hrρ.le).trans (closedBall_subset_cthickening hx ρ)
  set γ : ℝ → ℝ × ℝ := fun θ => x + r • ePlane θ
  have hγc : Continuous γ := continuous_const.add (continuous_ePlane.const_smul r)
  have hγmem : ∀ θ, γ θ ∈ closedBall x r := fun θ => by
    rw [mem_closedBall, dist_eq_norm]
    simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (norm_ePlane_le θ) hr.le
  have hγL : ∀ θ, γ θ ∈ L := fun θ => hball (hγmem θ)
  -- Taylor's formula with a Hölder remainder on the ball `B_r(x)`
  have hA : 0 ≤ r ^ (α : ℝ) := rpow_nonneg hr.le _
  have htaylor : ∀ y ∈ closedBall x r,
      ‖v y - v x - fderiv ℝ v x (y - x)‖ ≤ Cv * r ^ (α : ℝ) * r := by
    intro y hy
    set g : ℝ × ℝ → ℝ × ℝ := fun z => v z - fderiv ℝ v x z
    have hg : ∀ z ∈ closedBall x r,
        HasFDerivWithinAt g (fderiv ℝ v z - fderiv ℝ v x) (closedBall x r) z := by
      intro z hz
      have hzΩ : z ∈ Ω := hKρ (hball hz)
      have hd : DifferentiableAt ℝ v z :=
        (hv.differentiableOn one_ne_zero z hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)
      exact (hd.hasFDerivAt.sub (fderiv ℝ v x).hasFDerivAt).hasFDerivWithinAt
    have hbd : ∀ z ∈ closedBall x r, ‖fderiv ℝ v z - fderiv ℝ v x‖ ≤ Cv * r ^ (α : ℝ) := by
      intro z hz
      rw [← dist_eq_norm]
      refine (hCv.dist_le (hball hz) (hball (mem_closedBall_self hr.le))).trans ?_
      gcongr
      exact mem_closedBall.mp hz
    have := (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hbd
      (mem_closedBall_self hr.le) hy
    have hyx : ‖y - x‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hy
    have e : g y - g x = v y - v x - fderiv ℝ v x (y - x) := by
      simp only [g, map_sub]; abel
    rw [e] at this
    exact this.trans (by gcongr)
  -- the pointwise estimate of the integrand
  have hpt : ∀ θ, |m (γ θ) * max (-dotPlane (v (γ θ) - v x) (ePlane θ)) 0 * r -
      r ^ 2 * m x * max (-dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)) 0| ≤
      C' * r ^ (2 + (α : ℝ)) := by
    intro θ
    set t := dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)
    set s := -dotPlane (v (γ θ) - v x) (ePlane θ)
    have hyx : γ θ - x = r • ePlane θ := by simp only [γ, add_sub_cancel_left]
    -- `(-(v(y) - v(x)) · ν)⁺ = r (eᵀ Dv(x) e)⁻ + O(r^{1+α})`
    have hs : |max s 0 - r * max (-t) 0| ≤ 2 * (Cv * r ^ (α : ℝ) * r) := by
      have hw := htaylor (γ θ) (hγmem θ)
      rw [hyx] at hw
      have e1 : s - -(r * t) = -dotPlane (v (γ θ) - v x - fderiv ℝ v x (r • ePlane θ))
          (ePlane θ) := by
        simp only [s, t, dotPlane_sub, map_smul, dotPlane_smul]; ring
      have e2 : r * max (-t) 0 = max (-(r * t)) 0 := by
        rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_neg]
      rw [e2]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [e1, abs_neg]
      exact (abs_dotPlane_ePlane_le _ θ).trans (by gcongr)
    have hmy : |m (γ θ)| ≤ Mm := by simpa using hMm (γ θ) (hγL θ)
    have hmd : |m (γ θ) - m x| ≤ Cm * r := by
      rw [← Real.dist_eq]
      refine (hCm.dist_le_mul _ (hγL θ) _ (hball (mem_closedBall_self hr.le))).trans ?_
      gcongr
      exact mem_closedBall.mp (hγmem θ)
    have ht : max (-t) 0 ≤ 2 * Mv := by
      have h1 : |t| ≤ 2 * ‖fderiv ℝ v x (ePlane θ)‖ := abs_dotPlane_ePlane_le _ θ
      have h2 : ‖fderiv ℝ v x (ePlane θ)‖ ≤ Mv := by
        calc ‖fderiv ℝ v x (ePlane θ)‖ ≤ ‖fderiv ℝ v x‖ * ‖ePlane θ‖ :=
              (fderiv ℝ v x).le_opNorm _
          _ ≤ Mv * 1 := by
              gcongr
              · exact (norm_nonneg _).trans (hMv x hx)
              · exact hMv x hx
              · exact norm_ePlane_le θ
          _ = Mv := mul_one _
      refine max_le ?_ ((abs_nonneg t).trans (h1.trans (by linarith)))
      linarith [neg_abs_le t]
    have ht0 : 0 ≤ max (-t) 0 := le_max_right _ _
    have hCm0 : (0 : ℝ) ≤ Cm := Cm.2
    have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv x hx)
    -- `r ≤ r^α ρ^{1-α}`
    have hrB : r ≤ r ^ (α : ℝ) * B := by
      have h1 : r = r ^ (α : ℝ) * r ^ (1 - (α : ℝ)) := by
        rw [← rpow_add hr]; simp
      have h2 : r ^ (1 - (α : ℝ)) ≤ B := rpow_le_rpow hr.le hrρ.le hα1'
      calc r = r ^ (α : ℝ) * r ^ (1 - (α : ℝ)) := h1
        _ ≤ r ^ (α : ℝ) * B := by gcongr
    have hpow : r ^ (2 + (α : ℝ)) = r ^ 2 * r ^ (α : ℝ) := by
      rw [rpow_add hr]; norm_cast
    have e3 : m (γ θ) * max s 0 * r - r ^ 2 * m x * max (-t) 0 =
        r * (m (γ θ) * (max s 0 - r * max (-t) 0) + (m (γ θ) - m x) * r * max (-t) 0) := by
      ring
    rw [e3, hpow, abs_mul, abs_of_pos hr]
    have hT1 : |m (γ θ) * (max s 0 - r * max (-t) 0)| ≤ Mm * (2 * (Cv * r ^ (α : ℝ) * r)) := by
      rw [abs_mul]
      exact mul_le_mul hmy hs (abs_nonneg _) ((abs_nonneg _).trans hmy)
    have hT2 : |(m (γ θ) - m x) * r * max (-t) 0| ≤ Cm * r * r * (2 * Mv) := by
      rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg ht0]
      have := mul_le_mul_of_nonneg_right hmd hr.le
      exact mul_le_mul this ht (ht0) (by positivity)
    have hsum := (abs_add_le _ _).trans (add_le_add hT1 hT2)
    have hfin : Mm * (2 * (Cv * r ^ (α : ℝ) * r)) + Cm * r * r * (2 * Mv) ≤
        C' * (r * r ^ (α : ℝ)) := by
      have h3 : Cm * r * r * (2 * Mv) ≤ 2 * Cm * Mv * B * (r * r ^ (α : ℝ)) := by
        have : Cm * Mv * r * r ≤ Cm * Mv * r * (r ^ (α : ℝ) * B) := by gcongr
        nlinarith
      simp only [C']
      nlinarith
    calc r * |m (γ θ) * (max s 0 - r * max (-t) 0) + (m (γ θ) - m x) * r * max (-t) 0|
        ≤ r * (C' * (r * r ^ (α : ℝ))) := by gcongr; exact hsum.trans hfin
      _ = C' * (r ^ 2 * r ^ (α : ℝ)) := by ring
  -- integrate over `θ ∈ [0, 2π]`
  have hcm : Continuous fun θ => m (γ θ) :=
    hCm.continuousOn.comp_continuous hγc hγL
  have hcv : Continuous fun θ => v (γ θ) :=
    (hv.continuousOn).comp_continuous hγc fun θ => hKρ (hγL θ)
  have hcf : Continuous fun θ =>
      m (γ θ) * max (-dotPlane (v (γ θ) - v x) (ePlane θ)) 0 * r := by
    have : Continuous fun θ => dotPlane (v (γ θ) - v x) (ePlane θ) :=
      continuous_dotPlane.comp ((hcv.sub continuous_const).prodMk continuous_ePlane)
    exact (hcm.mul (this.neg.max continuous_const)).mul continuous_const
  have hcg : Continuous fun θ => max (-dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)) 0 := by
    have : Continuous fun θ => dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ) :=
      continuous_dotPlane.comp
        (((fderiv ℝ v x).continuous.comp continuous_ePlane).prodMk continuous_ePlane)
    exact this.neg.max continuous_const
  have e4 : influx m v x r - r ^ 2 * m x * influxDensity v x =
      ∫ θ in (0 : ℝ)..2 * π, (m (γ θ) * max (-dotPlane (v (γ θ) - v x) (ePlane θ)) 0 * r -
        r ^ 2 * m x * max (-dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)) 0) := by
    rw [influxDensity, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_sub (hcf.intervalIntegrable _ _)
      ((continuous_const.mul hcg).intervalIntegrable _ _)).symm
  rw [e4]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    fun θ _ => (Real.norm_eq_abs _).trans_le (hpt θ)).trans ?_
  rw [sub_zero, abs_of_pos (by positivity)]
  ring_nf
  rfl

/-- **Lemma 3.1**, the limit: `F_r(x) / (π r²) → m(x)/π ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ` as
`r ↓ 0`, for every `x ∈ Ω`. -/
theorem tendsto_influx_div {Ω : Set (ℝ × ℝ)} {m : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ} {α : ℝ≥0}
    (hΩ : IsOpen Ω) (hA1 : LocalRegularity Ω m v α)
    {x : ℝ × ℝ} (hx : x ∈ Ω) :
    Tendsto (fun r => influx m v x r / (π * r ^ 2)) (𝓝[>] 0)
      (𝓝 (m x / π * influxDensity v x)) := by
  obtain ⟨hα, hα1, hv, hDv, hm, hm0⟩ := hA1
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hρ : 0 < ρ₀ / 2 := by positivity
  have hsub : cthickening (ρ₀ / 2) {x} ⊆ Ω := by
    rw [cthickening_singleton _ hρ.le]
    exact (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ := influx_asymptotics hΩ ⟨hα, hα1, hv, hDv, hm, hm0⟩ (singleton_subset_iff.mpr hx)
    isCompact_singleton hρ hsub
  have hα0 : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  have hlim : Tendsto (fun r : ℝ => C / π * r ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => r ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr (by positivity))).tendsto
      rwa [Real.zero_rpow hα0] at this
    simpa using (this.const_mul (C / π)).mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (ρ₀ / 2) := Ioo_mem_nhdsGT hρ
  filter_upwards [hev] with r hr
  have hr0 := hr.1
  have hpr : 0 < π * r ^ 2 := by positivity
  have e : influx m v x r / (π * r ^ 2) - m x / π * influxDensity v x =
      (influx m v x r - r ^ 2 * m x * influxDensity v x) / (π * r ^ 2) := by
    field_simp
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hpr, div_le_iff₀ hpr]
  refine (hC x rfl r hr0 hr.2).trans (le_of_eq ?_)
  rw [rpow_add hr0]
  norm_cast
  field_simp

end CrowdCollision
