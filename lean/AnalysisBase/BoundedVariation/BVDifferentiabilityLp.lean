/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDifferentiabilityVariation
import AnalysisBase.BoundedVariation.SobolevInequalities

/-!
# The `L^{1*}` form of Theorem 6.1

Evans–Gariepy, revised edition, proof of Theorem 6.1, last paragraph (p. 260): the Poincaré
inequality of Theorem 5.10(ii) applied to `u = f - f(x) - Df(x) · (· - x)` on `B(x, r)` bounds
the `L^{1*}` average of `u - ⨍u` by the variation of `u` in the ball, and `|⨍u|` is `o(r)` by
`(⋆⋆)`.

## Main results

* `lpstar_average_le`: the `L^{1*}` average of `u` is at most
  `C₂ W / ℒⁿ(B)^{(n-1)/n} + ⨍_B |u|`, when the variation of `u` in `B` is at most `W`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology NNReal

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- **The `L^{1*}` average of `u`** from the Poincaré inequality (Evans–Gariepy, p. 260, last
paragraph). -/
theorem lpstar_average_le (hd : 2 ≤ d) {C₂ : ℝ}
    (hC : ∀ (x : E d) {r : ℝ}, 0 < r → ∀ {f : E d → ℝ},
      LocallyIntegrableOn f (ball x r) volume → variation (ball x r) f < ⊤ →
        IntegrableOn f (ball x r) volume ∧
          eLpNorm (fun y => f y - ⨍ z in ball x r, f z)
              ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) (volume.restrict (ball x r)) ≤
            ENNReal.ofReal C₂ * variation (ball x r) f)
    {u : E d → ℝ} {x : E d} {r : ℝ} (hr : 0 < r)
    (hu : LocallyIntegrableOn u (ball x r) volume) {W : ℝ≥0∞} (hW : W < ⊤)
    (hvar : variation (ball x r) u ≤ W) :
    ENNReal.ofReal r⁻¹ *
      (⨍⁻ y in ball x r, ‖u y‖ₑ ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
        (((d : ℝ) - 1) / (d : ℝ)) ≤
      ENNReal.ofReal r⁻¹ * (ENNReal.ofReal C₂ * W / volume (ball x r) ^ (((d : ℝ) - 1) / (d : ℝ)) +
        (∫⁻ y in ball x r, ‖u y‖ₑ) / volume (ball x r)) := by
  set B := ball x r with hB
  set V := volume B with hV
  have hV0 : V ≠ 0 := (measure_ball_pos _ _ hr).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  set q : ℝ := ((d : ℝ) - 1) / (d : ℝ) with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hd0.le
  have hpq : 1 / ((d : ℝ) / ((d : ℝ) - 1)) = q := by rw [hq]; field_simp
  have hvar' : variation B u < ⊤ := lt_of_le_of_lt hvar hW
  obtain ⟨hint, hpoin⟩ := hC x hr hu hvar'
  set p : ℝ≥0∞ := (d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1) with hp
  have hpe : p = ((NNReal.conjExponent (d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
    (coe_conjExponent_dim_eq hd).symm
  have hptr : p.toReal = (d : ℝ) / ((d : ℝ) - 1) := by
    rw [hpe]; exact toReal_conjExponent_dim_eq hd
  have hp0 : p ≠ 0 := by
    rw [hpe]
    exact ENNReal.coe_ne_zero.mpr (holderConjugate_conjExponent_dim hd).symm.ne_zero
  have hptop : p ≠ ⊤ := by rw [hpe]; exact ENNReal.coe_ne_top
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop, ENNReal.toReal_one, hptr,
      le_div_iff₀ (by linarith)]
    linarith
  have hmeas : AEStronglyMeasurable u (volume.restrict B) := hint.aestronglyMeasurable
  set a : ℝ := ⨍ z in B, u z with ha
  -- `L^p` norm of `u`
  have hLp : eLpNorm u p (volume.restrict B) ≤
      ENNReal.ofReal C₂ * variation B u + ‖a‖ₑ * V ^ q := by
    have hsplit : u = (fun y => u y - a) + fun _ => a := by funext y; simp
    have hμ0 : (volume.restrict B) ≠ 0 := by
      intro h0
      have := congrArg (fun m : Measure (E d) => m univ) h0
      simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
      exact hV0 this
    calc eLpNorm u p (volume.restrict B)
        = eLpNorm ((fun y => u y - a) + fun _ => a) p (volume.restrict B) := by rw [← hsplit]
      _ ≤ eLpNorm (fun y => u y - a) p (volume.restrict B) +
          eLpNorm (fun _ : E d => a) p (volume.restrict B) := eLpNorm_add_le hp1
      _ ≤ ENNReal.ofReal C₂ * variation B u + ‖a‖ₑ * V ^ q := by
          refine add_le_add hpoin ?_
          rw [eLpNorm_const a hp0 hμ0, Measure.restrict_apply_univ, hptr, hpq]
  -- the average
  have hnorm_a : ‖a‖ₑ ≤ (∫⁻ y in B, ‖u y‖ₑ) / V := by
    rw [ha, setAverage_eq, enorm_smul]
    have : ‖(volume.real B)⁻¹‖ₑ = V⁻¹ := by
      rw [Measure.real, Real.enorm_eq_ofReal (by positivity),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV0 hVt), ENNReal.ofReal_toReal hVt]
    rw [this, mul_comm, div_eq_mul_inv]
    exact mul_le_mul' (enorm_integral_le_lintegral_enorm _) le_rfl
  -- assemble
  have hlin : (⨍⁻ y in B, ‖u y‖ₑ ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ q =
      eLpNorm u p (volume.restrict B) / V ^ q := by
    rw [setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hq0,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hmeas, hptr, hpq]
  rw [hlin]
  refine mul_le_mul' le_rfl ?_
  have hVq0 : V ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hVqt : V ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0 hVt
  calc eLpNorm u p (volume.restrict B) / V ^ q
      ≤ (ENNReal.ofReal C₂ * variation B u + ‖a‖ₑ * V ^ q) / V ^ q := by gcongr
    _ = ENNReal.ofReal C₂ * variation B u / V ^ q + ‖a‖ₑ := by
        rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hVq0 hVqt]
    _ ≤ _ := by gcongr

/-- `ℒⁿ(B(x, r)) / ℒⁿ(B(x, r))^{(n-1)/n} = r ℒⁿ(B(0, 1))^{1/n}`. -/
theorem volume_ball_div_rpow (hd : 1 ≤ d) (x : E d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) / volume (ball x r) ^ (((d : ℝ) - 1) / (d : ℝ)) =
      ENNReal.ofReal r * volume (ball (0 : E d) 1) ^ (1 / (d : ℝ)) := by
  have hV0 : volume (ball x r) ≠ 0 := (measure_ball_pos _ _ hr).ne'
  have hVt : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 : volume (ball x r) / volume (ball x r) ^ (((d : ℝ) - 1) / (d : ℝ)) =
      volume (ball x r) ^ (1 / (d : ℝ)) := by
    have : volume (ball x r) / volume (ball x r) ^ (((d : ℝ) - 1) / (d : ℝ)) =
        volume (ball x r) ^ ((1 : ℝ) - ((d : ℝ) - 1) / (d : ℝ)) := by
      rw [ENNReal.rpow_sub _ _ hV0 hVt, ENNReal.rpow_one]
    rw [this]; congr 1; field_simp; ring
  rw [h1, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
    Real.pow_rpow_inv_natCast hr.le (by omega)]

variable {f : E d → ℝ} {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}

/-- **Theorem 6.1** (Evans–Gariepy, p. 258) for a `BVDecomp`, `n ≥ 2`. -/
theorem BVDecomp.ae_lpstar_differentiable (hd : 2 ≤ d) (h : BVDecomp f μ σ g N) :
    ∀ᵐ x : E d, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      (⨍⁻ y in ball x r,
        ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
        (((d : ℝ) - 1) / (d : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₂, hC₂, hC⟩ := bv_poincare_ball hd
  filter_upwards [h.ae_isBVGoodPoint, ae_tendsto_convolution h.hfloc] with x hx hfx
  set c : ℝ≥0∞ := volume (ball (0 : E d) 1) with hc
  have hct : c ≠ ⊤ := measure_ball_lt_top.ne
  set K : ℝ≥0∞ := ENNReal.ofReal C₂ * 2 * c ^ (1 / (d : ℝ)) + 2 with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by norm_num)) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hct), by norm_num⟩
  have hK0 : K ≠ 0 := by simp [hK]
  rw [ENNReal.tendsto_nhds_zero]
  suffices H : ∀ e : ℝ≥0∞, 0 < e → e ≠ ⊤ → ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r⁻¹ *
      (⨍⁻ y in ball x r,
        ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
        (((d : ℝ) - 1) / (d : ℝ)) ≤ e by
    intro ε hε
    filter_upwards [H (min ε 1) (lt_min hε one_pos)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))] with r hr
    exact hr.trans (min_le_left _ _)
  intro ε hε hεt
  have hδ : 0 < ε / K := ENNReal.div_pos hε.ne' hKt
  have hδt : ε / K ≠ ⊤ := ENNReal.div_ne_top hεt hK0
  set δ : ℝ≥0∞ := ε / K with hδdef
  have hKδ : K * δ ≤ ε := ENNReal.mul_div_le
  have h1 := ENNReal.tendsto_nhds_zero.1 hx.gb δ hδ
  have h2 := ENNReal.tendsto_nhds_zero.1 hx.sc δ hδ
  filter_upwards [h.eventually_lintegral_le hx hfx hδ, h1, h2, self_mem_nhdsWithin] with
      r hr c1 c2 hr0
  have hr0' : (0 : ℝ) < r := hr0
  set V := volume (ball x r) with hV
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : V ≠ 0 := (measure_ball_pos _ _ hr0').ne'
  have hvc : volume (closedBall x r) = V := (volume_ball_eq_closedBall x hr0').symm
  have hne0 := (volume_closedBall_pos' x hr0').ne'
  have hnet := volume_closedBall_ne_top x r
  rw [ENNReal.div_le_iff hne0 hnet, hvc] at c1 c2
  -- the variation
  have hvar : variation (ball x r) (fun y => f y - f x - inner ℝ (g x) (y - x)) ≤ 2 * δ * V := by
    refine (h.variation_le measurableSet_ball (f x) (g x) x).trans ?_
    calc (∫⁻ y in ball x r, ‖g y - g x‖ₑ) + μ (ball x r ∩ N)
        ≤ δ * V + δ * V := by
          refine add_le_add ?_ ?_
          · exact (lintegral_mono_set ball_subset_closedBall).trans c1
          · exact (measure_mono (inter_subset_inter_left _ ball_subset_closedBall)).trans
              c2
      _ = 2 * δ * V := by ring
  have hWt : 2 * δ * V < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hδt).lt_top hVt.lt_top
  have hu : LocallyIntegrableOn (fun y => f y - f x - inner ℝ (g x) (y - x)) (ball x r) volume := by
    have h2 : LocallyIntegrableOn (fun y : E d => f x + inner ℝ (g x) (y - x)) (ball x r) volume :=
      (by fun_prop : Continuous fun y : E d => f x + inner ℝ (g x) (y - x)).locallyIntegrable
        |>.locallyIntegrableOn _
    convert (h.hfloc.locallyIntegrableOn (ball x r)).sub h2 using 1
    funext y; simp only [Pi.sub_apply]; ring
  have key := lpstar_average_le hd hC hr0' hu hWt hvar
  refine key.trans ?_
  have hq : V / V ^ (((d : ℝ) - 1) / (d : ℝ)) = ENNReal.ofReal r * c ^ (1 / (d : ℝ)) :=
    volume_ball_div_rpow (by omega : 1 ≤ d) x hr0'
  have hA : ENNReal.ofReal C₂ * (2 * δ * V) / V ^ (((d : ℝ) - 1) / (d : ℝ)) =
      ENNReal.ofReal C₂ * (2 * δ) * (ENNReal.ofReal r * c ^ (1 / (d : ℝ))) := by
    rw [← hq, ← mul_assoc]
    exact mul_div_assoc _ _ _
  have hB : (∫⁻ y in ball x r, ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ) / V ≤
      ENNReal.ofReal r * (2 * δ) := by
    calc _ ≤ ENNReal.ofReal r * (2 * δ * V) / V := ENNReal.div_le_div_right hr _
      _ = ENNReal.ofReal r * (2 * δ) := by
        rw [show ENNReal.ofReal r * (2 * δ * V) = (ENNReal.ofReal r * (2 * δ)) * V by ring,
          ENNReal.mul_div_cancel_right hV0 hVt]
  have hinv : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr0'.ne']; simp
  calc ENNReal.ofReal r⁻¹ * (ENNReal.ofReal C₂ * (2 * δ * V) / V ^ (((d : ℝ) - 1) / (d : ℝ)) +
        (∫⁻ y in ball x r, ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ) / V)
      ≤ ENNReal.ofReal r⁻¹ * (ENNReal.ofReal C₂ * (2 * δ) *
          (ENNReal.ofReal r * c ^ (1 / (d : ℝ))) + ENNReal.ofReal r * (2 * δ)) := by
        rw [hA]; gcongr
    _ = (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) * (ENNReal.ofReal C₂ * (2 * δ) *
          c ^ (1 / (d : ℝ)) + 2 * δ) := by ring
    _ = K * δ := by rw [hinv, one_mul, hK]; ring
    _ ≤ ε := hKδ

end AnalysisBase.BoundedVariation
