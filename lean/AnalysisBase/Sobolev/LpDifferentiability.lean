/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BallPoincareSobolevAvg
import AnalysisBase.Sobolev.DyadicTelescope
import AnalysisBase.Sobolev.Differentiability

/-!
# `L^{p*}` differentiability almost everywhere for `W^{1,p}`

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), Section 6.1.2,
Theorem 6.2 (p. 260). Statements are in `docs/proposals/EG-FINE-PROPERTIES-1.md`.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace AnalysisBase.Domains
open scoped ENNReal InnerProductSpace

namespace AnalysisBase.Sobolev

noncomputable section

section Mean

variable {n : ℕ}

/-- **The mean over a half ball.** If `φ ∈ L^s(B(x, ρ))`, `s ≥ 1`, then the mean of `φ` over
`B(x, ρ / 2)` differs from a constant `m` by at most the `L^s(B(x, ρ))` norm of `φ - m` times
`|B(x, ρ / 2)|⁻¹ |B(x, ρ)|^{1 - 1/s}`. -/
theorem ofReal_abs_setAverage_sub_le (x : Ambient (n + 1)) {ρ : ℝ} (hρ : 0 < ρ)
    {φ : Ambient (n + 1) → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (hφ : MemLp φ (ENNReal.ofReal s) (volume.restrict (ball x ρ))) (m : ℝ) :
    ENNReal.ofReal |(⨍ y in ball x (ρ / 2), φ y) - m| ≤
      (volume (ball x (ρ / 2)))⁻¹ * (volume (ball x ρ)) ^ (1 - 1 / s) *
        eLpNorm (fun y => φ y - m) (ENNReal.ofReal s) (volume.restrict (ball x ρ)) := by
  have hsub : ball x (ρ / 2) ⊆ ball x ρ := ball_subset_ball (by linarith)
  have hfin : IsFiniteMeasure (volume.restrict (ball x ρ)) := ⟨by simp [measure_ball_lt_top]⟩
  have hφ1 : MemLp φ 1 (volume.restrict (ball x ρ)) :=
    hφ.mono_exponent (by simpa using ENNReal.one_le_ofReal.2 hs)
  have hψ : MemLp (fun y => φ y - m) (ENNReal.ofReal s) (volume.restrict (ball x ρ)) :=
    hφ.sub (memLp_const m)
  have hψ1 : Integrable (fun y => φ y - m) (volume.restrict (ball x ρ)) :=
    memLp_one_iff_integrable.1 (hψ.mono_exponent (by simpa using ENNReal.one_le_ofReal.2 hs))
  have hψ' : Integrable (fun y => φ y - m) (volume.restrict (ball x (ρ / 2))) :=
    hψ1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (ball x (ρ / 2))) :=
    ⟨by simp [measure_ball_lt_top]⟩
  have hVpos : (volume (ball x (ρ / 2))) ≠ 0 := (measure_ball_pos volume x (by linarith)).ne'
  have hV' : 0 < volume.real (ball x (ρ / 2)) :=
    ENNReal.toReal_pos hVpos measure_ball_lt_top.ne
  have hφ' : IntegrableOn φ (ball x (ρ / 2)) volume :=
    (memLp_one_iff_integrable.1 hφ1).mono_measure (Measure.restrict_mono hsub le_rfl)
  have e1 : (⨍ y in ball x (ρ / 2), φ y) - m =
      (volume.real (ball x (ρ / 2)))⁻¹ * ∫ y in ball x (ρ / 2), (φ y - m) := by
    rw [setAverage_eq, smul_eq_mul, integral_sub hφ' (integrable_const m), setIntegral_const,
      smul_eq_mul]
    field_simp
  have e2 : ENNReal.ofReal (∫ y in ball x (ρ / 2), ‖φ y - m‖) =
      ∫⁻ y in ball x (ρ / 2), ‖φ y - m‖ₑ := ofReal_integral_norm_eq_lintegral_enorm hψ'
  have h3 : ∫⁻ y in ball x (ρ / 2), ‖φ y - m‖ₑ ≤ ∫⁻ y in ball x ρ, ‖φ y - m‖ₑ :=
    lintegral_mono_set hsub
  have h4 : ∫⁻ y in ball x ρ, ‖φ y - m‖ₑ =
      eLpNorm (fun y => φ y - m) 1 (volume.restrict (ball x ρ)) := by
    exact (eLpNorm_one_eq_lintegral_enorm hψ.aestronglyMeasurable).symm
  have h5 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball x ρ))
    (p := 1) (q := ENNReal.ofReal s) (f := fun y => φ y - m)
    (by simpa using ENNReal.one_le_ofReal.2 hs) hψ.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith), div_one]
      at h5
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 hV'), ENNReal.ofReal_mul (inv_nonneg.2 hV'.le)]
  have h6 : ENNReal.ofReal (volume.real (ball x (ρ / 2)))⁻¹ = (volume (ball x (ρ / 2)))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hV', measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [h6, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [mul_comm]
  calc ENNReal.ofReal |∫ y in ball x (ρ / 2), (φ y - m)|
      ≤ ENNReal.ofReal (∫ y in ball x (ρ / 2), ‖φ y - m‖) :=
        ENNReal.ofReal_le_ofReal (by simpa using norm_integral_le_integral_norm (μ :=
          volume.restrict (ball x (ρ / 2))) (fun y => φ y - m))
    _ ≤ _ := by rw [e2]; exact h3.trans (h4.le.trans h5)

end Mean

section Shift

variable {n : ℕ}

/-- **Poincaré–Sobolev with the mean for the function minus an affine function.** For
`1 ≤ p < n + 1` and `p* = (n + 1) p / (n + 1 - p)` there is a constant `C₀`, depending only on `n`
and `p`, such that for every `u ∈ W^{1,p}(Ω)`, every ball `B(x, ρ) ⊆ Ω`, every constant `c` and
vector `a`, the function `h = u - c - ⟪a, · - x⟫` lies in `L^{p*}(B(x, ρ))` and
`‖h - ⨍_B h‖_{L^{p*}(B)} ≤ C₀ ‖∇u - a‖_{L^p(B)}`. -/
theorem exists_poincare_shifted {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C₀ : ℝ≥0∞, C₀ ≠ ⊤ ∧ ∀ {Ω : Opens (Ambient (n + 1))}
      (u : W1p volume Ω (ENNReal.ofReal p)) (x : Ambient (n + 1)) {ρ : ℝ} (_ : 0 < ρ)
      (_ : ball x ρ ⊆ (Ω : Set (Ambient (n + 1)))) (c : ℝ) (a : Ambient (n + 1)),
      MemLp (fun y => TauCeti.W1p.value u y - c - ⟪a, y - x⟫_ℝ)
          (ENNReal.ofReal (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p))) (volume.restrict (ball x ρ)) ∧
        eLpNorm (fun y => (TauCeti.W1p.value u y - c - ⟪a, y - x⟫_ℝ) -
            ⨍ z in ball x ρ, (TauCeti.W1p.value u z - c - ⟪a, z - x⟫_ℝ))
          (ENNReal.ofReal (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p))) (volume.restrict (ball x ρ)) ≤
          C₀ * eLpNorm (fun y => TauCeti.W1p.gradient u y - a) (ENNReal.ofReal p)
            (volume.restrict (ball x ρ)) := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < (n : ℝ) + 1 - p := by linarith
  set ps : ℝ := ((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p) with hps
  have hps0 : 0 < ps := by positivity
  have hps1 : p ≤ ps := by
    rw [hps, le_div_iff₀ hd]; nlinarith
  obtain ⟨C₀, hC₀, hC⟩ := ball_poincare_sobolev_unnorm (n := n) (p := ENNReal.ofReal p)
    (q := ENNReal.ofReal ps) ENNReal.ofReal_ne_top (ENNReal.one_le_ofReal.2 (hp.trans hps1))
    ENNReal.ofReal_ne_top (exponent_relation hp hpn)
  refine ⟨C₀, hC₀, fun {Ω} u x ρ hρ hsub c a => ?_⟩
  have hBΩ : ballOpens x ρ ≤ Ω := hsub
  obtain ⟨v, hv1, hv2⟩ := exists_w1p_sub_affine (B := ballOpens x ρ)
    (isBounded_ball : Bornology.IsBounded (ball x ρ)) (TauCeti.W1p.restrictL hBΩ u) x a c
  have hval : ⇑(TauCeti.W1p.value (TauCeti.W1p.restrictL hBΩ u)) =ᵐ[volume.restrict (ball x ρ)]
      TauCeti.W1p.value u := TauCeti.W1p.value_restrictL_ae hBΩ u
  have hgrad : ⇑(TauCeti.W1p.gradient (TauCeti.W1p.restrictL hBΩ u)) =ᵐ[volume.restrict
      (ball x ρ)] TauCeti.W1p.gradient u := TauCeti.W1p.gradient_restrictL_ae hBΩ u
  have hvh : ⇑(TauCeti.W1p.value v) =ᵐ[volume.restrict (ball x ρ)]
      fun y => TauCeti.W1p.value u y - c - ⟪a, y - x⟫_ℝ := by
    filter_upwards [hv1, hval] with y h1 h2
    rw [h1, h2]
  have hvg : ⇑(TauCeti.W1p.gradient v) =ᵐ[volume.restrict (ball x ρ)]
      fun y => TauCeti.W1p.gradient u y - a := by
    filter_upwards [hv2, hgrad] with y h1 h2
    rw [h1, h2]
  have hmean : ⨍ z in ball x ρ, TauCeti.W1p.value v z =
      ⨍ z in ball x ρ, (TauCeti.W1p.value u z - c - ⟪a, z - x⟫_ℝ) := average_congr hvh
  have h1 := hC x hρ v
  have hnorm : ‖TauCeti.W1p.gradient v‖ₑ =
      eLpNorm (fun y => TauCeti.W1p.gradient u y - a) (ENNReal.ofReal p)
        (volume.restrict (ball x ρ)) := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae hvg
  have hlhs : eLpNorm (fun y => TauCeti.W1p.value v y - ⨍ z in ball x ρ, TauCeti.W1p.value v z)
      (ENNReal.ofReal ps) (volume.restrict (ball x ρ)) =
      eLpNorm (fun y => (TauCeti.W1p.value u y - c - ⟪a, y - x⟫_ℝ) -
        ⨍ z in ball x ρ, (TauCeti.W1p.value u z - c - ⟪a, z - x⟫_ℝ))
        (ENNReal.ofReal ps) (volume.restrict (ball x ρ)) := by
    rw [hmean]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hvh] with y hy
    rw [hy]
  rw [hlhs, hnorm] at h1
  refine ⟨?_, h1⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball x ρ)) := ⟨by simp [measure_ball_lt_top]⟩
  have hmeas : AEStronglyMeasurable (fun y => TauCeti.W1p.value u y - c - ⟪a, y - x⟫_ℝ)
      (volume.restrict (ball x ρ)) :=
    (AEStronglyMeasurable.congr (Lp.aestronglyMeasurable _) hvh)
  have hfinite : eLpNorm (fun y => (TauCeti.W1p.value u y - c - ⟪a, y - x⟫_ℝ) -
        ⨍ z in ball x ρ, (TauCeti.W1p.value u z - c - ⟪a, z - x⟫_ℝ))
        (ENNReal.ofReal ps) (volume.restrict (ball x ρ)) < ⊤ := by
    refine lt_of_le_of_lt h1 (ENNReal.mul_lt_top hC₀.lt_top ?_)
    rw [← hnorm, Lp.enorm_def]
    exact Lp.eLpNorm_lt_top _
  have hmem : MemLp (fun y => (TauCeti.W1p.value u y - c - ⟪a, y - x⟫_ℝ) -
        ⨍ z in ball x ρ, (TauCeti.W1p.value u z - c - ⟪a, z - x⟫_ℝ))
        (ENNReal.ofReal ps) (volume.restrict (ball x ρ)) :=
    hfinite
  have := hmem.add (memLp_const (⨍ z in ball x ρ, (TauCeti.W1p.value u z - c - ⟪a, z - x⟫_ℝ)))
  convert this using 1
  funext y
  simp

end Shift

section Step

variable {n : ℕ}

/-- The measure of a ball of radius `ρ` is `2^{n+1}` times that of the ball of radius `ρ / 2`. -/
theorem volume_ball_eq_two_pow_mul (x : Ambient (n + 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (ball x ρ) = ENNReal.ofReal (2 ^ (n + 1)) * volume (ball x (ρ / 2)) := by
  rw [Measure.addHaar_ball_of_pos volume x hρ,
    Measure.addHaar_ball_of_pos volume x (by linarith), finrank_euclideanSpace, Fintype.card_fin,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_pow]
  congr 2
  field_simp

/-- **One dyadic step.** If `φ ∈ L^s(B(x, ρ))` and the oscillation of `φ` on `B(x, ρ)` in `L^s` is
at most `D |B(x, ρ)|^{1/p}`, where `1/p = 1/s + 1/(n+1)`, then the means of `φ` over `B(x, ρ)` and
`B(x, ρ/2)` differ by at most `2^{n+1} D ρ |B(0, 1)|^{1/(n+1)}`. -/
theorem ofReal_abs_setAverage_half_sub_le (x : Ambient (n + 1)) {ρ : ℝ} (hρ : 0 < ρ)
    {φ : Ambient (n + 1) → ℝ} {s p : ℝ} (hs : 1 ≤ s)
    (hrel : 1 / p = 1 / s + 1 / ((n : ℝ) + 1))
    (hφ : MemLp φ (ENNReal.ofReal s) (volume.restrict (ball x ρ))) {D : ℝ≥0∞}
    (hE : eLpNorm (fun y => φ y - ⨍ z in ball x ρ, φ z) (ENNReal.ofReal s)
      (volume.restrict (ball x ρ)) ≤ D * (volume (ball x ρ)) ^ (1 / p)) :
    ENNReal.ofReal |(⨍ y in ball x (ρ / 2), φ y) - ⨍ y in ball x ρ, φ y| ≤
      ENNReal.ofReal (2 ^ (n + 1)) * D * (ENNReal.ofReal ρ *
        (volume (ball (0 : Ambient (n + 1)) 1)) ^ (1 / ((n : ℝ) + 1))) := by
  have h1 := ofReal_abs_setAverage_sub_le x hρ hs hφ (⨍ y in ball x ρ, φ y)
  set V := volume (ball x ρ) with hV
  set V' := volume (ball x (ρ / 2)) with hV'
  have hV0 : V ≠ 0 := (measure_ball_pos volume x hρ).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hV'0 : V' ≠ 0 := (measure_ball_pos volume x (by linarith)).ne'
  have hV't : V' ≠ ⊤ := measure_ball_lt_top.ne
  have hVV : V = ENNReal.ofReal (2 ^ (n + 1)) * V' := volume_ball_eq_two_pow_mul x hρ
  have hκ : V ^ (1 / ((n : ℝ) + 1)) =
      ENNReal.ofReal ρ * (volume (ball (0 : Ambient (n + 1)) 1)) ^ (1 / ((n : ℝ) + 1)) :=
    volume_ball_rpow_inv x hρ
  have hexp : (1 - 1 / s) + 1 / p = 1 + 1 / ((n : ℝ) + 1) := by rw [hrel]; ring
  calc ENNReal.ofReal |(⨍ y in ball x (ρ / 2), φ y) - ⨍ y in ball x ρ, φ y|
      ≤ V'⁻¹ * V ^ (1 - 1 / s) * eLpNorm (fun y => φ y - ⨍ z in ball x ρ, φ z)
        (ENNReal.ofReal s) (volume.restrict (ball x ρ)) := h1
    _ ≤ V'⁻¹ * V ^ (1 - 1 / s) * (D * V ^ (1 / p)) := by gcongr
    _ = D * (V'⁻¹ * V ^ ((1 - 1 / s) + 1 / p)) := by
        rw [ENNReal.rpow_add _ _ hV0 hVt]; ring
    _ = D * (V'⁻¹ * (V * V ^ (1 / ((n : ℝ) + 1)))) := by
        rw [hexp, ENNReal.rpow_add _ _ hV0 hVt, ENNReal.rpow_one]
    _ = D * ((V'⁻¹ * V) * V ^ (1 / ((n : ℝ) + 1))) := by ring
    _ = _ := by
        have hVV' : V'⁻¹ * V = ENNReal.ofReal (2 ^ (n + 1)) := by
          rw [hVV, ← mul_assoc, mul_comm V'⁻¹, mul_assoc, ENNReal.inv_mul_cancel hV'0 hV't,
            mul_one]
        rw [hVV', hκ]
        ring

end Step

section Lebesgue

variable {n : ℕ}

/-- From a bound on the closed ball to a bound on the `L^p` norm over the open ball. -/
theorem eLpNorm_le_of_lintegral_closedBall_le {F : Type*} [NormedAddCommGroup F]
    (x : Ambient (n + 1)) {p : ℝ} (hp0 : 0 < p)
    {G : Ambient (n + 1) → F} {ρ ε : ℝ} (hε : 0 ≤ ε)
    (hG : AEStronglyMeasurable G (volume.restrict (ball x ρ)))
    (H : ∫⁻ y : Ambient (n + 1) in closedBall x ρ, ‖G y‖ₑ ^ p ≤ ENNReal.ofReal ε *
        volume (closedBall x ρ)) :
    eLpNorm G (ENNReal.ofReal p) (volume.restrict (ball x ρ)) ≤
      ENNReal.ofReal (ε ^ (1 / p)) * (volume (ball x ρ)) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hG,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_rpow_of_nonneg hε (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ y in ball x ρ, ‖G y‖ₑ ^ p ≤ ∫⁻ y in closedBall x ρ, ‖G y‖ₑ ^ p :=
        lintegral_mono_set ball_subset_closedBall
    _ ≤ _ := H
    _ = _ := by rw [Measure.addHaar_closedBall_eq_addHaar_ball]

end Lebesgue

section MeanLimit

variable {n : ℕ}

/-- If `x` is a Lebesgue point of `f` (in `L¹`), then the means of `f - f x - ⟪a, · - x⟫` over
`B(x, ρ)` tend to `0` as `ρ → 0⁺`. -/
theorem tendsto_setAverage_affine (x : Ambient (n + 1)) {R : ℝ} (hR : 0 < R)
    {f : Ambient (n + 1) → ℝ} (hf : IntegrableOn f (ball x R) volume) (c : ℝ)
    (a : Ambient (n + 1))
    (hleb : Tendsto (fun ρ : ℝ => ⨍ y in closedBall x ρ, ‖f y - c‖ ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ : ℝ => ⨍ y in ball x ρ, (f y - c - ⟪a, y - x⟫_ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hT : Tendsto (fun ρ : ℝ => (⨍ y in closedBall x ρ, ‖f y - c‖ ^ (1 : ℝ)) + ‖a‖ * ρ)
      (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ρ : ℝ => ‖a‖ * ρ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ρ : ℝ => ‖a‖ * ρ) (𝓝 0) (𝓝 (‖a‖ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using hleb.add h2
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  have hsubc : closedBall x ρ ⊆ ball x R := closedBall_subset_ball hρ.2
  have hsubb : ball x ρ ⊆ closedBall x ρ := ball_subset_closedBall
  have hfc : IntegrableOn (fun y => ‖f y - c‖) (closedBall x ρ) volume :=
    ((hf.mono_set hsubc).sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hfb : IntegrableOn (fun y => ‖f y - c‖) (ball x ρ) volume := hfc.mono_set hsubb
  have hVb : 0 < volume.real (ball x ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hρ0).ne' measure_ball_lt_top.ne
  have hVeq : volume.real (closedBall x ρ) = volume.real (ball x ρ) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball]
  have hpt : ∀ y ∈ ball x ρ, ‖f y - c - ⟪a, y - x⟫_ℝ‖ ≤ ‖f y - c‖ + ‖a‖ * ρ := by
    intro y hy
    have h1 : ‖⟪a, y - x⟫_ℝ‖ ≤ ‖a‖ * ρ := by
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      exact (mem_ball_iff_norm.1 hy).le
    calc ‖f y - c - ⟪a, y - x⟫_ℝ‖ ≤ ‖f y - c‖ + ‖⟪a, y - x⟫_ℝ‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  have hI : ∫ y in ball x ρ, ‖f y - c - ⟪a, y - x⟫_ℝ‖ ≤
      ∫ y in ball x ρ, (‖f y - c‖ + ‖a‖ * ρ) :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
      (hfb.add (integrableOn_const measure_ball_lt_top.ne))
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hpt))
  have hI2 : ∫ y in ball x ρ, (‖f y - c‖ + ‖a‖ * ρ) =
      (∫ y in ball x ρ, ‖f y - c‖) + volume.real (ball x ρ) * (‖a‖ * ρ) := by
    rw [integral_add hfb (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      smul_eq_mul]
  have hI3 : ∫ y in ball x ρ, ‖f y - c‖ ≤ ∫ y in closedBall x ρ, ‖f y - c‖ :=
    setIntegral_mono_set hfc (Eventually.of_forall fun y => norm_nonneg _)
      (Eventually.of_forall hsubb)
  rw [Real.norm_eq_abs, setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hVb)]
  simp only [Real.rpow_one, setAverage_eq, smul_eq_mul, hVeq]
  calc (volume.real (ball x ρ))⁻¹ * |∫ y in ball x ρ, (f y - c - ⟪a, y - x⟫_ℝ)|
      ≤ (volume.real (ball x ρ))⁻¹ * ∫ y in ball x ρ, ‖f y - c - ⟪a, y - x⟫_ℝ‖ := by
        gcongr
        exact norm_integral_le_integral_norm (fun y => f y - c - ⟪a, y - x⟫_ℝ)
    _ ≤ (volume.real (ball x ρ))⁻¹ *
          ((∫ y in closedBall x ρ, ‖f y - c‖) + volume.real (ball x ρ) * (‖a‖ * ρ)) := by
        gcongr
        linarith [hI, hI2, hI3]
    _ = _ := by
        field_simp

end MeanLimit

section Final

variable {n : ℕ}

/-- **The bound on the radius `r`.** If `φ ∈ L^s(B(x, r))` has `L^s` oscillation at most
`D |B|^{1/p}` on `B = B(x, r)`, where `1/p = 1/s + 1/(n+1)`, then
`(⨍_B |φ|^s)^{1/s} ≤ D r |B(0, 1)|^{1/(n+1)} + |⨍_B φ|`. -/
theorem laverage_rpow_le_add (x : Ambient (n + 1)) {r : ℝ} (hr : 0 < r)
    {φ : Ambient (n + 1) → ℝ} {s p : ℝ} (hs : 1 ≤ s)
    (hrel : 1 / p = 1 / s + 1 / ((n : ℝ) + 1))
    (hφ : MemLp φ (ENNReal.ofReal s) (volume.restrict (ball x r))) {D : ℝ≥0∞}
    (hE : eLpNorm (fun y => φ y - ⨍ z in ball x r, φ z) (ENNReal.ofReal s)
      (volume.restrict (ball x r)) ≤ D * (volume (ball x r)) ^ (1 / p)) :
    (⨍⁻ y in ball x r, ‖φ y‖ₑ ^ s ∂volume) ^ (1 / s) ≤
      D * (ENNReal.ofReal r * (volume (ball (0 : Ambient (n + 1)) 1)) ^ (1 / ((n : ℝ) + 1))) +
        ENNReal.ofReal |⨍ z in ball x r, φ z| := by
  have hs0 : 0 < s := by linarith
  set V := volume (ball x r) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball x r)) := ⟨by simp [measure_ball_lt_top]⟩
  have hμ : (volume.restrict (ball x r)) univ = V := Measure.restrict_apply_univ _
  have hmeas : AEStronglyMeasurable φ (volume.restrict (ball x r)) := hφ.aestronglyMeasurable
  rw [laverage_rpow_eq hmeas hs0, hμ]
  have hκ : V ^ (1 / ((n : ℝ) + 1)) =
      ENNReal.ofReal r * (volume (ball (0 : Ambient (n + 1)) 1)) ^ (1 / ((n : ℝ) + 1)) :=
    volume_ball_rpow_inv x hr
  set A := ⨍ z in ball x r, φ z with hA
  have hsplit : eLpNorm φ (ENNReal.ofReal s) (volume.restrict (ball x r)) ≤
      eLpNorm (fun y => φ y - A) (ENNReal.ofReal s) (volume.restrict (ball x r)) +
        eLpNorm (fun _ => A) (ENNReal.ofReal s) (volume.restrict (ball x r)) := by
    have e : (fun y => φ y - A) + (fun _ => A) = φ := by funext y; simp
    have := eLpNorm_add_le (μ := volume.restrict (ball x r)) (p := ENNReal.ofReal s)
      (f := fun y => φ y - A) (g := fun _ => A) (ENNReal.one_le_ofReal.2 hs)
    rwa [e] at this
  have hconst : eLpNorm (fun _ => A) (ENNReal.ofReal s) (volume.restrict (ball x r)) =
      ENNReal.ofReal |A| * V ^ (1 / s) := by
    rw [eLpNorm_const' _ (by simpa using hs0) ENNReal.ofReal_ne_top, hμ,
      ENNReal.toReal_ofReal hs0.le, Real.enorm_eq_ofReal_abs]
  have hsp : 1 / p = 1 / s + 1 / ((n : ℝ) + 1) := hrel
  have hVs0 : V ^ (1 / s) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hVst : V ^ (1 / s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  have hinv : V⁻¹ ^ (1 / s) * V ^ (1 / s) = 1 := by
    rw [ENNReal.inv_rpow]; exact ENNReal.inv_mul_cancel hVs0 hVst
  have hinv2 : V⁻¹ ^ (1 / s) * V ^ (1 / p) = V ^ (1 / ((n : ℝ) + 1)) := by
    rw [hsp, ENNReal.rpow_add _ _ hV0 hVt, ← mul_assoc, hinv, one_mul]
  calc V⁻¹ ^ (1 / s) * eLpNorm φ (ENNReal.ofReal s) (volume.restrict (ball x r))
      ≤ V⁻¹ ^ (1 / s) * (D * V ^ (1 / p) + ENNReal.ofReal |A| * V ^ (1 / s)) := by
        gcongr
        exact hsplit.trans (by rw [hconst]; gcongr)
    _ = D * (V⁻¹ ^ (1 / s) * V ^ (1 / p)) + ENNReal.ofReal |A| * (V⁻¹ ^ (1 / s) * V ^ (1 / s)) := by
        ring
    _ = _ := by rw [hinv, hinv2, hκ, mul_one]

end Final

section Pointwise

variable {n : ℕ}

/-- **Theorem 6.2 at a good point.** Let `u ∈ W^{1,p}(Ω)`, `1 ≤ p < n + 1`, and let `x ∈ Ω` be a
Lebesgue point of `u` and a `p`-Lebesgue point of `∇u`. Then
`(⨍_{B(x,r)} |u - u(x) - ⟪∇u(x), · - x⟫|^{p*})^{1/p*} = o(r)` as `r → 0⁺`. -/
theorem tendsto_lpstar_of_lebesgue {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens (Ambient (n + 1))}
    (u : W1p volume Ω (ENNReal.ofReal p)) {x : Ambient (n + 1)} (hx : x ∈ (Ω : Set _))
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∫⁻ y : Ambient (n + 1) in closedBall x ρ,
          ‖TauCeti.W1p.gradient u y - TauCeti.W1p.gradient u x‖ₑ ^ p ≤
        ENNReal.ofReal ε * volume (closedBall x ρ))
    (hf : Tendsto (fun ρ : ℝ => ⨍ y in closedBall x ρ,
      ‖TauCeti.W1p.value u y - TauCeti.W1p.value u x‖ ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      (⨍⁻ y in ball x r, ‖TauCeti.W1p.value u y - TauCeti.W1p.value u x -
          ⟪TauCeti.W1p.gradient u x, y - x⟫_ℝ‖ₑ ^ (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume) ^
        (((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p))) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < (n : ℝ) + 1 - p := by linarith
  set ps : ℝ := ((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p) with hps
  have hps0 : 0 < ps := by positivity
  have hps1 : p ≤ ps := by
    rw [hps, le_div_iff₀ hd]; nlinarith
  have e1 : ((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p) = 1 / ps := by
    rw [hps]; field_simp
  have hrel : 1 / p = 1 / ps + 1 / ((n : ℝ) + 1) := by
    rw [hps]; field_simp; ring
  have hps1' : 1 ≤ ps := hp.trans hps1
  rw [e1]
  obtain ⟨C₀, hC₀, hP⟩ := exists_poincare_shifted (n := n) hp hpn
  set ω : ℝ≥0∞ := volume (ball (0 : Ambient (n + 1)) 1) with hω
  set κ : ℝ := 1 / ((n : ℝ) + 1) with hκ
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  have hωκ : ω ^ κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by rw [hκ]; positivity) hωt
  set K : ℝ := (C₀ * ENNReal.ofReal (2 ^ (n + 1)) * ω ^ κ).toReal with hK
  set M : ℝ := (C₀ * ω ^ κ).toReal + 2 * K with hM
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ M := by positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = η.toReal := ⟨_, rfl⟩
  have hη'0 : 0 < η' := hη' ▸ ENNReal.toReal_pos hη.ne' hηt
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = η' / (M + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hMt : M * t ≤ η' := by
    rw [ht, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = t ^ p := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ Real.rpow_pos_of_pos ht0 p
  have hεt' : ε ^ (1 / p) = t := by
    rw [hε, ← Real.rpow_mul ht0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hg ε hε0)
  have hδ0 : 0 < δ := hδ
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = min (δ / 2) (R / 2) := ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := by rw [hr₀]; positivity
  have hsubΩ : ∀ ρ, ρ ≤ r₀ → ball x ρ ⊆ (Ω : Set (Ambient (n + 1))) := fun ρ hρ =>
    (ball_subset_ball (hρ.trans ((hr₀ ▸ min_le_right _ _).trans (by linarith)))).trans hRsub
  have hfI : IntegrableOn (TauCeti.W1p.value u) (ball x R) volume := by
    have h1 : MemLp (TauCeti.W1p.value u) (ENNReal.ofReal p) (volume.restrict (ball x R)) :=
      (Lp.memLp _).mono_measure (Measure.restrict_mono hRsub le_rfl)
    have : IsFiniteMeasure (volume.restrict (ball x R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
    exact memLp_one_iff_integrable.1 (h1.mono_exponent h1p)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun ρ => ⨍ y in ball x ρ, (TauCeti.W1p.value u y -
    TauCeti.W1p.value u x - ⟪TauCeti.W1p.gradient u x, y - x⟫_ℝ) := ⟨_, rfl⟩
  have hAlim : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    rw [hA]; exact tendsto_setAverage_affine x hR hfI (TauCeti.W1p.value u x)
      (TauCeti.W1p.gradient u x) hf
  have hkey : ∀ ρ, 0 < ρ → ρ ≤ r₀ →
      MemLp (fun y => TauCeti.W1p.value u y - TauCeti.W1p.value u x -
          ⟪TauCeti.W1p.gradient u x, y - x⟫_ℝ) (ENNReal.ofReal ps) (volume.restrict (ball x ρ)) ∧
        eLpNorm (fun y => (TauCeti.W1p.value u y - TauCeti.W1p.value u x -
          ⟪TauCeti.W1p.gradient u x, y - x⟫_ℝ) - ⨍ z in ball x ρ, (TauCeti.W1p.value u z -
          TauCeti.W1p.value u x - ⟪TauCeti.W1p.gradient u x, z - x⟫_ℝ))
        (ENNReal.ofReal ps) (volume.restrict (ball x ρ)) ≤
        (C₀ * ENNReal.ofReal t) * (volume (ball x ρ)) ^ (1 / p) := by
    intro ρ hρ hρr
    have hsub := hsubΩ ρ hρr
    have hδρ : ρ ∈ Ioo 0 δ := ⟨hρ, by
      have : ρ ≤ δ / 2 := hρr.trans (hr₀ ▸ min_le_left _ _)
      linarith⟩
    have hHρ := hδsub hδρ
    obtain ⟨hmem, hnorm⟩ := hP u x hρ hsub (TauCeti.W1p.value u x) (TauCeti.W1p.gradient u x)
    have hgm : AEStronglyMeasurable
        (fun y => TauCeti.W1p.gradient u y - TauCeti.W1p.gradient u x)
        (volume.restrict (ball x ρ)) :=
      ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).mono_measure
        (Measure.restrict_mono hsub le_rfl)).sub aestronglyMeasurable_const
    have hN := eLpNorm_le_of_lintegral_closedBall_le x hp0 hε0.le hgm hHρ
    rw [hεt'] at hN
    have hE : eLpNorm (fun y => (TauCeti.W1p.value u y - TauCeti.W1p.value u x -
          ⟪TauCeti.W1p.gradient u x, y - x⟫_ℝ) - ⨍ z in ball x ρ, (TauCeti.W1p.value u z -
          TauCeti.W1p.value u x - ⟪TauCeti.W1p.gradient u x, z - x⟫_ℝ))
        (ENNReal.ofReal ps) (volume.restrict (ball x ρ)) ≤
        (C₀ * ENNReal.ofReal t) * (volume (ball x ρ)) ^ (1 / p) :=
      hnorm.trans (by rw [mul_assoc]; gcongr)
    exact ⟨hmem, hE⟩
  have hstep : ∀ ρ, 0 < ρ → ρ ≤ r₀ → |A ρ - A (ρ / 2)| ≤ K * t * ρ := by
    intro ρ hρ hρr
    obtain ⟨hmem, hE⟩ := hkey ρ hρ hρr
    have hst := ofReal_abs_setAverage_half_sub_le x hρ hps1' hrel hmem hE
    have hfin : C₀ * ENNReal.ofReal (2 ^ (n + 1)) * ω ^ κ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top) hωκ
    have hrhs : ENNReal.ofReal (2 ^ (n + 1)) * (C₀ * ENNReal.ofReal t) *
        (ENNReal.ofReal ρ * ω ^ κ) = ENNReal.ofReal (K * t * ρ) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK0, hK,
        ENNReal.ofReal_toReal hfin]
      ring
    rw [hrhs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hst
    rw [hA]
    simp only
    rw [abs_sub_comm]
    exact hst
  have hbound : ∀ r, 0 < r → r ≤ r₀ → |A r| ≤ 2 * K * t * r := fun r hr hrr =>
    abs_le_of_dyadic hK0 ht0.le hstep hAlim hr hrr
  filter_upwards [Ioo_mem_nhdsGT hr₀0] with r hr
  have hr0 : 0 < r := hr.1
  have hrr : r ≤ r₀ := hr.2.le
  obtain ⟨hmem, hE⟩ := hkey r hr0 hrr
  have hlin := laverage_rpow_le_add x hr0 hps1' hrel hmem hE
  have hAr := hbound r hr0 hrr
  have hCω : C₀ * ω ^ κ ≠ ⊤ := ENNReal.mul_ne_top hC₀ hωκ
  have hAr' : ENNReal.ofReal |⨍ z in ball x r, (TauCeti.W1p.value u z - TauCeti.W1p.value u x -
      ⟪TauCeti.W1p.gradient u x, z - x⟫_ℝ)| ≤ ENNReal.ofReal (2 * K * t * r) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [hA] using hAr
  calc ENNReal.ofReal r⁻¹ * _
      ≤ ENNReal.ofReal r⁻¹ * ((C₀ * ENNReal.ofReal t) * (ENNReal.ofReal r * ω ^ κ) +
          ENNReal.ofReal (2 * K * t * r)) := by gcongr; exact hlin.trans (by gcongr)
    _ = ENNReal.ofReal (M * t) := by
        have h1 : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr0.ne', ENNReal.ofReal_one]
        have h2 : ENNReal.ofReal r⁻¹ * ENNReal.ofReal (2 * K * t * r) =
            ENNReal.ofReal (2 * K * t) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        rw [mul_add, h2, hM, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCω]
        congr 1
        calc ENNReal.ofReal r⁻¹ * (C₀ * ENNReal.ofReal t * (ENNReal.ofReal r * ω ^ κ))
            = (C₀ * ω ^ κ * ENNReal.ofReal t) * (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) := by
              ring
          _ = C₀ * ω ^ κ * ENNReal.ofReal t := by rw [h1, mul_one]
          _ = _ := rfl
    _ ≤ η := by
        rw [← ENNReal.ofReal_toReal hηt]
        exact ENNReal.ofReal_le_ofReal (hη' ▸ hMt)

end Pointwise

section Global

variable {n : ℕ}

/-- **Theorem 6.2 on an open set.** If `u ∈ W^{1,p}(Ω)`, `1 ≤ p < n + 1`, then for almost every
`x ∈ Ω`, `(⨍_{B(x,r)} |u - u(x) - ⟪∇u(x), · - x⟫|^{p*})^{1/p*} = o(r)` as `r → 0⁺`. -/
theorem ae_tendsto_lpstar_w1p {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens (Ambient (n + 1))}
    (u : W1p volume Ω (ENNReal.ofReal p)) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Ambient (n + 1)))),
      Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
        (⨍⁻ y in ball x r, ‖TauCeti.W1p.value u y - TauCeti.W1p.value u x -
          ⟪TauCeti.W1p.gradient u x, y - x⟫_ℝ‖ₑ ^ (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume) ^
          (((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p))) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  set Gc : Ambient (n + 1) → Ambient (n + 1) :=
    (Ω : Set (Ambient (n + 1))).indicator (TauCeti.W1p.gradient u) with hGc
  set Fc : Ambient (n + 1) → ℝ := (Ω : Set (Ambient (n + 1))).indicator (TauCeti.W1p.value u)
    with hFc
  have hGp : MemLp Gc (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp _)
  have hFp : MemLp Fc (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp _)
  have hGK : ∀ K : Set (Ambient (n + 1)), IsCompact K →
      MemLp Gc (ENNReal.ofReal p) (volume.restrict K) := fun K _ =>
    hGp.mono_measure Measure.restrict_le_self
  have hFK : ∀ K : Set (Ambient (n + 1)), IsCompact K →
      MemLp Fc (ENNReal.ofReal 1) (volume.restrict K) := by
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    rw [ENNReal.ofReal_one]
    exact (hFp.mono_measure Measure.restrict_le_self).mono_exponent h1p
  have hL := ae_eventually_lintegral_enorm_sub_le (n := n + 1) hp hGK
  have hF := AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow (n := n + 1) (μ := volume) le_rfl hFK
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
  filter_upwards [hL, hF] with x hx hxF hxΩ
  refine tendsto_lpstar_of_lebesgue hp hpn u hxΩ ?_ ?_
  · intro ε hε
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    filter_upwards [hx ε hε, Ioo_mem_nhdsGT hR] with ρ h1 h2
    have hsub : closedBall x ρ ⊆ (Ω : Set (Ambient (n + 1))) := fun z hz =>
      hRsub (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) h2.2))
    have hGcx : Gc x = TauCeti.W1p.gradient u x := Set.indicator_of_mem hxΩ _
    refine le_of_eq_of_le ?_ h1
    refine setLIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
    rw [hGcx, hGc, Set.indicator_of_mem (hsub hz)]
  · obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    refine hxF.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with ρ h2
    have hsub : closedBall x ρ ⊆ (Ω : Set (Ambient (n + 1))) := fun z hz =>
      hRsub (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) h2.2))
    have hFcx : Fc x = TauCeti.W1p.value u x := Set.indicator_of_mem hxΩ _
    refine setAverage_congr_fun measurableSet_closedBall (Eventually.of_forall fun z hz => ?_)
    rw [hFcx, hFc, Set.indicator_of_mem (hsub hz)]

end Global

section Main

variable {n : ℕ}

/-- **Theorem 6.2** (Evans–Gariepy, Section 6.1.2, p. 260: `L^{p*}` differentiability for Sobolev
functions). Let `f` be locally in `W^{1,p}(ℝ^{n+1})`, `1 ≤ p < n + 1`, with weak gradient `g`: every
point has an open neighbourhood `U` and an element `w` of `W^{1,p}(U)` whose value is `f` and whose
gradient is `g` almost everywhere on `U`. Then for almost every `x`,
`(⨍_{B(x,r)} |f(y) - f(x) - ⟪g(x), y - x⟫|^{p*} dy)^{1/p*} = o(r)` as `r → 0⁺`, where
`p* = (n + 1) p / (n + 1 - p)`. -/
theorem ae_tendsto_lpstar_of_locally_w1p {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {f : Ambient (n + 1) → ℝ}
    {g : Ambient (n + 1) → Ambient (n + 1)}
    (hloc : ∀ x, ∃ U : Opens (Ambient (n + 1)), x ∈ U ∧ ∃ w : W1p volume U (ENNReal.ofReal p),
      ⇑(TauCeti.W1p.value w) =ᵐ[volume.restrict (U : Set (Ambient (n + 1)))] f ∧
        ⇑(TauCeti.W1p.gradient w) =ᵐ[volume.restrict (U : Set (Ambient (n + 1)))] g) :
    ∀ᵐ x, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      (⨍⁻ y in ball x r, ‖f y - f x - ⟪g x, y - x⟫_ℝ‖ₑ ^
        (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume) ^
        (((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p))) (𝓝[>] 0) (𝓝 0) := by
  choose U hxU w hw using hloc
  refine ae_of_forall_restrict_of_mem U hxU fun x => ?_
  filter_upwards [ae_tendsto_lpstar_w1p hp hpn (w x), (hw x).1, (hw x).2,
    self_mem_ae_restrict (U x).isOpen.measurableSet] with z h1 hf hg hzU
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 (U x).isOpen z hzU
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hsub : ball z r ⊆ (U x : Set (Ambient (n + 1))) :=
    (ball_subset_ball hr.2.le).trans hRsub
  have hy := ae_restrict_of_ae_restrict_of_subset hsub (hw x).1
  have hyg := ae_restrict_of_ae_restrict_of_subset hsub (hw x).2
  have hlav : ⨍⁻ y in ball z r, ‖TauCeti.W1p.value (w x) y - TauCeti.W1p.value (w x) z -
          ⟪TauCeti.W1p.gradient (w x) z, y - z⟫_ℝ‖ₑ ^
          (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume =
      ⨍⁻ y in ball z r, ‖f y - f z - ⟪g z, y - z⟫_ℝ‖ₑ ^
          (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume := by
    refine laverage_congr ?_
    filter_upwards [hy] with y hy1
    rw [hy1, hf, hg]
  rw [hlav]

end Main

end

end AnalysisBase.Sobolev
