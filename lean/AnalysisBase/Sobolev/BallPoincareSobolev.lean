/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Sobolev.LipschitzPoincare
import AnalysisBase.Sobolev.BallScaling
import AnalysisBase.Domains.LipschitzBoundaryBall

/-!
# Evans–Gariepy Theorem 4.9: Poincaré's inequality on balls, exponent `p*`

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), Theorem 4.9
(p. 165). Statements are in `docs/proposals/EG-FINE-PROPERTIES-1.md`.
-/

open MeasureTheory Metric Set Filter AnalysisBase.Domains TopologicalSpace
open scoped ENNReal

namespace AnalysisBase.Sobolev

noncomputable section

/-- The open ball as an open set. -/
def ballOpens {n : ℕ} (x : Ambient (n + 1)) (r : ℝ) : Opens (Ambient (n + 1)) :=
  ⟨ball x r, isOpen_ball⟩

@[simp] theorem coe_ballOpens {n : ℕ} (x : Ambient (n + 1)) (r : ℝ) :
    (ballOpens x r : Set (Ambient (n + 1))) = ball x r := rfl

section Scaling

variable {n : ℕ} (x : Ambient (n + 1)) {r : ℝ} (hr : 0 < r)

theorem hasFDerivAt_scaleHomeo (y : Ambient (n + 1)) :
    HasFDerivAt (scaleHomeo x hr) ((r • ContinuousLinearMap.id ℝ (Ambient (n + 1)) :
      Ambient (n + 1) →L[ℝ] Ambient (n + 1))) y := by
  have := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add x
  exact this

theorem fderiv_scaleHomeo (y : Ambient (n + 1)) :
    fderiv ℝ (scaleHomeo x hr) y =
      (r • ContinuousLinearMap.id ℝ (Ambient (n + 1)) : Ambient (n + 1) →L[ℝ] Ambient (n + 1)) :=
  (hasFDerivAt_scaleHomeo x hr y).fderiv

theorem det_fderiv_scaleHomeo (y : Ambient (n + 1)) :
    (fderiv ℝ (scaleHomeo x hr) y).det = r ^ (n + 1) := by
  rw [fderiv_scaleHomeo]
  simp [ContinuousLinearMap.det, LinearMap.det_smul, finrank_euclideanSpace]

end Scaling

/-- Rescaling `u ∈ W^{1,p}(B(x, r))` to the unit ball: there is `g ∈ W^{1,p}(B(0, 1))` whose
value is `u ∘ Φ`, `Φ y = x + r y`, and whose gradient has the norm computed from the scaling. -/
theorem exists_scaled_w1p {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x : Ambient (n + 1))
    {r : ℝ} (hr : 0 < r) (u : W1p volume (ballOpens x r) p) :
    ∃ g : W1p volume (ballOpens (0 : Ambient (n + 1)) 1) p,
      (TauCeti.W1p.value g =ᵐ[volume.restrict (ball (0 : Ambient (n + 1)) 1)]
        fun y => TauCeti.W1p.value u (scaleHomeo x hr y)) ∧
      ‖TauCeti.W1p.gradient g‖ₑ = ENNReal.ofReal r *
        (ENNReal.ofReal (r ^ (n + 1))⁻¹ ^ (1 / p).toReal * ‖TauCeti.W1p.gradient u‖ₑ) := by
  have hΦd : DifferentiableOn ℝ (scaleHomeo x hr) (ballOpens (0 : Ambient (n + 1)) 1 : Set _) :=
    fun y _ => (hasFDerivAt_scaleHomeo x hr y).differentiableAt.differentiableWithinAt
  have hmaps : MapsTo (scaleHomeo x hr) (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1)))
      (ballOpens x r : Set (Ambient (n + 1))) := fun y hy => by
    have hy' : y ∈ ball (0 : Ambient (n + 1)) 1 := hy
    rw [← scaleHomeo_preimage_ball x hr] at hy'
    exact hy'
  have hLn : ∀ y ∈ (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1))),
      ‖fderiv ℝ (scaleHomeo x hr) y‖ ≤ r := fun y _ => by
    rw [fderiv_scaleHomeo, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  have hdet : ∀ y ∈ (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1))),
      r ^ (n + 1) ≤ |(fderiv ℝ (scaleHomeo x hr) y).det| := fun y _ => by
    rw [det_fderiv_scaleHomeo, abs_of_pos (pow_pos hr _)]
  refine ⟨w1p_compL (U := ballOpens (0 : Ambient (n + 1)) 1) (V := ballOpens x r)
    (scaleHomeo x hr) hp hΦd (scaleHomeo x hr).injective.injOn hmaps hLn (pow_pos hr _) hdet u,
    w1p_value_compL_ae (U := ballOpens (0 : Ambient (n + 1)) 1) (V := ballOpens x r)
    (scaleHomeo x hr) hp hΦd (scaleHomeo x hr).injective.injOn hmaps hLn (pow_pos hr _) hdet u,
    ?_⟩
  have hgrad := w1p_gradient_compL_ae (U := ballOpens (0 : Ambient (n + 1)) 1)
    (V := ballOpens x r)
    (scaleHomeo x hr) hp hΦd (scaleHomeo x hr).injective.injOn hmaps hLn (pow_pos hr _) hdet u
  have hadj : ∀ v : Ambient (n + 1),
      (r • ContinuousLinearMap.id ℝ (Ambient (n + 1)) :
        Ambient (n + 1) →L[ℝ] Ambient (n + 1)).adjoint v = r • v := by
    intro v
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [inner_smul_left, inner_smul_right]
  rw [Lp.enorm_def, Lp.enorm_def]
  have e1 := eLpNorm_congr_ae (p := p) hgrad
  have e2 : (fun y => (fderiv ℝ (scaleHomeo x hr) y).adjoint
      (TauCeti.W1p.gradient u (scaleHomeo x hr y))) =
      r • ((⇑(TauCeti.W1p.gradient u)) ∘ scaleHomeo x hr) := by
    funext y
    rw [fderiv_scaleHomeo, hadj]
    rfl
  rw [e1, e2, eLpNorm_const_smul]
  refine (congrArg (‖r‖ₑ * ·) (eLpNorm_comp_scaleHomeo x hr (f := ⇑(TauCeti.W1p.gradient u)) hp
    (Lp.aestronglyMeasurable _))).trans ?_
  simp only [smul_eq_mul]
  rw [Real.enorm_eq_ofReal hr.le]
  rfl

/-- **Theorem 4.9, unnormalised form** (Evans–Gariepy, p. 165): for `1 ≤ p < n + 1` and
`1 / q = 1 / p - 1 / (n + 1)`, there is `C`, depending only on `n` and `p`, with
`‖u - ⨍_B u‖_{L^q(B)} ≤ C ‖∇u‖_{L^p(B)}` for every ball `B` and every `u ∈ W^{1,p}(B)`. The norms
are not averaged, so the constant does not depend on the radius. -/
theorem ball_poincare_sobolev_unnorm {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hq1 : 1 ≤ q) (hq : q ≠ ⊤) (hpq : p⁻¹ = q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (x : Ambient (n + 1)) {r : ℝ} (hr : 0 < r)
      (u : W1p volume (ballOpens x r) p),
      eLpNorm (fun y => TauCeti.W1p.value u y - ⨍ z in ball x r, TauCeti.W1p.value u z) q
        (volume.restrict (ball x r)) ≤ C * ‖TauCeti.W1p.gradient u‖ₑ := by
  have hb : Bornology.IsBounded (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1))) :=
    (isBounded_ball : Bornology.IsBounded (ball (0 : Ambient (n + 1)) 1))
  have hc : IsConnected (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1))) :=
    (⟨nonempty_ball.2 one_pos, (convex_ball _ _).isPreconnected⟩ :
      IsConnected (ball (0 : Ambient (n + 1)) 1))
  have hL : HasLipschitzBoundary (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1))) :=
    (hasLipschitzBoundary_ball 0 one_pos : HasLipschitzBoundary (ball (0 : Ambient (n + 1)) 1))
  obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary
    (Ω := ballOpens (0 : Ambient (n + 1)) 1) hb hc hL hq1 hq hpq.le (p := p)
  refine ⟨C, hC, fun x r hr u => ?_⟩
  obtain ⟨g, hval, hR⟩ := exists_scaled_w1p hp x hr u
  have h1 := hCf g
  set A0 := ⨍ z in ball x r, TauCeti.W1p.value u z with hA0
  have hF : AEStronglyMeasurable (fun z => TauCeti.W1p.value u z - A0)
      (volume.restrict (ball x r)) :=
    (Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const
  have havg : ⨍ z in (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1))),
      TauCeti.W1p.value g z = A0 := by
    have := average_congr (μ := volume.restrict (ballOpens (0 : Ambient (n + 1)) 1 :
      Set (Ambient (n + 1)))) hval
    rw [this]
    exact setAverage_comp_scaleHomeo x hr (TauCeti.W1p.value u)
  have hL : eLpNorm (fun y => TauCeti.W1p.value g y - ⨍ z in
      (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1))), TauCeti.W1p.value g z) q
      (volume.restrict (ballOpens (0 : Ambient (n + 1)) 1 : Set (Ambient (n + 1)))) =
      ENNReal.ofReal (r ^ (n + 1))⁻¹ ^ (1 / q).toReal •
        eLpNorm (fun y => TauCeti.W1p.value u y - A0) q (volume.restrict (ball x r)) := by
    rw [← eLpNorm_comp_scaleHomeo x hr hq hF]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hval] with y hy
    simp only [havg, Function.comp]
    exact congrArg (· - A0) hy
  rw [hL, hR] at h1
  have hq0 : q ≠ 0 := (lt_of_lt_of_le one_pos hq1).ne'
  have hexp : (1 / p).toReal = (1 / q).toReal + 1 / ((n : ℝ) + 1) := by
    have h := congrArg ENNReal.toReal hpq
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq0) (by simp)] at h
    have e : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / ((n : ℝ) + 1) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; ring
    rw [e] at h
    simpa [one_div, ENNReal.toReal_inv] using h
  set t : ℝ := (r ^ (n + 1))⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have hrt : t ^ (1 / ((n : ℝ) + 1)) = r⁻¹ := by
    rw [ht, Real.inv_rpow (pow_nonneg hr.le _), ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    push_cast
    rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  have hcb : ENNReal.ofReal t ^ (1 / p).toReal =
      ENNReal.ofReal t ^ (1 / q).toReal * ENNReal.ofReal r⁻¹ := by
    rw [hexp, ENNReal.rpow_add_of_nonneg _ _ ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_pos ht0 (p := 1 / ((n : ℝ) + 1)), hrt]
  set c := ENNReal.ofReal t ^ (1 / q).toReal with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht0) ENNReal.ofReal_ne_top).ne'
  have hctop : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hrr : ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  rw [hcb, smul_eq_mul] at h1
  refine (ENNReal.mul_le_mul_iff_left hc0 hctop).1 ?_
  rw [mul_comm _ c, mul_comm _ c]
  calc c * eLpNorm (fun y => TauCeti.W1p.value u y - A0) q (volume.restrict (ball x r))
      ≤ C * (ENNReal.ofReal r * (c * ENNReal.ofReal r⁻¹ * ‖TauCeti.W1p.gradient u‖ₑ)) := h1
    _ = C * ((ENNReal.ofReal r * ENNReal.ofReal r⁻¹) * (c * ‖TauCeti.W1p.gradient u‖ₑ)) := by
        ring
    _ = c * (C * ‖TauCeti.W1p.gradient u‖ₑ) := by rw [hrr]; ring

end

end AnalysisBase.Sobolev
