/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BallPoincareSobolev

/-!
# Evans–Gariepy Theorem 4.9, averaged form

The book's form of Theorem 4.9 (p. 165): for `1 ≤ p < n` there is `C₂(p, n)` with
`(⨍_{B(x,r)} |f - (f)_{x,r}|^{p*} dy)^{1/p*} ≤ C₂ r (⨍_{B(x,r)} |Df|^p dy)^{1/p}` for every ball
and every `f ∈ W^{1,p}(B°(x,r))`. Here the dimension is `n + 1`, so that `n + 1 ≥ 2`. The inequality
is in `lintegral` form, so that finiteness of the left side is part of the claim.
-/

open MeasureTheory Metric Set Filter AnalysisBase.Domains
open scoped ENNReal

namespace AnalysisBase.Sobolev

noncomputable section

/-- The `1/s`-th power of the `s`-th power average is the normalised `L^s` norm. -/
theorem laverage_rpow_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f : α → F} (hf : AEStronglyMeasurable f μ) {s : ℝ} (hs : 0 < s) :
    (⨍⁻ x, ‖f x‖ₑ ^ s ∂μ) ^ (1 / s) =
      (μ univ)⁻¹ ^ (1 / s) * eLpNorm f (ENNReal.ofReal s) μ := by
  rw [laverage_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hs)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hs.le, ENNReal.div_eq_inv_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- The Sobolev exponent: `1 / p = 1 / p* + 1 / (n + 1)` for `p* = (n + 1) p / (n + 1 - p)`. -/
theorem exponent_relation {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1) :
    (ENNReal.ofReal p)⁻¹ =
      (ENNReal.ofReal (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)))⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < (n : ℝ) + 1 - p := by linarith
  set ps : ℝ := ((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p) with hps
  have hps0 : 0 < ps := by positivity
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((ENNReal.ofReal p)⁻¹).toReal = ((ENNReal.ofReal ps)⁻¹).toReal +
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal hps0.le, ENNReal.toReal_natCast]
    push_cast
    rw [hps]
    field_simp
    ring
  rwa [← ENNReal.toReal_add (by simp [hps0]) (by simp), ENNReal.toReal_eq_toReal_iff'
    (by simp [hp0]) (ENNReal.add_ne_top.2 ⟨by simp [hps0], by simp⟩)] at h1

/-- The measure of a ball, to a power. -/
theorem volume_ball_rpow_inv {n : ℕ} (x : Ambient (n + 1)) {r : ℝ} (hr : 0 < r) :
    (volume (ball x r)) ^ (1 / ((n : ℝ) + 1)) =
      ENNReal.ofReal r * (volume (ball (0 : Ambient (n + 1)) 1)) ^ (1 / ((n : ℝ) + 1)) := by
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace, Fintype.card_fin,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos (pow_pos hr _),
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  push_cast
  rw [mul_one_div_cancel (by positivity), Real.rpow_one]

/-- **Theorem 4.9** (Evans–Gariepy, Section 4.5, p. 165), in the book's averaged form: for
`1 ≤ p < n + 1` there is a constant `C`, depending only on `n` and `p`, with
`(⨍_B |u - (u)_B|^{p*})^{1/p*} ≤ C r (⨍_B |∇u|^p)^{1/p}` for every ball `B = B(x, r)` and every
`u ∈ W^{1,p}(B)`, where `p* = (n + 1) p / (n + 1 - p)`. -/
theorem ball_sobolev_poincare {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (x : Ambient (n + 1)) {r : ℝ} (_ : 0 < r)
      (u : W1p volume (⟨ball x r, isOpen_ball⟩ : TopologicalSpace.Opens (Ambient (n + 1)))
        (ENNReal.ofReal p)),
      (⨍⁻ y in ball x r, ‖TauCeti.W1p.value u y - ⨍ z in ball x r, TauCeti.W1p.value u z‖ₑ ^
          (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume) ^
              (((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p)) ≤
        C * ENNReal.ofReal r *
          (⨍⁻ y in ball x r, ‖TauCeti.W1p.gradient u y‖ₑ ^ p ∂volume) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd : 0 < (n : ℝ) + 1 - p := by linarith
  set ps : ℝ := ((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p) with hps
  have hps0 : 0 < ps := by positivity
  have hps1 : p ≤ ps := by
    rw [hps, le_div_iff₀ hd]; nlinarith
  have hpq := exponent_relation (n := n) hp hpn
  obtain ⟨C0, hC0, hC⟩ := ball_poincare_sobolev_unnorm (n := n) (p := ENNReal.ofReal p)
    (q := ENNReal.ofReal ps) ENNReal.ofReal_ne_top (ENNReal.one_le_ofReal.2 (hp.trans hps1))
    ENNReal.ofReal_ne_top hpq
  refine ⟨C0 * (volume (ball (0 : Ambient (n + 1)) 1)) ^ (1 / ((n : ℝ) + 1)),
    ENNReal.mul_ne_top hC0 (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      measure_ball_lt_top.ne), fun x r hr u => ?_⟩
  have h := hC x hr u
  set V := volume (ball x r) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hμ : (volume.restrict (ball x r)) univ = V := Measure.restrict_apply_univ _
  have e1 : ((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p) = 1 / ps := by
    rw [hps]; field_simp
  have hFm : AEStronglyMeasurable (fun y => TauCeti.W1p.value u y -
      ⨍ z in ball x r, TauCeti.W1p.value u z) (volume.restrict (ball x r)) :=
    (Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const
  rw [e1, laverage_rpow_eq hFm hps0, laverage_rpow_eq (f := ⇑(TauCeti.W1p.gradient u))
    (μ := volume.restrict (ball x r)) (Lp.aestronglyMeasurable _) hp0, hμ]
  have hG : ‖TauCeti.W1p.gradient u‖ₑ =
      eLpNorm (⇑(TauCeti.W1p.gradient u)) (ENNReal.ofReal p) (volume.restrict (ball x r)) :=
    Lp.enorm_def _
  rw [← hG]
  set c : ℝ := 1 / ((n : ℝ) + 1) with hc
  have hpsc : 1 / p = 1 / ps + c := by
    rw [hps, hc]; field_simp; ring
  have hV1 : V ^ (1 / p) = V ^ (1 / ps) * V ^ c := by
    rw [hpsc, ENNReal.rpow_add _ _ hV0 hVt]
  have hVc : V ^ c = ENNReal.ofReal r * (volume (ball (0 : Ambient (n + 1)) 1)) ^ c :=
    volume_ball_rpow_inv x hr
  have hVc0 : V ^ c ≠ 0 := by
    have : 0 < c := by rw [hc]; positivity
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hVct : V ^ c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by rw [hc]; positivity) hVt
  have hVs0 : V ^ (1 / ps) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hVst : V ^ (1 / ps) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  have hinv : V⁻¹ ^ (1 / ps) = V ^ c * V⁻¹ ^ (1 / p) := by
    rw [ENNReal.inv_rpow, ENNReal.inv_rpow, hV1, ENNReal.mul_inv (Or.inl hVs0) (Or.inl hVst),
      mul_comm (V ^ (1 / ps))⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hVc0 hVct, one_mul]
  calc V⁻¹ ^ (1 / ps) * eLpNorm (fun y => TauCeti.W1p.value u y -
        ⨍ z in ball x r, TauCeti.W1p.value u z) (ENNReal.ofReal ps) (volume.restrict (ball x r))
      ≤ V⁻¹ ^ (1 / ps) * (C0 * ‖TauCeti.W1p.gradient u‖ₑ) := by
        gcongr
        exact h
    _ = _ := by
        rw [hinv, hVc]
        ring

end

end AnalysisBase.Sobolev
