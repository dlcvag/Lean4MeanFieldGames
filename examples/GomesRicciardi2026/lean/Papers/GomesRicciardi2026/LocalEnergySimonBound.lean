/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergySimonBridge
import AnalysisBase.Sobolev.BoxSobolevPoincareEmbedding

/-!
# The hypotheses of Simon's theorem from bounds on the cylinder (packet P15, `lem81`, 2246-2247)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`. No new definition.

Simon's theorem (`simon_Lp_compact_approx`) asks for bounds of `∫₀ᵀ ‖u(t)‖_{L^r(Ω)} dt`,
`∫₀ᵀ ‖∂ᵢ u(t)‖_{L^r(Ω)} dt` and of `‖∂ₜ u‖_{L¹}`, that is, "`u` bounded in `L¹(0,T;W^{1,r}(Ω))`
and `u_t` bounded in `L¹(Q_T)`" (2246-2247). `simon_hyps_of_bounds` gets them from bounds on the
cylinder: `‖ζ‖_{L¹(Q_T)}`, `‖∂ᵢζ‖_{L^r(Q_T)}` (the gradient part of `L¹(W^{1,r})`) and
`‖∂ₜζ‖_{L¹(Q_T)}`. The bound of the *values* in `L¹(0,T;L^r)` is the tacit step: the
Sobolev-Poincare inequality on `Ω` for each slice (library `eLpNorm_le_of_contDiff_L1`),
`‖w‖_{L^{q₂}} ≤ C(‖w‖_{L¹} + ∑ ‖∂ᵢ w‖_{L^r})`, `q₂ > r`, then Hölder, integrated in `t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

section Bound

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ}

theorem fderiv_toCons_cons_succ {ζ : SpaceTime (n + 1) → ℝ} (hζ : ContDiff ℝ 1 ζ) (t : ℝ)
    (x : Point (n + 1)) (i : Fin (n + 1)) :
    fderiv ℝ (toCons ζ) (Fin.cons t x : Fin (n + 1 + 1) → ℝ) (Pi.single i.succ 1) =
      fderiv ℝ ζ (t, x) (0, Pi.single i 1) := by
  rw [fderiv_toCons_single_succ hζ]
  simp

theorem fderiv_toCons_cons_zero {ζ : SpaceTime (n + 1) → ℝ} (hζ : ContDiff ℝ 1 ζ) (t : ℝ)
    (x : Point (n + 1)) :
    fderiv ℝ (toCons ζ) (Fin.cons t x : Fin (n + 1 + 1) → ℝ) (Pi.single 0 1) =
      fderiv ℝ ζ (t, x) (1, 0) := by
  rw [fderiv_toCons_zero hζ]
  simp

/-- **The hypotheses of Simon's theorem from bounds on the cylinder** (see the file header). -/
theorem simon_hyps_of_bounds (hab : ∀ i, a i < b i) {r : ℝ} (hr : 1 ≤ r)
    {ζ : ℕ → SpaceTime (n + 1) → ℝ} (hζ : ∀ k, ContDiff ℝ 1 (ζ k)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h0 : ∀ k, ∫⁻ z, ‖ζ k z‖ₑ ∂(cylMeasure a b T) ≤ M)
    (hx : ∀ k i, ∫⁻ z, ‖fderiv ℝ (ζ k) z (0, Pi.single i 1)‖ₑ ^ r ∂(cylMeasure a b T) ≤ M)
    (ht : ∀ k, ∫⁻ z, ‖fderiv ℝ (ζ k) z (1, 0)‖ₑ ∂(cylMeasure a b T) ≤ M) :
    ∃ C : ℝ,
      (∀ k, ∫⁻ t in Icc 0 T, eLpNorm (fun x => toCons (ζ k) (Fin.cons t x)) (ENNReal.ofReal r)
        (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C) ∧
      (∀ k (i : Fin (n + 1)), ∫⁻ t in Icc 0 T,
        eLpNorm (fun x => fderiv ℝ (toCons (ζ k)) (Fin.cons t x) (Pi.single i.succ 1))
          (ENNReal.ofReal r) (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C) ∧
      (∀ k, eLpNorm (fun z => fderiv ℝ (toCons (ζ k)) z (Pi.single 0 1)) 1
        (volume.restrict (Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b))) ≤
          ENNReal.ofReal C) := by
  classical
  have hr0 : 0 < r := by linarith
  have hνe : boxMeasure a b = volume.restrict (Icc a b) :=
    AnalysisBase.Domains.boxMeasure_eq_restrict_Icc a b
  set ν : Measure (Point (n + 1)) := volume.restrict (Icc a b) with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  have hp1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  obtain ⟨q₂, hq₂, hq₂t, CS, hCS, hS⟩ := AnalysisBase.Sobolev.eLpNorm_le_of_contDiff_L1
    (a := a) (b := b) hab (r := ENNReal.ofReal r) ENNReal.ofReal_ne_top hp1
    ENNReal.ofReal_ne_top (hcrit_self hr)
  set K : ℝ≥0∞ := CS * ν Set.univ ^ (1 / (ENNReal.ofReal r).toReal - 1 / q₂.toReal) with hK
  have hexp : 0 ≤ 1 / (ENNReal.ofReal r).toReal - 1 / q₂.toReal := by
    have h0 : 0 < (ENNReal.ofReal r).toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le hp1).ne' ENNReal.ofReal_ne_top
    have : (ENNReal.ofReal r).toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂t hq₂.le
    exact sub_nonneg.2 (one_div_le_one_div_of_le h0 this)
  have hKt : K ≠ ⊤ :=
    ENNReal.mul_ne_top hCS (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _))
  -- measurability
  have hζm : ∀ k, Measurable (ζ k) := fun k => (hζ k).continuous.measurable
  have hdζ : ∀ k i, Measurable (fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1)) := fun k i =>
    (((hζ k).continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  have hdζt : ∀ k, Measurable (fun z => fderiv ℝ (ζ k) z (1, 0)) := fun k =>
    (((hζ k).continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  -- the slice functions of `t`
  have hmeas_a : ∀ k, Measurable (fun t : ℝ => eLpNorm (fun x => ζ k (t, x)) 1 ν) := by
    intro k
    have := AnalysisBase.TimeSpaces.measurable_sliceNorm ν (measurable_toCons (hζm k))
      one_ne_zero ENNReal.one_ne_top
    simpa only [toCons_cons] using this
  have hmeas_b : ∀ k (i : Fin (n + 1)), Measurable
      (fun t : ℝ => eLpNorm (fun x => fderiv ℝ (ζ k) (t, x) (0, Pi.single i 1))
        (ENNReal.ofReal r) ν) := by
    intro k i
    have hm : Measurable (fun z => fderiv ℝ (toCons (ζ k)) z (Pi.single i.succ 1)) :=
      (((contDiff_toCons (hζ k)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).measurable
    have := AnalysisBase.TimeSpaces.measurable_sliceNorm ν hm
      (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
    simpa only [fderiv_toCons_cons_succ (hζ k)] using this
  -- the bounds of the slice functions
  have ha : ∀ k, ∫⁻ t in Icc 0 T, eLpNorm (fun x => ζ k (t, x)) 1 ν ≤ M := by
    intro k
    have := lintegral_slice_eLpNorm_one (a := a) (b := b) (T := T) (hζm k)
    rw [hνe] at this
    rw [hν, this]; exact h0 k
  have hb : ∀ k i, ∫⁻ t in Icc 0 T, eLpNorm (fun x => fderiv ℝ (ζ k) (t, x) (0, Pi.single i 1))
      (ENNReal.ofReal r) ν ≤ ENNReal.ofReal T + M := by
    intro k i
    have := lintegral_slice_eLpNorm_le (a := a) (b := b) (T := T) (hdζ k i) hr
    rw [hνe] at this
    exact this.trans (by gcongr; exact hx k i)
  set Bn : ℝ≥0∞ := K * (M + ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal T + M)) +
    (ENNReal.ofReal T + M) + M with hBn
  have hBnt : Bn ≠ ⊤ := by
    simp only [hBn]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hKt
      (ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, hM⟩)⟩), ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hM⟩⟩, hM⟩
  refine ⟨Bn.toReal, ?_, ?_, ?_⟩
  · intro k
    rw [ENNReal.ofReal_toReal hBnt]
    -- the values: Sobolev-Poincare on every slice
    have hpt : ∀ t : ℝ, eLpNorm (fun x => ζ k (t, x)) (ENNReal.ofReal r) ν ≤
        K * (eLpNorm (fun x => ζ k (t, x)) 1 ν + ∑ i : Fin (n + 1),
          eLpNorm (fun x => fderiv ℝ (ζ k) (t, x) (0, Pi.single i 1)) (ENNReal.ofReal r) ν) := by
      intro t
      have hw : ContDiff ℝ 1 (fun x : Point (n + 1) => ζ k (t, x)) :=
        (hζ k).comp (contDiff_const.prodMk contDiff_id)
      have h1 := hS _ hw
      simp only [fderiv_slice_c1 (hζ k) t] at h1
      have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν) hq₂.le
        (hw.continuous.aestronglyMeasurable)
      calc eLpNorm (fun x => ζ k (t, x)) (ENNReal.ofReal r) ν
          ≤ eLpNorm (fun x => ζ k (t, x)) q₂ ν * ν Set.univ ^
              (1 / (ENNReal.ofReal r).toReal - 1 / q₂.toReal) := h2
        _ ≤ (CS * (eLpNorm (fun x => ζ k (t, x)) 1 ν + ∑ i : Fin (n + 1),
              eLpNorm (fun x => fderiv ℝ (ζ k) (t, x) (0, Pi.single i 1))
                (ENNReal.ofReal r) ν)) * ν Set.univ ^
              (1 / (ENNReal.ofReal r).toReal - 1 / q₂.toReal) := by gcongr
        _ = _ := by rw [hK]; ring
    have hpt' : ∀ t : ℝ, eLpNorm (fun x => toCons (ζ k) (Fin.cons t x)) (ENNReal.ofReal r) ν ≤
        K * (eLpNorm (fun x => ζ k (t, x)) 1 ν + ∑ i : Fin (n + 1),
          eLpNorm (fun x => fderiv ℝ (ζ k) (t, x) (0, Pi.single i 1)) (ENNReal.ofReal r) ν) := by
      intro t; simpa only [toCons_cons] using hpt t
    calc ∫⁻ t in Icc 0 T, eLpNorm (fun x => toCons (ζ k) (Fin.cons t x)) (ENNReal.ofReal r) ν
        ≤ ∫⁻ t in Icc 0 T, K * (eLpNorm (fun x => ζ k (t, x)) 1 ν + ∑ i : Fin (n + 1),
            eLpNorm (fun x => fderiv ℝ (ζ k) (t, x) (0, Pi.single i 1))
              (ENNReal.ofReal r) ν) := lintegral_mono hpt'
      _ = K * ((∫⁻ t in Icc 0 T, eLpNorm (fun x => ζ k (t, x)) 1 ν) + ∑ i : Fin (n + 1),
            ∫⁻ t in Icc 0 T, eLpNorm (fun x => fderiv ℝ (ζ k) (t, x) (0, Pi.single i 1))
              (ENNReal.ofReal r) ν) := by
          rw [lintegral_const_mul' _ _ hKt, lintegral_add_left (hmeas_a k),
            lintegral_finsetSum _ fun i _ => hmeas_b k i]
      _ ≤ K * (M + ∑ _i : Fin (n + 1), (ENNReal.ofReal T + M)) := by
          gcongr
          · exact ha k
          · exact hb k _
      _ = K * (M + ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal T + M)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Bn := by simp only [hBn]; exact le_self_add.trans le_self_add
  · intro k i
    rw [ENNReal.ofReal_toReal hBnt]
    simp only [fderiv_toCons_cons_succ (hζ k)]
    exact (hb k i).trans (le_add_self.trans le_self_add)
  · intro k
    rw [ENNReal.ofReal_toReal hBnt]
    have hF : Measurable (fun z => fderiv ℝ (toCons (ζ k)) z (Pi.single 0 1)) :=
      (((contDiff_toCons (hζ k)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).measurable
    rw [AnalysisBase.TimeSpaces.eLpNorm_one_Icc_cons a b T hF]
    simp only [fderiv_toCons_cons_zero (hζ k)]
    have := lintegral_slice_eLpNorm_one (a := a) (b := b) (T := T) (hdζt k)
    rw [hνe] at this
    rw [this]
    exact (ht k).trans le_add_self

end Bound

end GomesRicciardiChallenge
end
