/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryLemma
import AnalysisBase.Lp.TranslationContinuity

/-!
# Convergence of the mollified extension (packet P7, paper 1668-1670)

Record: `docs/proposals/GR-RECOVERY-2.md`.

* `tendsto_moll_restrict`: if `F ∈ L^p(ℝ × ℝᴺ)` and `w_n(z) = (F ⋆ ρ_n)(z + h_n)` a.e. on `S`, with
  `h_n → 0` and `F = u` a.e. on `S`, then `‖w_n - u‖_{L^p(S)} → 0` (continuity of translation and
  convergence of mollifiers, `AnalysisBase.Lp.tendsto_eLpNorm_shifted_mollify`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff Convolution

namespace GomesRicciardiChallenge

variable {N : ℕ}

theorem tendsto_moll_restrict {p : ENNReal} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {F u : SpaceTime N → ℝ}
    (hF : MemLp F p volume) {S : Set (SpaceTime N)}
    (hu : ∀ᵐ z ∂(volume.restrict S), F z = u z) {ρ : ℕ → SpaceTime N → ℝ}
    (hρs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n))
    (hρsupp : ∀ n, tsupport (ρ n) ⊆ Metric.closedBall (0 : SpaceTime N) (1 / ((n : ℝ) + 1)))
    (hρi : ∀ n, ∫ x, ρ n x = 1) (hρn : ∀ n x, 0 ≤ ρ n x) {h : ℕ → SpaceTime N}
    (hh : Tendsto h atTop (𝓝 0)) {w : ℕ → SpaceTime N → ℝ}
    (hw : ∀ n, ∀ᵐ z ∂(volume.restrict S), w n z = moll (ρ n) F (z + h n)) :
    Tendsto (fun n => eLpNorm (fun z => w n z - u z) p (volume.restrict S)) atTop (𝓝 0) := by
  have h1 := AnalysisBase.Lp.tendsto_eLpNorm_shifted_mollify (μ := (volume : Measure (SpaceTime N)))
    hp1 hpt hρs hρsupp hρi hρn hF hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun n => bot_le) (fun n => ?_)
  calc eLpNorm (fun z => w n z - u z) p (volume.restrict S)
      = eLpNorm (fun z => moll (ρ n) F (z + h n) - F z) p (volume.restrict S) :=
        eLpNorm_congr_ae (by filter_upwards [hw n, hu] with z h1 h2; rw [h1, ← h2])
    _ ≤ eLpNorm (fun z => (F ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ n) (z + h n) - F z) p
          volume := eLpNorm_mono_measure _ Measure.restrict_le_self


/-- **The `L^p` norm over sets of vanishing measure tends to zero** (absolute continuity of the
integral): `‖1_{A_n} h‖_p → 0` when `μ(A_n) → 0`. -/
theorem tendsto_eLpNorm_strip {p : ENNReal} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {μ : Measure (SpaceTime N)}
    {h : SpaceTime N → ℝ} (hh : MemLp h p μ) {A : ℕ → Set (SpaceTime N)}
    (hA : ∀ n, MeasurableSet (A n)) (hA0 : Tendsto (fun n => μ (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((A n).indicator h) p μ) atTop (𝓝 0) := by
  have hint : ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ ≠ ⊤ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hh.eLpNorm_lt_top).ne
  have h2 := tendsto_setLIntegral_zero hint (l := atTop) (s := A) hA0
  have e : ∀ n, eLpNorm ((A n).indicator h) p μ =
      (∫⁻ x in A n, ‖h x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
    intro n
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hA n).nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hh.aestronglyMeasurable.restrict]
  simp_rw [e]
  have hpos : 0 < 1 / p.toReal := by
    have := ENNReal.toReal_pos hp0 hpt
    positivity
  have h3 : Tendsto (fun x : ENNReal => x ^ (1 / p.toReal)) (𝓝 0)
      (𝓝 ((0 : ENNReal) ^ (1 / p.toReal))) :=
    (ENNReal.continuous_rpow_const).tendsto 0
  rw [ENNReal.zero_rpow_of_pos hpos] at h3
  exact h3.comp h2


theorem moll_indicator_congr {ρ : SpaceTime N → ℝ} {ε : ℝ}
    (hρs : tsupport ρ ⊆ Metric.closedBall 0 ε) {D D' : Set (SpaceTime N)} {g : SpaceTime N → ℝ}
    {zz : SpaceTime N} (h : Metric.closedBall zz ε ⊆ D) (h' : Metric.closedBall zz ε ⊆ D') :
    moll ρ (D.indicator g) zz = moll ρ (D'.indicator g) zz := by
  rw [moll_apply, moll_apply]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Metric.closedBall zz ε
  · change D.indicator g w * ρ (zz - w) = D'.indicator g w * ρ (zz - w)
    simp [Set.indicator, h hw, h' hw]
  · change D.indicator g w * ρ (zz - w) = D'.indicator g w * ρ (zz - w)
    rw [kernel_vanishes_outside hρs zz w hw]; simp

section Identify

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ} {a b : Point N} {T ε : ℝ}

/-- `ṽ^ε` is the shifted mollification of the `ε`-independent function `1_{(0,T+4)×U} v̄`
(for `ε ≤ 1`, at the points of the cylinder). -/
theorem mollU_eq_moll {lam : ℝ} {d : RelaxedData N} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεab : ∀ i, ε ≤ b i - a i) {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    mollU a b T ε lam hε uT d z =
      moll (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
        ((cylinder (expLo a b) (expHi a b) (T + 4)).indicator (extV a b T lam uT d))
        (z + ((2 * ε, 0) : SpaceTime N)) := by
  have hK := isKernel_bumpKernel (N := N) ε hε
  have hball := ball_subset_extension hε hεab hz
  have hball' : Metric.closedBall (z + ((2 * ε, 0) : SpaceTime N)) ε ⊆
      cylinder (expLo a b) (expHi a b) (T + 4) := hball.trans (fun w hw =>
    ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hw.2⟩)
  exact moll_indicator_congr hK.tsupport_sub hball hball'

theorem mollA_eq_moll {d : RelaxedData N} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεab : ∀ i, ε ≤ b i - a i) {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    mollA a b T ε hε d z =
      moll (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
        ((cylinder (expLo a b) (expHi a b) (T + 4)).indicator (extA a b T d))
        (z + ((2 * ε, 0) : SpaceTime N)) := by
  have hK := isKernel_bumpKernel (N := N) ε hε
  have hball := ball_subset_extension hε hεab hz
  have hball' : Metric.closedBall (z + ((2 * ε, 0) : SpaceTime N)) ε ⊆
      cylinder (expLo a b) (expHi a b) (T + 4) := hball.trans (fun w hw =>
    ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hw.2⟩)
  exact moll_indicator_congr hK.tsupport_sub hball hball'

/-- The spatial gradient of `ṽ^ε` is the shifted mollification of `ḡᵢ`. -/
theorem fderiv_mollU_space (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {lam : ℝ} (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hεab : ∀ i, ε ≤ b i - a i) {z : SpaceTime N} (hz : z ∈ cylinder a b T)
    (i : Fin N) :
    fderiv ℝ (mollU a b T ε lam hε uT d) z (0, Pi.single i 1) =
      moll (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
        ((cylinder (expLo a b) (expHi a b) (T + 4)).indicator (fun w => extG a b T uT d w i))
        (z + ((2 * ε, 0) : SpaceTime N)) := by
  have hext := (recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam).toExtPair
    hp.q_gt hp.r_gt
  have hK := isKernel_bumpKernel (N := N) ε hε
  have hball := ball_subset_extension hε hεab hz
  have hball' : Metric.closedBall (z + ((2 * ε, 0) : SpaceTime N)) ε ⊆
      cylinder (expLo a b) (expHi a b) (T + 4) := hball.trans (fun w hw =>
    ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hw.2⟩)
  have hdu : fderiv ℝ (mollU a b T ε lam hε uT d) z = fderiv ℝ (moll
      (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
      ((cylinder (expLo a b) (expHi a b) (T + 4 * ε)).indicator (extV a b T lam uT d)))
      (z + ((2 * ε, 0) : SpaceTime N)) := by
    unfold mollU; exact fderiv_comp_add_right _
  have hsp := moll_space_deriv hext hK hball i
  have hmi := moll_indicator_apply (measurableSet_cylinder (expLo a b) (expHi a b) (T + 4 * ε))
    (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
    (fun w => extG a b T uT d w i) (z + ((2 * ε, 0) : SpaceTime N))
  rw [hdu]
  refine hsp.trans (hmi.symm.trans ?_)
  exact moll_indicator_congr hK.tsupport_sub hball hball'

end Identify

end GomesRicciardiChallenge

end
