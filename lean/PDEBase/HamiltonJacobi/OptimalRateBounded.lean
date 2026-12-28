/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateLegendre
import PDEBase.HamiltonJacobi.BackwardCharacteristicsRateAux
import PDEBase.Control.MatherTimeAverages

/-!
# Backward characteristics at a minimum of `H̄`: the average velocity and the bounded orbit

Helper file for `PDEBase.HamiltonJacobi.OptimalRate` (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, Lemma 6.23, Case 1, lines 1239–1262).

## Main declarations

* `PDEBase.HamiltonJacobi.tendsto_avg_of_differentiableAt`: if `H̄` is differentiable at `p`, the
  average velocity `(ξ(t) - ξ(0)) / t` of a backward characteristic tends to `DH̄(p)` as
  `t → -∞`.
* `PDEBase.HamiltonJacobi.backwardCharacteristic_bounded_of_flat`: in dimension one, if moreover
  `DH̄(p) = 0`, then `|ξ(t) - ξ(0)| ≤ 1` for all `t < 0`.
* `PDEBase.HamiltonJacobi.rate_of_gradient_zero`: the rate `1 / |t|` in that case. -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped RealInnerProductSpace Interval NNReal

namespace PDEBase.HamiltonJacobi

open PDEBase.Control AnalysisBase.Domains

section Average

variable {n : ℕ} {θ : ℝ} {H : Euc n → Euc n → ℝ}

/-- **The average velocity of a backward characteristic tends to `DH̄(p)`** when `H̄` is
differentiable at `p`: from the comparison of the cell constants at `p` and at `p + s w`. -/
theorem tendsto_avg_of_differentiableAt (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) {p : Euc n} {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n}
    (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ)
    (hdiff : DifferentiableAt ℝ (effectiveHamiltonian hH) p) :
    Tendsto (fun t : ℝ => t⁻¹ • (ξ t - ξ 0)) atBot (𝓝 (gradient (effectiveHamiltonian hH) p)) := by
  obtain ⟨C, hC0, hC⟩ := compare_effectiveHamiltonian_of_backwardCharacteristic hH hT p
  have hcmp := hC v x ξ hv hvp hcell hξ
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atBot]
  have hlo := hdiff.hasFDerivAt.isLittleO.def (c := ε / 4) (by positivity)
  obtain ⟨δ, hδ, hq⟩ := Metric.eventually_nhds_iff.1 hlo
  set s : ℝ := min (δ / 2) 1 with hs
  have hs0 : 0 < s := lt_min (by positivity) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨-(4 * C / (s * ε)) - 1, fun t ht => ?_⟩
  have htneg : t < 0 := by
    have : 0 ≤ 4 * C / (s * ε) := by positivity
    linarith
  have hbig : 4 * C / (s * ε) ≤ -t := by linarith
  set B : Euc n := t⁻¹ • (ξ t - ξ 0) - gradient (effectiveHamiltonian hH) p with hB
  rw [dist_eq_norm]
  change ‖B‖ < ε
  by_cases hB0 : B = 0
  · rw [hB0]; simpa using hε
  have hBpos : 0 < ‖B‖ := norm_pos_iff.2 hB0
  set w : Euc n := (s / ‖B‖) • B with hw
  have hwn : ‖w‖ = s := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hq1 := hq (y := p + w) (by rw [dist_eq_norm, add_sub_cancel_left, hwn]; exact hsδ)
  rw [add_sub_cancel_left, Real.norm_eq_abs, hwn] at hq1
  have hq1' : |effectiveHamiltonian hH (p + w) - effectiveHamiltonian hH p -
      fderiv ℝ (effectiveHamiltonian hH) p w| ≤ ε / 4 * s := by
    simpa [Real.norm_eq_abs] using hq1
  have hcmp' := hcmp (p + w) (by rw [add_sub_cancel_left, hwn]; exact hs1) t htneg
  rw [add_sub_cancel_left] at hcmp'
  have hg : fderiv ℝ (effectiveHamiltonian hH) p w =
      ⟪gradient (effectiveHamiltonian hH) p, w⟫ := inner_gradient_left.symm
  have hinner : ⟪w, B⟫ = s * ‖B‖ := by
    rw [hw, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hsplit : ⟪w, t⁻¹ • (ξ t - ξ 0)⟫ = ⟪w, B⟫ + ⟪w, gradient (effectiveHamiltonian hH) p⟫ := by
    rw [hB, inner_sub_right]; ring
  rw [real_inner_comm] at hg
  have hle := (abs_le.1 hq1').2
  have key : s * ‖B‖ ≤ ε / 4 * s + C / (-t) := by
    have := hcmp'
    rw [hsplit, hinner] at this
    linarith
  have hCt : C / (-t) ≤ s * (ε / 4) := by
    rw [div_le_iff₀ (by linarith)]
    have : 4 * C / (s * ε) * (s * ε) = 4 * C := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ s * ε)]
  have : s * ‖B‖ < s * ε := by nlinarith
  exact lt_of_mul_lt_mul_left this hs0.le

end Average

section Copied

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ} {H : Euc n → Euc n → ℝ}

/-- For a `C¹` curve on `(-∞, 0]`, the fundamental theorem of calculus on `[a, b]`. -/
private lemma ob_integral_deriv_Icc {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0)) {a b : ℝ}
    (hab : a < b) (hb : b ≤ 0) :
    IntervalIntegrable (deriv ξ) volume a b ∧ ∫ s in a..b, deriv ξ s = ξ b - ξ a := by
  have ha : a < 0 := lt_of_lt_of_le hab hb
  obtain ⟨hint, -⟩ := integral_deriv_of_contDiffOn_Iic hξ ha
  have hint' : IntervalIntegrable (deriv ξ) volume a b :=
    hint.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le ha.le]; exact Icc_subset_Icc le_rfl hb)
  refine ⟨hint', ?_⟩
  have hcont : ContinuousOn ξ (Icc a b) := hξ.continuousOn.mono (fun s hs => hs.2.trans hb)
  refine integral_eq_sub_of_hasDeriv_right_of_le hab.le hcont (fun s hs => ?_) hint'
  have hs0 : s < 0 := lt_of_lt_of_le hs.2 hb
  have hd : DifferentiableAt ℝ ξ s :=
    (hξ.contDiffAt (Iic_mem_nhds hs0)).differentiableAt one_ne_zero
  exact hd.hasDerivAt.hasDerivWithinAt

/-- `deriv ξ` is continuous on `(-∞, 0)` for a curve that is `C¹` on `(-∞, 0]`. -/
private lemma ob_continuousOn_deriv_Iio {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0)) :
    ContinuousOn (deriv ξ) (Iio 0) :=
  (hξ.mono Iio_subset_Iic_self).continuousOn_deriv_of_isOpen isOpen_Iio le_rfl

/-- **The bridge from backward characteristics to Theorem 7.6.** The first part: translating a
backward characteristic of a Tonelli Hamiltonian into a calibrated curve of the Lagrangian
`L_p(y, w) = L(y, w) - ⟪p, w⟫`. -/
private lemma ob_calibrated {θ : ℝ} (hHT : IsPeriodicTonelli H θ) {p : Euc n} {c : ℝ}
    {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n}
    (hξ : IsBackwardCharacteristic H p c v x ξ) :
    IsCalibratedOn (fun y w => hamOfTonelli H y w - inner ℝ p w) c v ξ (Iic 0) := by
  have lag := lagrangianOfHamiltonian_eq_hamOfTonelli hHT
  obtain ⟨hcd, -, -, hcal⟩ := hξ
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := by
    simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem MeasureTheory.volume
  have hdw : ∀ s : ℝ, s < 0 → derivWithin ξ (Iic 0) s = deriv ξ s := fun s hs =>
    derivWithin_of_mem_nhds (Iic_mem_nhds hs)
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Iic 0 := fun s hs => hs.2.trans hb
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨hsub, ?_, ?_, by simp⟩
    · exact (hcd.mono (by simpa [uIcc_of_le le_rfl] using hsub)).absolutelyContinuousOnInterval
    · simp
  have hAC : AbsolutelyContinuousOnInterval ξ a b :=
    (hcd.mono (by rw [uIcc_of_le hlt.le]; exact hsub)).absolutelyContinuousOnInterval
  obtain ⟨hLint, hid⟩ := hcal b a hlt hb
  rw [lag] at hLint hid
  obtain ⟨hdint, hdval⟩ := ob_integral_deriv_Icc hcd hlt hb
  have hinn : IntervalIntegrable (fun s => inner ℝ p (deriv ξ s)) volume a b :=
    ⟨(innerSL ℝ p).integrable_comp hdint.1, (innerSL ℝ p).integrable_comp hdint.2⟩
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι a b →
      derivWithin ξ (Iic 0) s = deriv ξ s := by
    filter_upwards [hne] with s hs hmem
    rw [uIoc_of_le hlt.le] at hmem
    exact hdw s (lt_of_le_of_ne (hmem.2.trans hb) hs)
  have hae' : (fun s => hamOfTonelli H (ξ s) (deriv ξ s) - inner ℝ p (deriv ξ s)) =ᵐ[
      volume.restrict (Ι a b)] fun s => hamOfTonelli H (ξ s) (derivWithin ξ (Iic 0) s) -
      inner ℝ p (derivWithin ξ (Iic 0) s) := by
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).2 hae] with s hs
    rw [hs]
  have hinner : ∫ s in a..b, inner ℝ p (deriv ξ s) = inner ℝ p (ξ b - ξ a) := by
    have := (innerSL ℝ p).intervalIntegral_comp_comm hdint
    simpa [hdval] using this
  have e1 : ∫ s in a..b, (hamOfTonelli H (ξ s) (derivWithin ξ (Iic 0) s) -
        inner ℝ p (derivWithin ξ (Iic 0) s) + c) =
      ∫ s in a..b, ((hamOfTonelli H (ξ s) (deriv ξ s) + c) - inner ℝ p (deriv ξ s)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hs'
    rw [hs hs']; ring
  refine ⟨hsub, hAC, ?_, ?_⟩
  · exact ((hLint.sub hinn).congr_ae hae')
  · change v (ξ b) - v (ξ a) = ∫ s in a..b, (hamOfTonelli H (ξ s) (derivWithin ξ (Iic 0) s) -
        inner ℝ p (derivWithin ξ (Iic 0) s) + c)
    rw [e1, intervalIntegral.integral_sub (hLint.add intervalIntegrable_const) hinn, ← hid,
      hinner, inner_sub_right]
    ring


private lemma ob_path_shift {n : ℕ} {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0))
    {a b : ℝ} (_hab : a < b) (hb0 : b ≤ 0) {s : ℝ} (hs : s ∈ Icc 0 (b - a)) :
    path (ξ a) 0 (fun r => derivWithin ξ (Iic 0) (a + r)) s = ξ (a + s) := by
  let f : ℝ → Euc n := fun r => ξ (a + r)
  let f' : ℝ → Euc n := fun r => derivWithin ξ (Iic 0) (a + r)
  have hf_cd : ContDiffOn ℝ 1 f (Icc 0 s) := by
    have haff : ContDiff ℝ 1 (fun r : ℝ => a + r) := contDiff_const.add contDiff_id
    refine hξ.comp haff.contDiffOn fun r hr => ?_
    change a + r ≤ 0
    linarith [hr.2, hs.2, hb0]
  have hf_cont : ContinuousOn f (Icc 0 s) := hf_cd.continuousOn
  have hf'_cont : ContinuousOn f' (Icc 0 (b - a)) := by
    have hderiv_cont : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
      (hξ.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl)
    refine hderiv_cont.comp (continuous_const.add continuous_id).continuousOn fun r hr => ?_
    change a + r ≤ 0
    linarith [hr.2, hb0]
  have hf_deriv : ∀ r ∈ Ioo 0 s, HasDerivAt f (f' r) r := by
    intro r hr
    have hmem : a + r ∈ Iio 0 := by
      change a + r < 0
      linarith [hr.2, hs.2, hb0]
    have hnhds : Iic (0 : ℝ) ∈ 𝓝 (a + r) := Iic_mem_nhds hmem
    have hd_ξ : HasDerivAt ξ (derivWithin ξ (Iic 0) (a + r)) (a + r) :=
      ((hξ.differentiableOn one_ne_zero _ (mem_Iic.mpr hmem.le)).hasDerivWithinAt).hasDerivAt
        hnhds
    have hadd : HasDerivAt (fun t : ℝ => a + t) 1 r := by
      simpa using (hasDerivAt_id r).const_add a
    convert hd_ξ.scomp r hadd using 1 <;> [rfl; (simp only [one_smul]; rfl)]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf_cont hf_deriv
    ((hf'_cont.mono (Icc_subset_Icc le_rfl hs.2)).mono (by rw [uIcc_of_le hs.1])).intervalIntegrable
  unfold path
  change ξ a + ∫ r in (0 : ℝ)..s, f' r = f s
  rw [hint]
  simp [f]

private lemma ob_shifted_min (hL : IsPeriodicTonelli L θ)
    {c : ℝ} {v : Euc n → ℝ} (hv_cont : Continuous v) (hv_per : IsPeriodic v)
    (hv : IsCellSolution (hamOfTonelli L) 0 c v)
    {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0))
    (hcal : ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
      v (ξ t₁) - v (ξ t₂) = ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Iic 0) t) + c))
    {a b : ℝ} (hab : a < b) (hb0 : b ≤ 0) :
    IsActionMinimizer L (b - a) (ξ a) (fun r => derivWithin ξ (Iic 0) (a + r)) := by
  let T : ℝ := b - a
  have hT : 0 < T := sub_pos.mpr hab
  let ω : ℝ → Euc n := fun r => derivWithin ξ (Iic 0) (a + r)
  have hω_cont : ContinuousOn ω (Icc 0 T) := by
    have hderiv_cont : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
      hξ.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl
    refine hderiv_cont.comp (continuous_const.add continuous_id).continuousOn fun r hr => ?_
    change a + r ≤ 0
    linarith [hr.2, hb0]
  have hω_adm : Admissible 2 T 0 ω := by
    unfold Admissible
    rw [show ENNReal.ofReal 2 = (2 : ENNReal) by norm_num]
    have hcont : ContinuousOn (fun r => ‖ω r‖ ^ 2) (Icc 0 T) := hω_cont.norm.pow 2
    have hint : IntervalIntegrable (fun r => ‖ω r‖ ^ 2) volume 0 T :=
      (hcont.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
    exact MeasureTheory.memLp_two_iff_integrable_sq_norm
      (hω_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) |>.2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hint)
  have hpath : ∀ s ∈ Icc 0 T, path (ξ a) 0 ω s = ξ (a + s) := fun s hs =>
    ob_path_shift hξ hab hb0 hs
  have hL_cont : ContinuousOn (fun s => L (path (ξ a) 0 ω s) (ω s)) (Icc 0 T) := by
    have hpath_cont : ContinuousOn (path (ξ a) 0 ω) (Icc 0 T) :=
      continuousOn_path_Icc (by norm_num) hT.le hω_adm (ξ a)
    exact hL.contDiff.continuous.comp_continuousOn (hpath_cont.prodMk hω_cont)
  have hL_int : IntervalIntegrable (fun s => L (path (ξ a) 0 ω s) (ω s)) volume 0 T :=
    (hL_cont.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
  refine ⟨hT, hω_adm, hL_int, fun ω' hω'_adm hL'_int ⟨k, hk⟩ => ?_⟩
  have hω'_int : IntervalIntegrable ω' volume 0 T :=
    admissible_intervalIntegrable (by norm_num) hT.le hω'_adm
  have hend_ω : path (ξ a) 0 ω T = ξ b := by
    rw [hpath T ⟨hT.le, le_rfl⟩]
    congr 1
    ring
  have hWK := laxOleinikSemigroup_of_isCellSolution hL hv_cont hv_per hv T hT.le
    (ξ b + latticeVec k)
  obtain ⟨Klb, _, hKlb⟩ := hL.lower_bound
  obtain ⟨Mv_raw, hMv⟩ := exists_bound_periodic_prod (f := fun z : Euc n × Euc n => v z.1)
    (hv_cont.comp continuous_fst) (fun k y _ => hv_per k y) 0
  let Mv : ℝ := max Mv_raw 0
  have hMv' : ∀ z, |v z| ≤ Mv := fun z =>
    (by simpa using hMv z 0 (by simp : ‖(0 : Euc n)‖ ≤ 0) : |v z| ≤ Mv_raw).trans (le_max_left _ _)
  have hv_lb : ∀ z, -Mv ≤ v z := fun z => by
    linarith [(abs_le.mp (hMv' z)).1]
  have hpath_rev : ∀ r ∈ Icc 0 T,
      path (ξ b + latticeVec k) T ω' r = path (ξ a) 0 ω' r := by
    intro r hr
    have hr0 := hω'_int.mono_set
      (by rw [uIcc_of_le hr.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl hr.2)
    have hrt := hω'_int.mono_set
      (by rw [uIcc_of_le hr.2, uIcc_of_le hT.le]; exact Icc_subset_Icc hr.1 le_rfl)
    have hadd : (∫ σ in (0 : ℝ)..r, ω' σ) + ∫ σ in r..T, ω' σ =
        ∫ σ in (0 : ℝ)..T, ω' σ :=
      intervalIntegral.integral_add_adjacent_intervals hr0 hrt
    have hk' : ξ b + latticeVec k = ξ a + ∫ σ in (0 : ℝ)..T, ω' σ := by
      calc ξ b + latticeVec k = path (ξ a) 0 ω T + latticeVec k := by rw [hend_ω]
        _ = path (ξ a) 0 ω' (b - a) := hk.symm
        _ = ξ a + ∫ σ in (0 : ℝ)..T, ω' σ := rfl
    unfold path
    rw [hk', ← hadd, intervalIntegral.integral_symm r T]
    abel
  have hcadm' : CauchyAdmissible L (ξ b + latticeVec k) T ω' := by
    refine ⟨hω'_int, hL'_int.congr fun r hr => ?_⟩
    rw [uIoc_of_le hT.le] at hr
    rw [hpath_rev r ⟨hr.1.le, hr.2⟩]
  have hle : laxOleinikSemigroup L T v (ξ b + latticeVec k) ≤
      cauchyAction L v (ξ b + latticeVec k) T ω' :=
    cauchyValue_le_action hKlb hv_lb hT.le hcadm'
  have hca : cauchyAction L v (ξ b + latticeVec k) T ω' = lagAction L T (ξ a) ω' + v (ξ a) := by
    unfold cauchyAction lagAction
    rw [hpath_rev 0 ⟨le_rfl, hT.le⟩]
    have hp0 : path (ξ a) 0 ω' 0 = ξ a := by simp [path]
    rw [hp0]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hT.le] at hr
    rw [hpath_rev r hr]
  have hcal_shift : v (ξ b) - v (ξ a) = lagAction L T (ξ a) ω + c * T := by
    rw [hcal a b hab hb0]
    have h1 : (∫ t in a..b, (L (ξ t) (derivWithin ξ (Iic 0) t) + c)) =
        (∫ t in a..b, L (ξ t) (derivWithin ξ (Iic 0) t)) + c * T := by
      rw [intervalIntegral.integral_add]
      · simp [intervalIntegral.integral_const, T]; ring
      · have hsub : Icc a b ⊆ Iic 0 := fun t ht => ht.2.trans hb0
        have hcomp : ContinuousOn (fun t => L (ξ t) (derivWithin ξ (Iic 0) t)) (Icc a b) := by
          have hderiv_cont : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
            hξ.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl
          exact hL.contDiff.continuous.comp_continuousOn
            ((hξ.continuousOn.mono hsub).prodMk (hderiv_cont.mono hsub))
        exact (hcomp.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
      · exact intervalIntegrable_const
    have h2 : (∫ t in a..b, L (ξ t) (derivWithin ξ (Iic 0) t)) = lagAction L T (ξ a) ω := by
      unfold lagAction
      have hshift := intervalIntegral.integral_comp_add_left
        (fun r => L (ξ r) (derivWithin ξ (Iic 0) r)) a (a := 0) (b := T)
      have hb_eq : a + T = b := by ring
      rw [add_zero, hb_eq] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hT.le] at hr
      rw [hpath r hr]
    rw [h1, h2]
  have hv_per_k : v (ξ b + latticeVec k) = v (ξ b) := hv_per k (ξ b)
  linarith

private lemma ob_eq_flow (hL : IsPeriodicTonelli L θ)
    {c : ℝ} {v : Euc n → ℝ} (hv_cont : Continuous v) (hv_per : IsPeriodic v)
    (hv : IsCellSolution (hamOfTonelli L) 0 c v)
    {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0))
    (hcal : ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
      v (ξ t₁) - v (ξ t₂) = ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Iic 0) t) + c)) :
    let z₀ : Euc n × Euc n := (ξ 0, derivWithin ξ (Iic 0) 0)
    ∀ s ≤ (0 : ℝ), ξ s = (eulerLagrangeFlow L s z₀).1 ∧
      derivWithin ξ (Iic 0) s = (eulerLagrangeFlow L s z₀).2 := by
  intro z₀ s hs0
  obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z₀
  have hflow_eq : ∀ t, eulerLagrangeFlow L t z₀ = (γ t, deriv γ t) :=
    eulerLagrangeFlow_eq hL hγ hγ0 hγd0
  rw [hflow_eq s]
  let N : ℝ := max (-s) 1
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs_mem : s ∈ Icc (-N) 0 := ⟨by linarith [le_max_left (-s) 1], hs0⟩
  have hmin := ob_shifted_min hL hv_cont hv_per hv hξ hcal (a := -N) (b := 0)
    (by linarith) le_rfl
  rw [sub_neg_eq_add, zero_add] at hmin
  obtain ⟨P, hγ_c2, _, hP_c1, hP_eq, hP_deriv, _, hH_const⟩ :=
    minimizer_regularity hL hN hmin
  let ω : ℝ → Euc n := fun r => derivWithin ξ (Iic 0) (-N + r)
  let g := path (ξ (-N)) 0 ω
  have hg_eq : ∀ r ∈ Icc 0 N, g r = ξ (-N + r) := fun r hr =>
    ob_path_shift hξ (a := -N) (b := 0) (by linarith) le_rfl (by simpa [sub_neg_eq_add] using hr)
  have hd_g : ∀ r ∈ Icc 0 N,
      derivWithin g (Icc 0 N) r = derivWithin ξ (Iic 0) (-N + r) := by
    intro r hr
    have hr_le : -N + r ≤ 0 := by linarith [hr.2]
    have hd_ξ : HasDerivWithinAt ξ (derivWithin ξ (Iic 0) (-N + r)) (Iic 0) (-N + r) :=
      (hξ.differentiableOn one_ne_zero _ (mem_Iic.mpr hr_le)).hasDerivWithinAt
    have hadd : HasDerivWithinAt (fun t : ℝ => -N + t) 1 (Icc 0 N) r :=
      ((hasDerivAt_id r).const_add (-N)).hasDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ => -N + t) (Icc 0 N) (Iic 0) :=
      fun t ht => mem_Iic.mpr (by linarith [ht.2])
    have hd_comp : HasDerivWithinAt (fun t => ξ (-N + t))
        (derivWithin ξ (Iic 0) (-N + r)) (Icc 0 N) r := by
      convert hd_ξ.scomp r hadd hmaps using 1 <;> [rfl; simp]
    have hd_gp : HasDerivWithinAt g (derivWithin ξ (Iic 0) (-N + r)) (Icc 0 N) r :=
      hd_comp.congr (fun t ht => hg_eq t ht) (hg_eq r hr)
    exact hd_gp.derivWithin (uniqueDiffOn_Icc hN _ hr)
  let ζ₁ : ℝ → Euc n × Euc n := fun t => (ξ t, DvL L (ξ t) (derivWithin ξ (Iic 0) t))
  let ζ₂ : ℝ → Euc n × Euc n := fun t => (γ t, DvL L (γ t) (deriv γ t))
  have hζ₁_eq : ∀ t ∈ Icc (-N) 0, ζ₁ t = (g (t + N), P (t + N)) := by
    intro t ht
    have hmem : t + N ∈ Icc 0 N := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hg1 : g (t + N) = ξ t := by rw [hg_eq (t + N) hmem]; ring_nf
    have hdg1 : derivWithin g (Icc 0 N) (t + N) = derivWithin ξ (Iic 0) t := by
      rw [hd_g (t + N) hmem]; ring_nf
    refine Prod.ext ?_ ?_
    · simp [ζ₁, hg1]
    · simp only [ζ₁, hP_eq (t + N) hmem]
      change DvL L (ξ t) (derivWithin ξ (Iic 0) t) =
        DvL L (g (t + N)) (derivWithin g (Icc 0 N) (t + N))
      rw [hg1, hdg1]
  have hζ₁_cont : ContinuousOn ζ₁ (Icc (-N) 0) := by
    have hadd : ContinuousOn (fun t : ℝ => t + N) (Icc (-N) 0) :=
      (continuous_id.add continuous_const).continuousOn
    have hmaps : MapsTo (fun t : ℝ => t + N) (Icc (-N) 0) (Icc 0 N) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hgP : ContinuousOn (fun t => (g (t + N), P (t + N))) (Icc (-N) 0) :=
      ((hγ_c2.continuousOn.comp hadd hmaps).prodMk (hP_c1.continuousOn.comp hadd hmaps))
    exact hgP.congr hζ₁_eq
  have hζ₁_deriv : ∀ t ∈ Ioc (-N) 0,
      HasDerivWithinAt ζ₁ (elField L (ζ₁ t)) (Iic t) t := by
    intro t ht
    have ht_icc : t ∈ Icc (-N) 0 := ⟨ht.1.le, ht.2⟩
    have htN : t + N ∈ Icc 0 N := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmaps : MapsTo (fun r : ℝ => r + N) (Icc (-N) 0) (Icc 0 N) :=
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hd_gp : HasDerivWithinAt (fun r => g (r + N)) (derivWithin g (Icc 0 N) (t + N))
        (Icc (-N) 0) t := by
      have hg_d : HasDerivWithinAt g (derivWithin g (Icc 0 N) (t + N)) (Icc 0 N) (t + N) :=
        ((hγ_c2.of_le (by norm_num)).differentiableOn one_ne_zero _ htN).hasDerivWithinAt
      have hadd : HasDerivWithinAt (fun r : ℝ => r + N) 1 (Icc (-N) 0) t :=
        ((hasDerivAt_id t).add_const N).hasDerivWithinAt
      convert hg_d.scomp t hadd hmaps using 1 <;> [rfl; simp]
    have hd_Pp : HasDerivWithinAt (fun r => P (r + N)) (derivWithin P (Icc 0 N) (t + N))
        (Icc (-N) 0) t := by
      have hP_d : HasDerivWithinAt P (derivWithin P (Icc 0 N) (t + N)) (Icc 0 N) (t + N) :=
        (hP_c1.differentiableOn one_ne_zero _ htN).hasDerivWithinAt
      have hadd : HasDerivWithinAt (fun r : ℝ => r + N) 1 (Icc (-N) 0) t :=
        ((hasDerivAt_id t).add_const N).hasDerivWithinAt
      convert hP_d.scomp t hadd hmaps using 1 <;> [rfl; simp]
    have hd_pair := hd_gp.prodMk hd_Pp
    have hcongr := hd_pair.congr (fun r hr => hζ₁_eq r hr) (hζ₁_eq t ht_icc)
    have hnhds : Icc (-N) 0 ∈ 𝓝[Iic t] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Ioi (-N), isOpen_Ioi.mem_nhds ht.1, ?_⟩
      rintro r ⟨hr1, hr2⟩
      exact ⟨le_of_lt hr1, le_trans hr2 ht.2⟩
    have hfield : (derivWithin g (Icc 0 N) (t + N), derivWithin P (Icc 0 N) (t + N)) =
        elField L (ζ₁ t) := by
      rw [hP_deriv (t + N) htN, hζ₁_eq t ht_icc]
      have hvel : derivWithin g (Icc 0 N) (t + N) = velOfMom L (g (t + N)) (P (t + N)) := by
        rw [hP_eq (t + N) htN, velOfMom_DvL' hL]
      rw [hvel]
      rfl
    rw [hfield] at hcongr
    exact hcongr.mono_of_mem_nhdsWithin hnhds
  have hE₁ : ∀ t ∈ Icc (-N) 0, hamOfTonelli L (ζ₁ t).1 (ζ₁ t).2 =
      hamOfTonelli L z₀.1 (DvL L z₀.1 z₀.2) := by
    intro t ht
    have h1 := hH_const (t + N) ⟨by linarith [ht.1], by linarith [ht.2]⟩ N ⟨hN.le, le_rfl⟩
    have hN0 : g N = ξ 0 := by simpa using hg_eq N ⟨hN.le, le_rfl⟩
    have hdN0 : derivWithin g (Icc 0 N) N = derivWithin ξ (Iic 0) 0 := by
      simpa using hd_g N ⟨hN.le, le_rfl⟩
    have hP0 : P N = DvL L (ξ 0) (derivWithin ξ (Iic 0) 0) := by
      rw [hP_eq N ⟨hN.le, le_rfl⟩]
      change DvL L (g N) (derivWithin g (Icc 0 N) N) = _
      rw [hN0, hdN0]
    rw [hζ₁_eq t ht]
    change hamOfTonelli L (g (t + N)) (P (t + N)) = hamOfTonelli L z₀.1 (DvL L z₀.1 z₀.2)
    rw [h1]
    change hamOfTonelli L (g N) (P N) = _
    rw [hN0, hP0]
  have hbound_mom : ∃ R_mom : ℝ, 0 ≤ R_mom ∧
      (∀ t ∈ Icc (-N) 0, ‖(ζ₁ t).2‖ ≤ R_mom) ∧ (∀ t : ℝ, ‖(ζ₂ t).2‖ ≤ R_mom) := by
    have hE₂ := energy_const_of_hasDerivAt hL (c := fun _ => (1 : ℝ))
      (fun t => by simpa only [one_smul] using hasDerivAt_momentumCurve hL hγ t)
    obtain ⟨Rm, hRm0, hRm⟩ := exists_bound_of_energy_le hL (hamOfTonelli L z₀.1 (DvL L z₀.1 z₀.2))
    refine ⟨Rm, hRm0, fun t ht => hRm _ _ (hE₁ t ht).le, fun t => ?_⟩
    refine hRm (ζ₂ t).1 (ζ₂ t).2 ?_
    rw [hE₂ t]
    simp [hγ0, hγd0]
  obtain ⟨R_mom, hRm0, hRm1, hRm2⟩ := hbound_mom
  let b : ContDiffBump (0 : Euc n) := ⟨R_mom + 1, R_mom + 2, by linarith, by linarith⟩
  have hb_one : ∀ p : Euc n, ‖p‖ ≤ R_mom → b p = 1 := fun p hp =>
    b.one_of_mem_closedBall (by simpa [b] using hp.trans (by linarith))
  let G' : Euc n × Euc n → Euc n × Euc n := fun z => b z.2 • elField L z
  have hG'_c1 : ContDiff ℝ 1 G' :=
    ((b.contDiff (n := 1)).comp contDiff_snd).smul (contDiff_elField hL)
  have hG'_per : ∀ (k : Fin n → ℤ) y p, G' (y + latVec k, p) = G' (y, p) := by
    intro k y p
    change b p • elField L (y + latVec k, p) = b p • elField L (y, p)
    rw [elField_periodic hL k (y, p)]
  have hG'_zero : ∀ z : Euc n × Euc n, R_mom + 2 < ‖z.2‖ → G' z = 0 := by
    intro z hz
    have hb0 : b z.2 = 0 := b.zero_of_le_dist (by simpa [b] using hz.le)
    simp [G', hb0]
  obtain ⟨M, hM⟩ := exists_bound_fderiv_of_periodic hG'_c1 hG'_per hG'_zero
  have hG'_lip : LipschitzWith (Real.toNNReal M) G' :=
    lipschitzWith_of_nnnorm_fderiv_le (hG'_c1.differentiable one_ne_zero) fun z =>
      (hM z).trans (Real.le_coe_toNNReal M)
  have hζ₁_G' : ∀ t ∈ Ioc (-N) 0, HasDerivWithinAt ζ₁ (G' (ζ₁ t)) (Iic t) t := by
    intro t ht
    have h1 := hζ₁_deriv t ht
    have h2 : G' (ζ₁ t) = elField L (ζ₁ t) := by
      simp [G', hb_one (ζ₁ t).2 (hRm1 t ⟨ht.1.le, ht.2⟩)]
    rwa [h2]
  have hζ₂_G' : ∀ t ∈ Ioc (-N) 0, HasDerivWithinAt ζ₂ (G' (ζ₂ t)) (Iic t) t := by
    intro t _
    have h1 : HasDerivWithinAt ζ₂ (elField L (ζ₂ t)) (Iic t) t :=
      (hasDerivAt_momentumCurve hL hγ t).hasDerivWithinAt
    have h2 : G' (ζ₂ t) = elField L (ζ₂ t) := by
      simp [G', hb_one (ζ₂ t).2 (hRm2 t)]
    rwa [h2]
  have hζ₂_cont : ContinuousOn ζ₂ (Icc (-N) 0) := fun t _ =>
    (hasDerivAt_momentumCurve hL hγ t).continuousAt.continuousWithinAt
  have heq_Icc := ODE_solution_unique_of_mem_Icc_left
    (v := fun _ => G') (s := fun _ => Set.univ) (K := Real.toNNReal M)
    (fun _ _ => hG'_lip.lipschitzOnWith)
    hζ₁_cont hζ₁_G' (fun _ _ => trivial)
    hζ₂_cont
    hζ₂_G' (fun _ _ => trivial) (by dsimp only [ζ₁, ζ₂]; rw [hγ0, hγd0])
  have heq_s := heq_Icc hs_mem
  have hpos : ξ s = γ s := congrArg Prod.fst heq_s
  have hmom : DvL L (ξ s) (derivWithin ξ (Iic 0) s) = DvL L (γ s) (deriv γ s) :=
    congrArg Prod.snd heq_s
  rw [hpos] at hmom ⊢
  refine ⟨rfl, ?_⟩
  calc derivWithin ξ (Iic 0) s
      = velOfMom L (γ s) (DvL L (γ s) (derivWithin ξ (Iic 0) s)) := (velOfMom_DvL' hL _ _).symm
    _ = velOfMom L (γ s) (DvL L (γ s) (deriv γ s)) := by rw [hmom]
    _ = deriv γ s := velOfMom_DvL' hL _ _

end Copied

section Orbit

variable {n : ℕ} {θ : ℝ} {H : Euc n → Euc n → ℝ}

/-- A backward characteristic of a Tonelli Hamiltonian is, on `(-∞, 0]`, a global Euler–Lagrange
curve `γ` of `L_p(y, w) = L(y, w) - ⟪p, w⟫`, `L = hamOfTonelli H`, with the same velocity. -/
private lemma ob_orbit (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p : Euc n} {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n}
    (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ) :
    ∃ γ : ℝ → Euc n,
      IsEulerLagrangeCurve (fun y w => hamOfTonelli H y w - inner ℝ p w) γ ∧
      ∀ s : ℝ, s ≤ 0 → ξ s = γ s ∧ derivWithin ξ (Iic 0) s = deriv γ s := by
  have hHT := hT.isPeriodicTonelli hH
  have hL := isPeriodicTonelli_hamOfTonelli hHT
  have hHL := hamOfTonelli_hamOfTonelli hHT
  have hLp := optRate_isPeriodicTonelli_sub_inner hL p
  have hLpH : hamOfTonelli (fun y w => hamOfTonelli H y w - inner ℝ p w) =
      fun y q => H y (p + q) :=
    funext fun y => funext fun q => by rw [optRate_hamOfTonelli_sub_inner hL, hHL]
  have hu : IsCellSolution (hamOfTonelli (fun y w => hamOfTonelli H y w - inner ℝ p w)) 0
      (effectiveHamiltonian hH p) v := by
    simpa [IsCellSolution, hLpH] using hcell
  have hcalL := ob_calibrated hHT hξ
  have hcal : ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
      v (ξ t₁) - v (ξ t₂) = ∫ t in t₂..t₁, ((fun y w => hamOfTonelli H y w - inner ℝ p w) (ξ t)
        (derivWithin ξ (Iic 0) t) + effectiveHamiltonian hH p) :=
    fun t₂ t₁ h12 h1 => (hcalL t₂ (mem_Iic.2 (h12.le.trans h1)) t₁ (mem_Iic.2 h1) h12.le).2.2.2
  have hflow := ob_eq_flow hLp hv hvp hu hξ.1 hcal
  obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hLp
    (ξ 0, derivWithin ξ (Iic 0) 0)
  refine ⟨γ, hγ, fun s hs => ?_⟩
  have h1 := hflow s hs
  rw [eulerLagrangeFlow_eq hLp hγ hγ0 hγd0 s] at h1
  exact h1

/-- The gradient of a function is invariant under a translation that leaves the function
invariant. -/
private lemma ob_gradient_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (a : E) (hf : ∀ y, f (y + a) = f y) (y : E) :
    gradient f (y + a) = gradient f y := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) a (x := y)
  have hfun : (fun x => f (x + a)) = f := funext hf
  rw [hfun] at h
  unfold gradient
  rw [← h]

/-- Two points of a backward characteristic that differ by a lattice vector have the same
velocity. -/
private lemma ob_vel_eq (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p : Euc n} {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n}
    (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ)
    {s s' : ℝ} (hs : s < 0) (hs' : s' < 0) {k : Fin n → ℤ} (hk : ξ s' = ξ s + latVec k) :
    deriv ξ s' = deriv ξ s := by
  have hm := backwardCharacteristic_momentum hH hT hv hvp hcell hξ
  obtain ⟨-, -, hd, -⟩ := hm s hs
  obtain ⟨-, -, hd', -⟩ := hm s' hs'
  rw [hd, hd', hk]
  have hgv : gradient v (ξ s + latVec k) = gradient v (ξ s) :=
    ob_gradient_add v (latVec k) (fun y => hvp k y) _
  have hHf : H (ξ s + latVec k) = H (ξ s) := funext fun q => hH.periodic k _ q
  rw [hgv, hHf]

end Orbit

section NonCrossing

variable {n : ℕ} {θ : ℝ} {H : Euc n → Euc n → ℝ}

/-- **Non-crossing.** If two points `ξ s` and `ξ s'` of a backward characteristic differ by a
lattice vector `latVec k`, the orbit is invariant under the time shift `s' - s` up to `latVec k`. -/
private lemma ob_shift (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p : Euc n} {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n}
    (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ)
    {γ : ℝ → Euc n}
    (hγ : IsEulerLagrangeCurve (fun y w => hamOfTonelli H y w - inner ℝ p w) γ)
    (hγξ : ∀ s : ℝ, s ≤ 0 → ξ s = γ s ∧ derivWithin ξ (Iic 0) s = deriv γ s)
    {s s' : ℝ} (hs : s < 0) (hs' : s' < 0) {k : Fin n → ℤ} (hk : ξ s' = ξ s + latVec k) :
    ∀ t : ℝ, γ (t + (s' - s)) = γ t + latVec k := by
  have hHT := hT.isPeriodicTonelli hH
  have hL := isPeriodicTonelli_hamOfTonelli hHT
  have hLp := optRate_isPeriodicTonelli_sub_inner hL p
  have hdw : ∀ r : ℝ, r < 0 → deriv ξ r = deriv γ r := fun r hr => by
    rw [← (hγξ r hr.le).2]
    exact (derivWithin_of_mem_nhds (Iic_mem_nhds hr)).symm
  have hvel : deriv γ s' = deriv γ s := by
    rw [← hdw s' hs', ← hdw s hs]
    exact ob_vel_eq hH hT hv hvp hcell hξ hs hs' hk
  have hpos : γ s' = γ s + latVec k := by
    rw [← (hγξ s hs.le).1, ← (hγξ s' hs'.le).1]; exact hk
  obtain ⟨c0, -, huniq⟩ := existsUnique_eulerLagrangeCurve hLp (γ s, deriv γ s)
  have hα : IsEulerLagrangeCurve _ (fun r => γ (r + s)) :=
    isEulerLagrangeCurve_comp_add_const hγ s
  have hβ : IsEulerLagrangeCurve _ (fun r => γ (r + s') + latVec (-k)) :=
    isEulerLagrangeCurve_add_const hLp (isEulerLagrangeCurve_comp_add_const hγ s') (-k)
  have hlat : latVec (-k) = - latVec k := by
    ext i; simp [latVec]
  have h1 := huniq _ ⟨hα, by simp, by simp [deriv_comp_add_const]⟩
  have h2 := huniq _ ⟨hβ, by simp [hpos, hlat], by
    simp [deriv_comp_add_const, hvel]⟩
  intro t
  have := congrFun (h1.trans h2.symm) (t - s)
  simp only [sub_add_cancel, hlat] at this
  have e : t - s + s' = t + (s' - s) := by ring
  rw [e] at this
  rw [this]; abel

/-- A time shift relation `γ(t + τ') = γ(t) + e` with `τ' < 0`, from `ob_shift`. -/
private lemma ob_neg_shift {γ : ℝ → Euc n} {τ : ℝ} {e : Euc n}
    (h : ∀ t, γ (t + τ) = γ t + e) (hτ : τ ≠ 0) :
    ∃ τ' : ℝ, τ' < 0 ∧ ∃ e' : Euc n, ‖e'‖ = ‖e‖ ∧ ∀ t, γ (t + τ') = γ t + e' := by
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · exact ⟨τ, hneg, e, rfl, h⟩
  · refine ⟨-τ, by linarith, -e, norm_neg e, fun t => ?_⟩
    have := h (t + -τ)
    rw [show t + -τ + τ = t by ring] at this
    rw [this]; abel

/-- Iterating the shift. -/
private lemma ob_iter_shift {γ : ℝ → Euc n} {τ : ℝ} {e : Euc n}
    (h : ∀ t, γ (t + τ) = γ t + e) (m : ℕ) (t : ℝ) :
    γ (t + m * τ) = γ t + (m : ℝ) • e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : t + ((m + 1 : ℕ) : ℝ) * τ = (t + m * τ) + τ := by push_cast; ring
    rw [this, h, ih]
    push_cast
    module

end NonCrossing

section Bounded

variable {n : ℕ} {θ : ℝ} {H : Euc n → Euc n → ℝ}

/-- If the average velocity of a backward characteristic tends to `0`, no two points of the orbit
differ by a nonzero lattice vector. -/
private lemma ob_no_shift (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p : Euc n} {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n}
    (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ)
    (htend : Tendsto (fun t : ℝ => t⁻¹ • (ξ t - ξ 0)) atBot (𝓝 0))
    {s s' : ℝ} (hs : s < 0) (hs' : s' < 0) {k : Fin n → ℤ} (hk : ξ s' = ξ s + latVec k) :
    latVec k = 0 := by
  obtain ⟨γ, hγ, hγξ⟩ := ob_orbit hH hT hv hvp hcell hξ
  have hsh := ob_shift hH hT hv hvp hcell hξ hγ hγξ hs hs' hk
  by_contra hne
  have hτ : s' - s ≠ 0 := by
    intro h0
    apply hne
    have := hsh 0
    rw [h0, add_zero] at this
    exact (add_eq_left.1 this.symm).symm ▸ rfl
  obtain ⟨τ', hτ', e', hn, hrel⟩ := ob_neg_shift hsh hτ
  set a : ℝ := ‖latVec k‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hne
  set σ : ℝ := -τ' with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  set b : ℝ := ‖ξ s - ξ 0‖ with hb
  have hε : 0 < a / (2 * σ) := by positivity
  have hev := (Metric.tendsto_nhds.1 htend) _ hε
  obtain ⟨T, hTT⟩ := Filter.eventually_atBot.1 hev
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((2 * σ * b + a * |s|) / (a * σ)) ((s - T) / σ))
  have hm1 : (2 * σ * b + a * |s|) / (a * σ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm2 : (s - T) / σ < m := lt_of_le_of_lt (le_max_right _ _) hm
  set tm : ℝ := s + m * τ' with htm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have htmσ : tm = s - m * σ := by rw [htm, hσ]; ring
  have htmT : tm ≤ T := by
    rw [htmσ]
    have := (div_lt_iff₀ hσ0).1 hm2
    linarith
  have htm0 : tm < 0 := by rw [htmσ]; nlinarith [mul_nonneg hm0 hσ0.le]
  have hxi : ξ tm = γ s + (m : ℝ) • e' := by
    rw [(hγξ tm htm0.le).1, htm]; exact ob_iter_shift hrel m s
  have hlt := hTT tm htmT
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonpos htm0.le] at hlt
  have hξs : ξ s = γ s := (hγξ s hs.le).1
  have hlow : (m : ℝ) * a - b ≤ ‖ξ tm - ξ 0‖ := by
    have hd : ξ tm - ξ 0 = (m : ℝ) • e' + (ξ s - ξ 0) := by rw [hxi, ← hξs]; abel
    have h1 := norm_sub_norm_le ((m : ℝ) • e') (-(ξ s - ξ 0))
    rw [norm_smul, Real.norm_of_nonneg hm0, hn, norm_neg, sub_neg_eq_add, ← hd] at h1
    linarith
  have hden : 0 < -tm := by linarith
  rw [inv_mul_lt_iff₀ hden] at hlt
  have hmam : a * σ * (2 * σ * b + a * |s|) / (a * σ) = 2 * σ * b + a * |s| := by
    field_simp
  have hmb : 2 * σ * b + a * |s| < m * (a * σ) := by
    have := (div_lt_iff₀ (by positivity)).1 hm1
    linarith
  have habs : |s| = -s := abs_of_neg hs
  rw [htmσ] at hden
  have hgoal : a / (2 * σ) * (-(s - m * σ)) ≤ (m : ℝ) * a - b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The bounded orbit** (Tran, Lemma 6.23, Case 1, `chapter-convextorus.tex`, lines 1239–1262).
In dimension one, let `H` be periodic, coercive and Tonelli, let `H̄` be differentiable at `p` with
`DH̄(p) = 0`, `v` a continuous periodic solution of the cell problem at `p` and `ξ` a backward
characteristic of `v`. Then `|ξ(t) - ξ(0)| ≤ 1` for all `t < 0`. -/
theorem backwardCharacteristic_bounded_of_flat {θ : ℝ}
    {H : Euc 1 → Euc 1 → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) {p : Euc 1} {v : Euc 1 → ℝ} {x : Euc 1} {ξ : ℝ → Euc 1}
    (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ)
    (hdiff : DifferentiableAt ℝ (effectiveHamiltonian hH) p)
    (hgrad : gradient (effectiveHamiltonian hH) p = 0) :
    ∀ t : ℝ, t < 0 → ‖ξ t - ξ 0‖ ≤ 1 := by
  have htend := tendsto_avg_of_differentiableAt hH hT hv hvp hcell hξ hdiff
  rw [hgrad] at htend
  have hnoshift : ∀ {s s' : ℝ}, s < 0 → s' < 0 → ∀ z : ℤ,
      ξ s' = ξ s + latVec (fun _ => z) → z = 0 := by
    intro s s' hs hs' z hz
    have := ob_no_shift hH hT hv hvp hcell hξ htend hs hs' hz
    have h0 := congrFun (congrArg (fun w : Euc 1 => (w : Fin 1 → ℝ)) this) 0
    simpa [latVec] using h0
  have hcont : ContinuousOn (fun s => ξ s 0) (Iic 0) :=
    (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hξ.1.continuousOn
  intro t₁ ht₁
  by_contra hlt
  push_neg at hlt
  have hnorm : ‖ξ t₁ - ξ 0‖ = |ξ t₁ 0 - ξ 0 0| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hnorm] at hlt
  have hI : ContinuousOn (fun s => ξ s 0) (Icc t₁ 0) := hcont.mono fun s hs => hs.2
  rcases lt_abs.1 hlt with hA | hB
  · -- ξ t₁ 0 - ξ 0 0 > 1
    have hmem : ξ t₁ 0 - 1 ∈ Icc (ξ 0 0) (ξ t₁ 0) := ⟨by linarith, by linarith⟩
    obtain ⟨s₀, hs₀, hfs⟩ := intermediate_value_Icc' ht₁.le hI hmem
    have hs₀neg : s₀ < 0 := lt_of_le_of_ne hs₀.2 fun h => by
      rw [h] at hfs; linarith
    have := hnoshift ht₁ hs₀neg (-1) (by
      ext i; fin_cases i; simp [latVec]; linarith)
    omega
  · have hmem : ξ t₁ 0 + 1 ∈ Icc (ξ t₁ 0) (ξ 0 0) := ⟨by linarith, by linarith⟩
    obtain ⟨s₀, hs₀, hfs⟩ := intermediate_value_Icc ht₁.le hI hmem
    have hs₀neg : s₀ < 0 := lt_of_le_of_ne hs₀.2 fun h => by
      rw [h] at hfs; linarith
    have := hnoshift ht₁ hs₀neg 1 (by
      ext i; fin_cases i; simp [latVec]; linarith)
    omega

/-- **The rate in Case 1 of Lemma 6.23**: under the hypotheses of
`backwardCharacteristic_bounded_of_flat`,
`|(ξ(t) - ξ(0)) / t - DH̄(p)| ≤ 1 / |t|` for all `t < 0`. -/
theorem rate_of_gradient_zero {θ : ℝ}
    {H : Euc 1 → Euc 1 → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) {p : Euc 1} {v : Euc 1 → ℝ} {x : Euc 1} {ξ : ℝ → Euc 1}
    (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ)
    (hdiff : DifferentiableAt ℝ (effectiveHamiltonian hH) p)
    (hgrad : gradient (effectiveHamiltonian hH) p = 0) :
    ∀ t : ℝ, t < 0 →
      ‖t⁻¹ • (ξ t - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ 1 / (-t) := by
  intro t ht
  have hb := backwardCharacteristic_bounded_of_flat hH hT hv hvp hcell hξ hdiff hgrad t ht
  rw [hgrad, sub_zero, norm_smul, norm_inv, Real.norm_of_nonpos ht.le]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ -t))
  simpa [one_div] using this

end Bounded

end PDEBase.HamiltonJacobi
