/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.TorusWeakDerivative
import PDEBase.Parabolic.HeatKernel
import PDEBase.Parabolic.HeatCauchy
import AnalysisBase.Domains.EuclideanCell

/-!
# The counterexample, the straight-line bound and Gaussian averaging

First part of `PDEBase.HamiltonJacobi.SubsolutionControlBound`: the measure of the unit cell, the
counterexample `gpv_prop_3_12_printed_false`, the straight-line control bound, and the Gaussian
moment and periodization bounds. The two helpers used by the second part are public.
-/

open MeasureTheory Real Set Filter Topology Metric ContinuousLinearMap Function
  AnalysisBase.Domains PDEBase.Parabolic
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Measure of the unit cell and counterexample to printed Proposition 3.12 -/

/-- **Refutation of the printed bound in GPV §3.4, Proposition 3.12 (pp. 27–28):**
For every `d ≥ 1`, `T > 0`, `γ > 1`, `p > d + 1`, and every candidate constant `C : ℝ`, there
exist smooth periodic `u ≥ 0` with `u(T, ·) = 0` and continuous periodic `V` solving (3.28)
`-u_t + (1 / γ) |Du|^γ + V ≤ 0` on `[0, T] × ℝ^d` such that
`C + C * ‖V‖_{L^p(𝕋^d × [0, T])}^{γ' p / (d + γ' p)} < u(0, 0)`. -/
theorem gpv_prop_3_12_printed_false
    {d : ℕ} (hd : 1 ≤ d) {T γ p : ℝ} (hT : 0 < T) (hγ : 1 < γ) (hp : (d : ℝ) + 1 < p)
    (C : ℝ) :
    let γ' : ℝ := γ / (γ - 1)
    let θ : ℝ := γ' * p / ((d : ℝ) + γ' * p)
    ∃ (u V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 2 u ∧
      Continuous V ∧
      (∀ t, IsPeriodic (fun x => u (t, x))) ∧
      (∀ t, IsPeriodic (fun x => V (t, x))) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u (t, x)) ∧
      (∀ x, u (T, x) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        -deriv (fun s => u (s, x)) t +
            (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤ 0) ∧
      C + C * ((∫ s in Set.Ioc 0 T, ∫ y in euclideanCell d, |V (s, y)| ^ p) ^ (1 / p)) ^ θ <
        u (0, 0) := by
  intro γ' θ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hp_pos : 0 < p := by linarith
  have hγ'_pos : 0 < γ' := div_pos (by linarith) (by linarith)
  have hden_pos : 0 < (d : ℝ) + γ' * p := by positivity
  have hθ_pos : 0 < θ := div_pos (mul_pos hγ'_pos hp_pos) hden_pos
  have hθ_lt_1 : θ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_1
  let B : ℝ := (|C| + 1) * (1 + T ^ (θ / p)) / T + 1
  have hB_pos : 0 < B := by positivity
  let K : ℝ := max 1 (B ^ (1 / (1 - θ)))
  have hK_ge_1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge_1
  let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q => K * (T - q.1)
  let V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun _ => -K
  have hu_c2 : ContDiff ℝ 2 u := contDiff_const.mul (contDiff_const.sub contDiff_fst)
  have hV_cont : Continuous V := continuous_const
  refine ⟨u, V, hu_c2, hV_cont, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact mul_nonneg hK_pos.le (sub_nonneg.mpr ht.2)
  · intro x; simp [u]
  · intro t _ x
    have hut : deriv (fun s => u (s, x)) t = -K := by
      have h : HasDerivAt (fun s : ℝ => K * (T - s)) (-K) t := by
        simpa using ((hasDerivAt_id t).const_sub T).const_mul K
      exact h.deriv
    have hdu : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => u (t, y)) x = 0 := by
      dsimp only [u]
      exact fderiv_const_apply _
    rw [hut, hdu, norm_zero, Real.zero_rpow (by linarith : γ ≠ 0)]
    dsimp only [V]
    linarith
  · have hvol : (volume (euclideanCell d)).toReal = 1 := by
      rw [volume_euclideanCell d, ENNReal.toReal_one]
    have hint_V : (∫ s in Set.Ioc 0 T, ∫ y in euclideanCell d, |V (s, y)| ^ p) = T * K ^ p := by
      simp only [V, abs_neg, abs_of_pos hK_pos, setIntegral_const, smul_eq_mul,
        Measure.real, hvol, one_mul, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
    rw [hint_V]
    have hnorm_V : ((T * K ^ p) ^ (1 / p)) ^ θ = T ^ (θ / p) * K ^ θ := by
      rw [Real.mul_rpow hT.le (Real.rpow_nonneg hK_pos.le _),
        ← Real.rpow_mul hK_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg hT.le _) hK_pos.le,
        ← Real.rpow_mul hT.le, one_div_mul_eq_div]
    rw [hnorm_V]
    have hK_1mθ : B ≤ K ^ (1 - θ) := by
      have h1 : B = (B ^ (1 / (1 - θ))) ^ (1 - θ) := by
        rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel h1mθ_pos.ne', Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) (le_max_right _ _) h1mθ_pos.le
    have hK_θ_le : K ^ θ * B ≤ K := by
      have h1 := mul_le_mul_of_nonneg_left hK_1mθ (Real.rpow_nonneg hK_pos.le θ)
      rw [← Real.rpow_add hK_pos, add_sub_cancel, Real.rpow_one] at h1
      exact h1
    have hK_θ_ge_1 : 1 ≤ K ^ θ := Real.one_le_rpow hK_ge_1 hθ_pos.le
    have hC_le : C + C * (T ^ (θ / p) * K ^ θ) ≤ |C| * (1 + T ^ (θ / p)) * K ^ θ := by
      have h1 : C ≤ |C| := le_abs_self C
      have h2 : C * (T ^ (θ / p) * K ^ θ) ≤ |C| * (T ^ (θ / p) * K ^ θ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : |C| ≤ |C| * K ^ θ := by
        have := mul_le_mul_of_nonneg_left hK_θ_ge_1 (abs_nonneg C)
        linarith
      linarith
    have hstrict : |C| * (1 + T ^ (θ / p)) < B * T := by
      dsimp only [B]
      rw [add_mul, div_mul_cancel₀ _ hT.ne']
      nlinarith [Real.rpow_nonneg hT.le (θ / p), hT]
    have hmul_strict : |C| * (1 + T ^ (θ / p)) * K ^ θ < B * T * K ^ θ :=
      mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hK_pos θ)
    have hBTK : B * T * K ^ θ ≤ K * T := by
      have : B * T * K ^ θ = T * (K ^ θ * B) := by ring
      rw [this]
      nlinarith [hT, hK_θ_le]
    change C + C * (T ^ (θ / p) * K ^ θ) < K * (T - 0)
    rw [sub_zero]
    linarith

/-! ### Helper lemmas for the corrected Proposition 3.12 -/

/-- Straight-line control bound: a `C²` subsolution `u` satisfies
`u (t, x) ≤ u (T, x + y) + (1 / γ') (T - t) ^ (1 - γ') ‖y‖ ^ γ' - ∫ V` along the segment from
`x` to `x + y`, with `γ' = γ / (γ - 1)`. -/
theorem straight_line_control_bound
    {d : ℕ} {T γ : ℝ} (_hT : 0 < T) (hγ : 1 < γ)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ))
    (hsub : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u (s, x)) t +
          (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    let γ' : ℝ := γ / (γ - 1)
    u (t, x) ≤ u (T, x + y) +
      (1 / γ') * (T - t) ^ (1 - γ') * ‖y‖ ^ γ' -
      ∫ s in t..T, V (s, x + ((s - t) / (T - t)) • y) := by
  intro γ'
  have hTt_pos : 0 < T - t := sub_pos.mpr htT
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ'_pos : 0 < γ' := div_pos hγ_pos (sub_pos.mpr hγ)
  have hconj : γ.HolderConjugate γ' := Real.holderConjugate_iff.mpr ⟨hγ, by
    dsimp [γ']; field_simp [sub_ne_zero.mpr hγ.ne']; ring⟩
  let path : ℝ → EuclideanSpace ℝ (Fin d) := fun s => x + ((s - t) / (T - t)) • y
  let f : ℝ → ℝ := fun s => u (s, path s)
  have hpath_deriv : ∀ s : ℝ, HasDerivAt path ((1 / (T - t)) • y) s := fun s => by
    have hlin : HasDerivAt (fun r : ℝ => (r - t) / (T - t)) (1 / (T - t)) s := by
      simpa using ((hasDerivAt_id s).sub_const t).div_const (T - t)
    exact (hlin.smul_const y).const_add x
  have hf_deriv : ∀ s : ℝ,
      HasDerivAt f (fderiv ℝ u (s, path s) (1, (1 / (T - t)) • y)) s := fun s =>
    (hu.differentiable (by norm_num) (s, path s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hpath_deriv s))
  have hf_deriv_split : ∀ s : ℝ,
      fderiv ℝ u (s, path s) (1, (1 / (T - t)) • y) =
        deriv (fun r => u (r, path s)) s +
          fderiv ℝ (fun z => u (s, z)) (path s) ((1 / (T - t)) • y) := by
    intro s
    have hdu := (hu.differentiable (by norm_num) (s, path s)).hasFDerivAt
    have ht_eq : deriv (fun r => u (r, path s)) s = fderiv ℝ u (s, path s) (1, 0) :=
      (hdu.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (path s)))).deriv
    have hx_eq : fderiv ℝ (fun z => u (s, z)) (path s) ((1 / (T - t)) • y) =
        fderiv ℝ u (s, path s) (0, (1 / (T - t)) • y) := by
      have hemb : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => (s, z))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) (path s) :=
        (hasFDerivAt_const s (path s)).prodMk (hasFDerivAt_id (path s))
      have h1 := (hdu.comp (path s) hemb).fderiv
      change fderiv ℝ (u ∘ Prod.mk s) (path s) ((1 / (T - t)) • y) = _
      rw [h1]
      rfl
    rw [ht_eq, hx_eq, ← map_add]
    congr 1
    ext <;> simp
  have hf_ge : ∀ s ∈ Set.Icc t T,
      -(1 / γ') * (‖y‖ / (T - t)) ^ γ' + V (s, path s) ≤
        fderiv ℝ u (s, path s) (1, (1 / (T - t)) • y) := by
    intro s hs
    rw [hf_deriv_split s]
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨ht0.trans hs.1, hs.2⟩
    have hsub_s := hsub s hs_Icc (path s)
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ (fun z => u (s, z)) (path s)
    have hL_bound : -L ((1 / (T - t)) • y) ≤ ‖L‖ * (‖y‖ / (T - t)) := by
      have h1 : -L ((1 / (T - t)) • y) ≤ ‖L ((1 / (T - t)) • y)‖ :=
        (neg_le_abs _).trans (le_of_eq (Real.norm_eq_abs _).symm)
      have h2 : ‖L ((1 / (T - t)) • y)‖ ≤ ‖L‖ * ‖(1 / (T - t)) • y‖ := L.le_opNorm _
      have h3 : ‖(1 / (T - t)) • y‖ = ‖y‖ / (T - t) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
      rw [h3] at h2
      linarith
    have hyoung : ‖L‖ * (‖y‖ / (T - t)) ≤
        ‖L‖ ^ γ / γ + (‖y‖ / (T - t)) ^ γ' / γ' :=
      Real.young_inequality_of_nonneg (norm_nonneg L) (by positivity) hconj
    have hdiv1 : ‖L‖ ^ γ / γ = (1 / γ) * ‖L‖ ^ γ := by ring
    have hdiv2 : (‖y‖ / (T - t)) ^ γ' / γ' = (1 / γ') * (‖y‖ / (T - t)) ^ γ' := by ring
    have hL_ge : -(1 / γ) * ‖L‖ ^ γ - (1 / γ') * (‖y‖ / (T - t)) ^ γ' ≤
        L ((1 / (T - t)) • y) := by linarith only [hL_bound, hyoung, hdiv1, hdiv2]
    dsimp only [L] at hL_ge
    linarith only [hL_ge, hsub_s]
  have hcont_df : Continuous (fun s => fderiv ℝ u (s, path s) (1, (1 / (T - t)) • y)) := by
    have hp_cont : Continuous (fun s : ℝ => (s, path s)) :=
      continuous_id.prodMk (continuous_const.add
        (((continuous_id.sub continuous_const).div_const (T - t)).smul continuous_const))
    exact ((hu.continuous_fderiv (by norm_num)).comp hp_cont).clm_apply continuous_const
  have hftc : ∫ s in t..T, fderiv ℝ u (s, path s) (1, (1 / (T - t)) • y) = f T - f t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf_deriv s)
      (hcont_df.intervalIntegrable t T)
  have hcont_Vpath : ContinuousOn (fun s => V (s, path s)) (Set.Icc t T) := by
    have hp_cont : Continuous (fun s : ℝ => (s, path s)) :=
      continuous_id.prodMk (continuous_const.add
        (((continuous_id.sub continuous_const).div_const (T - t)).smul continuous_const))
    exact hV_cont.comp hp_cont.continuousOn fun s hs => ⟨⟨ht0.trans hs.1, hs.2⟩, trivial⟩
  have hint_V : IntervalIntegrable (fun s => V (s, path s)) volume t T :=
    hcont_Vpath.intervalIntegrable_of_Icc htT.le
  have hint_lhs : IntervalIntegrable
      (fun s => -(1 / γ') * (‖y‖ / (T - t)) ^ γ' + V (s, path s)) volume t T :=
    intervalIntegrable_const.add hint_V
  have hmono := intervalIntegral.integral_mono_on htT.le hint_lhs
    (hcont_df.intervalIntegrable t T) hf_ge
  rw [hftc, intervalIntegral.integral_add intervalIntegrable_const hint_V,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hfT : f T = u (T, x + y) := by
    simp [f, path, div_self hTt_pos.ne']
  have hft : f t = u (t, x) := by
    simp [f, path]
  have hconst_eq : (T - t) * (-(1 / γ') * (‖y‖ / (T - t)) ^ γ') =
      -((1 / γ') * (T - t) ^ (1 - γ') * ‖y‖ ^ γ') := by
    rw [Real.div_rpow (norm_nonneg y) hTt_pos.le, Real.rpow_sub hTt_pos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hTt_pos γ').ne']
  rw [hfT, hft, hconst_eq] at hmono
  linarith

/-! ### 1D and `d`-dimensional Gaussian moment and periodization bounds -/

private def gauss1D (ρ r : ℝ) : ℝ :=
  (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2) * rexp (-r ^ 2 / (2 * ρ ^ 2))

private theorem gauss1D_pos {ρ : ℝ} (hρ : 0 < ρ) (r : ℝ) : 0 < gauss1D ρ r := by
  unfold gauss1D; positivity

private theorem gauss1D_even (ρ r : ℝ) : gauss1D ρ (-r) = gauss1D ρ r := by
  simp [gauss1D]

private theorem gauss1D_antitoneOn {ρ : ℝ} (hρ : 0 < ρ) :
    AntitoneOn (gauss1D ρ) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold gauss1D
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
  linarith

private theorem integral_gauss1D {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r : ℝ, gauss1D ρ r = 1 := by
  have hb : 0 < 1 / (2 * ρ ^ 2) := by positivity
  have h := integral_gaussian (1 / (2 * ρ ^ 2))
  unfold gauss1D
  rw [integral_const_mul]
  have heq : ∀ r : ℝ, rexp (-r ^ 2 / (2 * ρ ^ 2)) = rexp (-(1 / (2 * ρ ^ 2)) * r ^ 2) := fun r => by
    congr 1; ring
  simp_rw [heq]
  rw [h]
  have h1 : π / (1 / (2 * ρ ^ 2)) = 2 * π * ρ ^ 2 := by field_simp
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : 0 < 2 * π * ρ ^ 2)]
  have h0 : -(1 : ℝ) / 2 + 1 / 2 = 0 := by ring
  rw [h0, Real.rpow_zero]

private theorem integrable_gauss1D {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (gauss1D ρ) volume := by
  by_contra hnot
  have h := integral_gauss1D hρ
  rw [integral_undef hnot] at h
  exact zero_ne_one h

private theorem integral_gauss1D_Ioi {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Set.Ioi (0 : ℝ), gauss1D ρ r = 1 / 2 := by
  have hint := integrable_gauss1D hρ
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
  rw [compl_Iic, integral_gauss1D hρ] at hsplit
  have heven : ∫ r in Set.Iic (0 : ℝ), gauss1D ρ r = ∫ r in Set.Ioi (0 : ℝ), gauss1D ρ r := by
    have h1 : ∫ r in Set.Iic (0 : ℝ), gauss1D ρ r = ∫ r in Set.Iio (0 : ℝ), gauss1D ρ r :=
      setIntegral_congr_set Iio_ae_eq_Iic.symm
    rw [h1]
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Set.Ioi (0 : ℝ)))
        (volume.restrict (Set.Iio (0 : ℝ))) := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        (s := Set.Iio (0 : ℝ)) measurableSet_Iio
      have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext x; simp
      rwa [hpre] at h
    rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (gauss1D ρ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    exact gauss1D_even ρ r
  linarith

private theorem tsum_gauss1D_pos_le {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) :
    ∑' m : ℕ, ENNReal.ofReal (gauss1D ρ (r + (m + 1 : ℕ))) ≤ ENNReal.ofReal (1 / 2) := by
  have hint := (integrable_gauss1D hρ).integrableOn (s := Set.Ioi (0 : ℝ))
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (gauss1D ρ (r + (m + 1 : ℕ))) ≤
        ∫⁻ u in Set.Ioc (m : ℝ) (m + 1 : ℝ), ENNReal.ofReal (gauss1D ρ u) := by
    intro m
    have hle : ∀ u ∈ Set.Ioc (m : ℝ) (m + 1 : ℝ),
        ENNReal.ofReal (gauss1D ρ (r + (m + 1 : ℕ))) ≤ ENNReal.ofReal (gauss1D ρ u) := by
      intro u hu
      refine ENNReal.ofReal_le_ofReal (gauss1D_antitoneOn hρ ?_ ?_ ?_)
      · exact (Nat.cast_nonneg m).trans hu.1.le
      · change 0 ≤ r + ((m + 1 : ℕ) : ℝ); positivity
      · push_cast; linarith [hu.2]
    have hvol : volume (Set.Ioc (m : ℝ) (m + 1 : ℝ)) = 1 := by
      rw [Real.volume_Ioc]
      norm_num
    calc ENNReal.ofReal (gauss1D ρ (r + (m + 1 : ℕ)))
        = ∫⁻ _ in Set.Ioc (m : ℝ) (m + 1 : ℝ),
            ENNReal.ofReal (gauss1D ρ (r + (m + 1 : ℕ))) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ u in Set.Ioc (m : ℝ) (m + 1 : ℝ), ENNReal.ofReal (gauss1D ρ u) :=
          setLIntegral_mono' measurableSet_Ioc hle
  have hsum_le : ∑' m : ℕ, ENNReal.ofReal (gauss1D ρ (r + (m + 1 : ℕ))) ≤
      ∑' m : ℕ, ∫⁻ u in Set.Ioc (m : ℝ) (m + 1 : ℝ), ENNReal.ofReal (gauss1D ρ u) :=
    ENNReal.tsum_le_tsum hterm
  have hdisj : Pairwise (Disjoint on fun m : ℕ => Set.Ioc (m : ℝ) (m + 1 : ℝ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i + 1 : ℝ) ≤ j := by exact_mod_cast hlt
      linarith [hui.2, huj.1]
    · have : (j + 1 : ℝ) ≤ i := by exact_mod_cast hgt
      linarith [huj.2, hui.1]
  have hunion : (⋃ m : ℕ, Set.Ioc (m : ℝ) (m + 1 : ℝ)) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨m, hm1, _⟩; exact lt_of_le_of_lt (Nat.cast_nonneg m) hm1
    · intro hu
      refine ⟨Nat.ceil u - 1, ?_, ?_⟩
      · have hpos : 1 ≤ Nat.ceil u := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu).ne'
        have hlt := Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hu) zero_lt_one)
        exact_mod_cast hlt
      · have hpos : 1 ≤ Nat.ceil u := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu).ne'
        have heq : ((Nat.ceil u - 1 : ℕ) : ℝ) + 1 = (Nat.ceil u : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hpos
        rw [heq]
        exact Nat.le_ceil u
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj, hunion] at hsum_le
  have hofReal :
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (gauss1D ρ u) = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun u => (gauss1D_pos hρ u).le), integral_gauss1D_Ioi hρ]
  exact hsum_le.trans_eq hofReal

private theorem tsum_nat_split (g : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, g n = g 0 + ∑' m : ℕ, g (m + 1) := by
  rw [ENNReal.tsum_eq_add_tsum_ite 0]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n ≠ 0}) (fun n hn => by
    simp only [Function.mem_support] at hn
    exact fun h => hn (by simp [h]))]
  let e : ℕ ≃ ({n : ℕ | n ≠ 0} : Set ℕ) :=
    { toFun := fun m => ⟨m + 1, Nat.succ_ne_zero m⟩
      invFun := fun k => k.1 - 1
      left_inv := fun m => by simp
      right_inv := fun ⟨k, hk⟩ => Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)) }
  trans (∑' k : ({n : ℕ | n ≠ 0} : Set ℕ), g k.1)
  · refine tsum_congr fun k => ite_eq_right (fun h => absurd h k.2)
  · rw [← e.tsum_eq]; rfl

private theorem tsum_int_split (f : ℤ → ℝ≥0∞) :
    ∑' k : ℤ, f k =
      f 0 + f (-1) + (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) +
        (∑' m : ℕ, f (-((m + 2 : ℕ) : ℤ))) := by
  have hnat := tsum_of_nat_of_neg_add_one (f := f) ENNReal.summable ENNReal.summable
  rw [hnat, tsum_nat_split (fun n : ℕ => f (n : ℤ)),
    tsum_nat_split (fun n : ℕ => f (-((n : ℤ) + 1)))]
  have h0 : f (-(((0 : ℕ) : ℤ) + 1)) = f (-1) := by norm_num
  have h2 : (fun m : ℕ => f (-(((m + 1 : ℕ) : ℤ) + 1))) =
      fun m : ℕ => f (-((m + 2 : ℕ) : ℤ)) := by
    ext m; push_cast; rfl
  have hz : f ((0 : ℕ) : ℤ) = f 0 := rfl
  rw [h0, h2, hz]
  ac_rfl

private theorem tsum_gauss1D_int_le {ρ r : ℝ} (hρ : 0 < ρ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∑' k : ℤ, ENNReal.ofReal (gauss1D ρ (r + k)) ≤
      ENNReal.ofReal (1 + gauss1D ρ r + gauss1D ρ (r - 1)) := by
  let f : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (gauss1D ρ (r + k))
  change ∑' k : ℤ, f k ≤ _
  rw [tsum_int_split f]
  have h1 : (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) ≤ ENNReal.ofReal (1 / 2) := by
    have heq : (fun m : ℕ => f ((m + 1 : ℕ) : ℤ)) =
        fun m : ℕ => ENNReal.ofReal (gauss1D ρ (r + (m + 1 : ℕ))) := by
      ext m; dsimp only [f]; rw [Int.cast_natCast]
    rw [heq]
    exact tsum_gauss1D_pos_le hρ hr.1.le
  have h2 : ∑' m : ℕ, f (-((m + 2 : ℕ) : ℤ)) ≤ ENNReal.ofReal (1 / 2) := by
    have heq : ∀ m : ℕ, f (-((m + 2 : ℕ) : ℤ)) =
        ENNReal.ofReal (gauss1D ρ ((1 - r) + (m + 1 : ℕ))) := fun m => by
      dsimp only [f]
      rw [← gauss1D_even ρ]
      congr 2
      push_cast
      ring
    simp_rw [heq]
    exact tsum_gauss1D_pos_le hρ (sub_nonneg.mpr hr.2)
  have hf0 : f 0 = ENNReal.ofReal (gauss1D ρ r) := by simp [f]
  have hfm1 : f (-1) = ENNReal.ofReal (gauss1D ρ (r - 1)) := by
    simp [f, sub_eq_add_neg]
  rw [hf0, hfm1]
  have hg1 : 0 ≤ gauss1D ρ r := (gauss1D_pos hρ r).le
  have hg2 : 0 ≤ gauss1D ρ (r - 1) := (gauss1D_pos hρ (r - 1)).le
  calc ENNReal.ofReal (gauss1D ρ r) + ENNReal.ofReal (gauss1D ρ (r - 1)) +
        ∑' m : ℕ, f (m + 1 : ℕ) + ∑' m : ℕ, f (-((m + 2 : ℕ) : ℤ))
      ≤ ENNReal.ofReal (gauss1D ρ r) + ENNReal.ofReal (gauss1D ρ (r - 1)) +
        ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by gcongr
    _ = ENNReal.ofReal (1 + gauss1D ρ r + gauss1D ρ (r - 1)) := by
        rw [← ENNReal.ofReal_add hg1 hg2,
          ← ENNReal.ofReal_add (add_nonneg hg1 hg2) (by norm_num),
          ← ENNReal.ofReal_add (by linarith) (by norm_num)]
        congr 1
        ring

private theorem lintegral_gauss1D_rpow {ρ q : ℝ} (hρ : 0 < ρ) (hq : 1 ≤ q) :
    (∫⁻ r : ℝ, ENNReal.ofReal (gauss1D ρ r) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q))) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hrpow : ∀ r : ℝ, (gauss1D ρ r) ^ q =
      q ^ (-(1 : ℝ) / 2) * (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * (q - 1)) *
        gauss1D (ρ / Real.sqrt q) r := by
    intro r
    have h2p : 0 < 2 * π * ρ ^ 2 := by positivity
    have hsq : (ρ / Real.sqrt q) ^ 2 = ρ ^ 2 / q := by
      rw [div_pow, Real.sq_sqrt hq_pos.le]
    unfold gauss1D
    rw [hsq, Real.mul_rpow (Real.rpow_nonneg h2p.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul h2p.le, ← Real.exp_mul]
    have hexp : -r ^ 2 / (2 * ρ ^ 2) * q = -r ^ 2 / (2 * (ρ ^ 2 / q)) := by field_simp
    rw [hexp]
    have hdiv : 2 * π * (ρ ^ 2 / q) = (2 * π * ρ ^ 2) / q := by ring
    rw [hdiv, Real.div_rpow h2p.le hq_pos.le]
    have hq_ne : q ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    have hadd : (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * (q - 1)) * (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2) =
        (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * q) := by
      rw [← Real.rpow_add h2p]; congr 1; ring
    calc (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * q) * rexp (-r ^ 2 / (2 * (ρ ^ 2 / q)))
        = (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * (q - 1)) * (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2) *
            rexp (-r ^ 2 / (2 * (ρ ^ 2 / q))) := by rw [hadd]
      _ = q ^ (-(1 : ℝ) / 2) * (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * (q - 1)) *
            ((2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2) / q ^ (-(1 : ℝ) / 2) *
              rexp (-r ^ 2 / (2 * (ρ ^ 2 / q)))) := by field_simp [hq_ne]
  have hint : Integrable (fun r : ℝ => (gauss1D ρ r) ^ q) volume := by
    simp_rw [hrpow]
    exact (integrable_gauss1D (div_pos hρ (Real.sqrt_pos.mpr hq_pos))).const_mul _
  have hval : ∫ r : ℝ, (gauss1D ρ r) ^ q =
      q ^ (-(1 : ℝ) / 2) * (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * (q - 1)) := by
    simp_rw [hrpow]
    rw [integral_const_mul, integral_gauss1D (div_pos hρ (Real.sqrt_pos.mpr hq_pos)), mul_one]
  have hlint : ∫⁻ r : ℝ, ENNReal.ofReal (gauss1D ρ r) ^ q =
      ENNReal.ofReal (q ^ (-(1 : ℝ) / 2) * (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * (q - 1))) := by
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun r => Real.rpow_nonneg (gauss1D_pos hρ r).le _)]
    refine lintegral_congr fun r => ?_
    exact ENNReal.ofReal_rpow_of_nonneg (gauss1D_pos hρ r).le hq_pos.le
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq_pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul (by positivity)]
  have hq_le_1 : q ^ (-(1 : ℝ) / 2 * (1 / q)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq (by
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (one_div_nonneg.mpr hq_pos.le))
  have hbase : (2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2 * (q - 1) * (1 / q)) =
      (2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q)) := by
    have hexp : -(1 : ℝ) / 2 * (q - 1) * (1 / q) = -(1 : ℝ) / 2 * (1 - 1 / q) := by
      field_simp [hq_pos.ne']
    rw [hexp, Real.mul_rpow (by positivity) (sq_nonneg ρ),
      show ρ ^ 2 = ρ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hρ.le]
    congr 2
    ring
  rw [hbase]
  simpa using mul_le_mul_of_nonneg_right hq_le_1 (by positivity :
    0 ≤ (2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q)))

private theorem lintegral_1d_periodized_bound {ρ q : ℝ} (hρ : 0 < ρ) (hq : 1 ≤ q) :
    (∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (1 + gauss1D ρ r + gauss1D ρ (r - 1)) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (1 + 2 * (2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q))) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hf1 : AEMeasurable (fun _ : ℝ => ENNReal.ofReal 1) μ := aemeasurable_const
  have hgc : Continuous (gauss1D ρ) := by unfold gauss1D; fun_prop
  have hf2 : AEMeasurable (fun r : ℝ => ENNReal.ofReal (gauss1D ρ r)) μ :=
    (ENNReal.continuous_ofReal.comp hgc).aemeasurable
  have hf3 : AEMeasurable (fun r : ℝ => ENNReal.ofReal (gauss1D ρ (r - 1))) μ :=
    (ENNReal.continuous_ofReal.comp (hgc.comp (continuous_id.sub continuous_const))).aemeasurable
  have heq : ∀ r : ℝ, ENNReal.ofReal (1 + gauss1D ρ r + gauss1D ρ (r - 1)) =
      ENNReal.ofReal 1 + ENNReal.ofReal (gauss1D ρ r) + ENNReal.ofReal (gauss1D ρ (r - 1)) := by
    intro r
    rw [ENNReal.ofReal_add (add_nonneg zero_le_one (gauss1D_pos hρ r).le) (gauss1D_pos hρ _).le,
      ENNReal.ofReal_add zero_le_one (gauss1D_pos hρ _).le]
  simp_rw [heq]
  have hm1 := ENNReal.lintegral_Lp_add_le (hf1.add hf2) hf3 hq
  have hm2 := ENNReal.lintegral_Lp_add_le hf1 hf2 hq
  have hnorm1 : (∫⁻ _ : ℝ, (ENNReal.ofReal 1) ^ q ∂μ) ^ (1 / q) = ENNReal.ofReal 1 := by
    have hvol : μ Set.univ = 1 := by
      simp [μ, Real.volume_Ioc]
    simp [lintegral_const, hvol]
  have hnorm2 : (∫⁻ r : ℝ, ENNReal.ofReal (gauss1D ρ r) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q))) := by
    dsimp only [μ]
    exact (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
      (one_div_nonneg.mpr hq_pos.le)).trans (lintegral_gauss1D_rpow hρ hq)
  have hnorm3 : (∫⁻ r : ℝ, ENNReal.ofReal (gauss1D ρ (r - 1)) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q))) := by
    dsimp only [μ]
    refine (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
      (one_div_nonneg.mpr hq_pos.le)).trans ?_
    rw [lintegral_sub_right_eq_self (fun r : ℝ => ENNReal.ofReal (gauss1D ρ r) ^ q) 1]
    exact lintegral_gauss1D_rpow hρ hq
  have hterm_nn : 0 ≤ (2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q)) := by
    positivity
  calc (∫⁻ r : ℝ, (ENNReal.ofReal 1 + ENNReal.ofReal (gauss1D ρ r) +
          ENNReal.ofReal (gauss1D ρ (r - 1))) ^ q ∂μ) ^ (1 / q)
      ≤ (∫⁻ r : ℝ, (ENNReal.ofReal 1 + ENNReal.ofReal (gauss1D ρ r)) ^ q ∂μ) ^ (1 / q) +
          (∫⁻ r : ℝ, ENNReal.ofReal (gauss1D ρ (r - 1)) ^ q ∂μ) ^ (1 / q) := hm1
    _ ≤ (∫⁻ _ : ℝ, (ENNReal.ofReal 1) ^ q ∂μ) ^ (1 / q) +
          (∫⁻ r : ℝ, ENNReal.ofReal (gauss1D ρ r) ^ q ∂μ) ^ (1 / q) +
          (∫⁻ r : ℝ, ENNReal.ofReal (gauss1D ρ (r - 1)) ^ q ∂μ) ^ (1 / q) := by
        gcongr
        exact hm2
    _ ≤ ENNReal.ofReal 1 +
          ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q))) +
          ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q))) := by
        rw [hnorm1]
        gcongr
    _ = ENNReal.ofReal (1 + 2 * (2 * π) ^ (-(1 : ℝ) / 2 * (1 - 1 / q)) * ρ ^ (-(1 - 1 / q))) := by
        rw [← ENNReal.ofReal_add zero_le_one hterm_nn,
          ← ENNReal.ofReal_add (add_nonneg zero_le_one hterm_nn) hterm_nn]
        congr 1
        ring

private theorem gauss_prod_eq_heatKernel {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (w : Fin d → ℝ) :
    ∏ i : Fin d, gauss1D ρ (w i) = heatKernel d (WithLp.toLp 2 w) (ρ ^ 2 / 2) := by
  unfold gauss1D heatKernel
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have h1 : ((2 * π * ρ ^ 2) ^ (-(1 : ℝ) / 2)) ^ d =
      (4 * π * (ρ ^ 2 / 2)) ^ (-(d : ℝ) / 2) := by
    have h4 : 4 * π * (ρ ^ 2 / 2) = 2 * π * ρ ^ 2 := by ring
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have h2 : ∑ i : Fin d, -(w i) ^ 2 / (2 * ρ ^ 2) =
      -‖WithLp.toLp 2 w‖ ^ 2 / (4 * (ρ ^ 2 / 2)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    ring
  rw [h1, h2]

private theorem tsum_fin_prod : ∀ {d : ℕ} (a : Fin d → ℤ → ℝ≥0∞),
    ∑' k : Fin d → ℤ, ∏ i : Fin d, a i (k i) = ∏ i : Fin d, ∑' m : ℤ, a i m
  | 0, _ => by simp
  | n + 1, a => by
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    rw [← e.tsum_eq]
    have hprod : ∀ p : ℤ × (Fin n → ℤ),
        ∏ i : Fin (n + 1), a i (e p i) = a 0 p.1 * ∏ j : Fin n, a j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hprod]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, tsum_fin_prod (fun j => a j.succ)]
    rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ]

private theorem ennreal_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    (∏ i ∈ s, f i) ^ q = ∏ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hq, ih]

private theorem lintegral_pi01_prod : ∀ {d : ℕ} (h : ℝ → ℝ≥0∞), Measurable h →
    ∫⁻ z in Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1), ∏ i : Fin d, h (z i) =
      (∫⁻ r in Set.Ioc (0 : ℝ) 1, h r) ^ d
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, setLIntegral_one, pow_zero]
    change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ))
      (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) 1) = 1
    rw [Measure.pi_pi]
    simp
  | n + 1, h, hh => by
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let S0 : Set ℝ := Set.Ioc (0 : ℝ) 1
    let Sn : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) 1)
    let Sn1 : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) 1)
    have hpre : e ⁻¹' (S0 ×ˢ Sn) = Sn1 := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, S0, Sn, Sn1, Set.mem_pi, Set.mem_univ,
        true_implies, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.forall_fin_succ]
      rfl
    have hmp_res : MeasurePreserving e (volume.restrict Sn1)
        ((volume.restrict S0).prod (volume.restrict Sn)) := by
      rw [Measure.prod_restrict, ← hpre]
      exact hmp.restrict_preimage
        (measurableSet_Ioc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc))
    have heq : ∀ z : Fin (n + 1) → ℝ,
        ∏ i : Fin (n + 1), h (z i) = h (e z).1 * ∏ j : Fin n, h ((e z).2 j) := fun z => by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [heq]
    have hmeas_prod : Measurable (fun p : ℝ × (Fin n → ℝ) => h p.1 * ∏ j : Fin n, h (p.2 j)) :=
      (hh.comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ => hh.comp ((measurable_pi_apply j).comp measurable_snd))
    rw [hmp_res.lintegral_comp_emb e.measurableEmbedding (fun p => h p.1 * ∏ j : Fin n, h (p.2 j))]
    rw [lintegral_prod _ hmeas_prod.aemeasurable]
    trans (∫⁻ x in S0, h x * ∫⁻ y in Sn, ∏ j : Fin n, h (y j))
    · refine lintegral_congr fun x => ?_
      exact lintegral_const_mul (h x)
        (Finset.measurable_prod _ fun j _ => hh.comp (measurable_pi_apply j))
    · rw [lintegral_pi01_prod h hh, lintegral_mul_const _ hh, pow_succ']

/-- Averaging a nonnegative continuous periodic function against the heat kernel is bounded by an
`L^p` norm over the unit cell. -/
theorem integral_periodic_mul_gaussian_le {d : ℕ} {ρ p : ℝ} (hρ : 0 < ρ) (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_per : IsPeriodic f) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ w : EuclideanSpace ℝ (Fin d), f (x + w) * heatKernel d w (ρ ^ 2 / 2) ≤
      (1 + 2 * (2 * π) ^ (-(1 : ℝ) / (2 * p)) * ρ ^ (-(1 : ℝ) / p)) ^ d *
        (∫ z in euclideanCell d, f z ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let p' : ℝ := p / (p - 1)
  have hp'_gt : 1 < p' := by
    dsimp [p']
    rw [one_lt_div (sub_pos.mpr hp)]
    linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt
  have hconj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp [p']; field_simp [sub_ne_zero.mpr hp.ne']; ring⟩
  have h1mp' : 1 - 1 / p' = 1 / p := by
    have h := hconj.inv_add_inv_eq_one
    linarith [one_div p, one_div p']
  let F : (Fin d → ℝ) → ℝ := fun w => f (x + WithLp.toLp 2 w)
  have hF_cont : Continuous F :=
    hf_cont.comp (continuous_const.add
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous)
  have hF_per : ∀ (k : Fin d → ℤ) (w : Fin d → ℝ), F (w + fun i => (k i : ℝ)) = F w := by
    intro k w
    dsimp only [F]
    have hadd : x + WithLp.toLp 2 (w + fun i => (k i : ℝ)) =
        (x + WithLp.toLp 2 w) + WithLp.toLp 2 (fun i => (k i : ℝ)) := by
      ext i; simp [add_assoc]
    rw [hadd, hf_per k _]
  -- Transfer integral from EuclideanSpace to Fin d → ℝ via PiLp.volume_preserving_toLp
  have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hF_bdd : ∃ M : ℝ, ∀ w : Fin d → ℝ, F w ≤ M := by
    obtain ⟨M, hM⟩ := continuous_boundedOn_cell (d := d)
      (hf_cont.comp (continuous_const_add x))
    refine ⟨M, fun w => ?_⟩
    -- Shift w into piCell d using floor/ceil
    let k : Fin d → ℤ := fun i => ⌈w i⌉ - 1
    let z : Fin d → ℝ := fun i => w i - (k i : ℝ)
    have hz_mem : WithLp.toLp 2 z ∈ euclideanCell d := by
      intro i
      simp only [z, k, Set.mem_Ioc]
      push_cast
      have h1 := Int.ceil_lt_add_one (w i)
      have h2 := Int.le_ceil (w i)
      constructor <;> linarith
    have hw_eq : w = z + fun i => (k i : ℝ) := by ext i; simp [z]
    have hFw : F w = F z := by rw [hw_eq, hF_per k z]
    rw [hFw]
    have hle := hM (WithLp.toLp 2 z) hz_mem
    have hnn : 0 ≤ F z := hf_nn _
    dsimp only [F, Function.comp_apply] at hnn hle ⊢
    rw [Real.norm_of_nonneg hnn] at hle
    exact hle
  obtain ⟨M, hM⟩ := hF_bdd
  have hint_lhs : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      f (x + w) * heatKernel d w (ρ ^ 2 / 2)) volume := by
    refine ((integrable_heatKernel (n := d) (by positivity : 0 < ρ ^ 2 / 2)).const_mul M).mono'
      ((hf_cont.comp (continuous_const.add continuous_id)).mul
        (by unfold heatKernel; fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) (heatKernel_nonneg w (by positivity)))]
    exact mul_le_mul_of_nonneg_right (hM (WithLp.ofLp w)) (heatKernel_nonneg w (by positivity))
  -- Work in ℝ≥0∞ via ofReal_integral_eq_lintegral_ofReal
  have hofReal_lhs : ENNReal.ofReal (∫ w : EuclideanSpace ℝ (Fin d),
      f (x + w) * heatKernel d w (ρ ^ 2 / 2)) =
      ∫⁻ w : Fin d → ℝ, ENNReal.ofReal (F w * ∏ i : Fin d, gauss1D ρ (w i)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
      (Eventually.of_forall fun w => mul_nonneg (hf_nn _) (heatKernel_nonneg w (by positivity)))]
    rw [← hmp_toLp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun w => ENNReal.ofReal (f (x + w) * heatKernel d w (ρ ^ 2 / 2)))]
    refine lintegral_congr fun w => ?_
    rw [gauss_prod_eq_heatKernel hρ w]
  -- Partition Fin d → ℝ by translates of piCell d
  let cell (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun i => Set.Ioc ((k i : ℝ)) ((k i : ℝ) + 1))
  have hdisj : Pairwise (Disjoint on cell) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    apply hne
    ext i
    have h1 := hw1 i (mem_univ i)
    have h2 := hw2 i (mem_univ i)
    simp only [Set.mem_Ioc] at h1 h2
    have hlt1 : k₁ i < k₂ i + 1 := by exact_mod_cast (lt_of_lt_of_le h1.1 h2.2)
    have hlt2 : k₂ i < k₁ i + 1 := by exact_mod_cast (lt_of_lt_of_le h2.1 h1.2)
    omega
  have hunion : (⋃ k : Fin d → ℤ, cell k) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i => ⌈w i⌉ - 1, fun i _ => ?_⟩
    simp only [Set.mem_Ioc]
    push_cast
    have h1 := Int.ceil_lt_add_one (w i)
    have h2 := Int.le_ceil (w i)
    constructor <;> linarith
  have hcell_meas : ∀ k : Fin d → ℤ, MeasurableSet (cell k) := fun k =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have htile : (∫⁻ w : Fin d → ℝ, ENNReal.ofReal (F w * ∏ i : Fin d, gauss1D ρ (w i))) =
      ∫⁻ z in Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1),
        ENNReal.ofReal (F z) *
          ∏ i : Fin d, ∑' m : ℤ, ENNReal.ofReal (gauss1D ρ (z i + m)) := by
    rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hcell_meas hdisj]
    have hshift : ∀ k : Fin d → ℤ,
        (∫⁻ w in cell k, ENNReal.ofReal (F w * ∏ i : Fin d, gauss1D ρ (w i))) =
          ∫⁻ z in Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1),
            ENNReal.ofReal (F z) * ∏ i : Fin d, ENNReal.ofReal (gauss1D ρ (z i + k i)) := by
      intro k
      let shift : (Fin d → ℝ) → (Fin d → ℝ) := fun z => z + fun i => (k i : ℝ)
      have hmp : MeasurePreserving shift
          (volume.restrict (Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1)))
          (volume.restrict (cell k)) := by
        have h := MeasureTheory.measurePreserving_add_right (volume : Measure (Fin d → ℝ))
          (fun i => (k i : ℝ))
        have hpre : (fun z : Fin d → ℝ => z + fun i => (k i : ℝ)) ⁻¹' cell k =
            Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1) := by
          ext z
          simp only [Set.mem_preimage, cell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc,
            Pi.add_apply]
          constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]
        rw [← hpre]
        exact h.restrict_preimage (hcell_meas k)
      rw [← hmp.lintegral_comp_emb
        (MeasurableEquiv.addRight (fun i => (k i : ℝ))).measurableEmbedding
        (fun w => ENNReal.ofReal (F w * ∏ i : Fin d, gauss1D ρ (w i)))]
      refine lintegral_congr fun z => ?_
      dsimp only [Function.comp_apply, shift]
      rw [hF_per k z, ENNReal.ofReal_mul (hf_nn _)]
      congr 1
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (gauss1D_pos hρ _).le]
      rfl
    simp_rw [hshift]
    have hmeas_k : ∀ k : Fin d → ℤ,
        AEMeasurable (fun z : Fin d → ℝ =>
          ENNReal.ofReal (F z) * ∏ i : Fin d, ENNReal.ofReal (gauss1D ρ (z i + k i)))
          (volume.restrict (Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1))) := fun k => by
      have hgc : Continuous (gauss1D ρ) := by unfold gauss1D; fun_prop
      exact ((ENNReal.continuous_ofReal.comp hF_cont).measurable.mul
        (Finset.measurable_prod _ fun i _ => ENNReal.continuous_ofReal.measurable.comp
          (hgc.measurable.comp ((measurable_pi_apply i).add measurable_const)))).aemeasurable
    rw [← lintegral_tsum hmeas_k]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.tsum_mul_left, tsum_fin_prod (fun i m => ENNReal.ofReal (gauss1D ρ (z i + m)))]
  -- Bound the periodized product on (0, 1]^d by the 1D upper bound
  let pi01 : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1)
  have hpi01_meas : MeasurableSet pi01 := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  let H1 : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (1 + gauss1D ρ r + gauss1D ρ (r - 1))
  have hH1_meas : Measurable H1 := by
    have hgc : Continuous (gauss1D ρ) := by unfold gauss1D; fun_prop
    exact ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.add hgc).add (hgc.comp (continuous_id.sub continuous_const))).measurable
  have hle_prod : (∫⁻ z in pi01,
        ENNReal.ofReal (F z) * ∏ i : Fin d, ∑' m : ℤ, ENNReal.ofReal (gauss1D ρ (z i + m))) ≤
      ∫⁻ z in pi01, ENNReal.ofReal (F z) * ∏ i : Fin d, H1 (z i) := by
    refine setLIntegral_mono' hpi01_meas fun z hz => ?_
    gcongr with i _
    exact tsum_gauss1D_int_le hρ (hz i (mem_univ i))
  -- Apply Hölder on pi01
  have hF_aem : AEMeasurable (fun z => ENNReal.ofReal (F z)) (volume.restrict pi01) :=
    (ENNReal.continuous_ofReal.comp hF_cont).aemeasurable
  have hH_aem : AEMeasurable (fun z : Fin d → ℝ => ∏ i : Fin d, H1 (z i)) (volume.restrict pi01) :=
    (Finset.measurable_prod _ fun i _ => hH1_meas.comp (measurable_pi_apply i)).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict pi01) hconj hF_aem hH_aem
  -- Factor the product integral of H1^p' over pi01
  have hH_factor : (∫⁻ z in pi01, (∏ i : Fin d, H1 (z i)) ^ p') ^ (1 / p') =
      ((∫⁻ r in Set.Ioc (0 : ℝ) 1, H1 r ^ p') ^ (1 / p')) ^ d := by
    have hpow_prod : ∀ z : Fin d → ℝ, (∏ i : Fin d, H1 (z i)) ^ p' = ∏ i : Fin d, H1 (z i) ^ p' :=
      fun z => ennreal_prod_rpow Finset.univ (fun i => H1 (z i)) hp'_pos.le
    simp_rw [hpow_prod]
    rw [lintegral_pi01_prod (fun r => H1 r ^ p') (hH1_meas.pow_const p'),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm]
  -- Evaluate the F^p factor and shift invariance on the torus
  have hcell_m : MeasurableSet (euclideanCell d) :=
    (MeasurableSet.univ_pi' fun _ : Fin d =>
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hfp_nn : 0 ≤ ∫ z in euclideanCell d, f z ^ p :=
    setIntegral_nonneg hcell_m fun z _ => Real.rpow_nonneg (hf_nn z) p
  have hF_norm : (∫⁻ z in pi01, ENNReal.ofReal (F z) ^ p) ^ (1 / p) =
      ENNReal.ofReal ((∫ z in euclideanCell d, f z ^ p) ^ (1 / p)) := by
    have hshift_cell : (∫ z in euclideanCell d, f (x + z) ^ p) =
        ∫ z in euclideanCell d, f z ^ p := by
      let g : UnitAddTorus (Fin d) → ℝ := fun q => f (torusSection d q) ^ p
      have hg_lift : ∀ z : EuclideanSpace ℝ (Fin d), g (torusQuotient d z) = f z ^ p := fun z => by
        dsimp only [g]
        congr 1
        exact hf_per.eq_of_quotient_eq ((cellEquiv d).symm_apply_apply (torusQuotient d z))
      have h1 : (∫ z in euclideanCell d, f (x + z) ^ p) =
          ∫ q : UnitAddTorus (Fin d), g (torusQuotient d x + q) ∂(torusMeasure d) := by
        rw [integral_lift d (fun q => g (torusQuotient d x + q))]
        refine setIntegral_congr_fun hcell_m fun z _ => ?_
        have hq : torusQuotient d x + torusQuotient d z = torusQuotient d (x + z) := by
          ext i; simp [torusQuotient]
        rw [hq, hg_lift (x + z)]
      have h2 : (∫ z in euclideanCell d, f z ^ p) =
          ∫ q : UnitAddTorus (Fin d), g q ∂(torusMeasure d) := by
        rw [integral_lift d g]
        refine setIntegral_congr_fun hcell_m fun z _ => (hg_lift z).symm
      rw [h1, h2, integral_add_left_eq_self g (torusQuotient d x)]
    have hpi01_eq : pi01 = piCell d := by
      ext z; simp [pi01, piCell]
    have hF_int_p : IntegrableOn (fun z => F z ^ p) pi01 := by
      rw [hpi01_eq]
      exact ((toLp_cell_measurePreserving d).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mpr
        (integrableOn_euclideanCell
          ((hf_cont.comp (continuous_const.add continuous_id)).rpow_const
            fun _ => Or.inr hp_pos.le))
    have hF_eq : (∫ z in pi01, F z ^ p) = ∫ z in euclideanCell d, f z ^ p := by
      rw [← hshift_cell, hpi01_eq]
      exact (toLp_cell_measurePreserving d).integral_comp
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (fun z => f (x + z) ^ p)
    have hlint_F : ∫⁻ z in pi01, ENNReal.ofReal (F z) ^ p =
        ENNReal.ofReal (∫ z in euclideanCell d, f z ^ p) := by
      rw [← hF_eq, ofReal_integral_eq_lintegral_ofReal hF_int_p
        (Eventually.of_forall fun z => Real.rpow_nonneg (hf_nn _) _)]
      refine lintegral_congr fun z => ?_
      exact ENNReal.ofReal_rpow_of_nonneg (hf_nn _) hp_pos.le
    rw [hlint_F, ENNReal.ofReal_rpow_of_nonneg hfp_nn (one_div_nonneg.mpr hp_pos.le)]
  -- Combine all pieces in ℝ≥0∞ and pull back via ENNReal.ofReal_le_ofReal_iff
  have h1d_bd := lintegral_1d_periodized_bound hρ hp'_gt.le
  rw [h1mp'] at h1d_bd
  have hexp_2pi : -(1 : ℝ) / 2 * (1 / p) = -(1 : ℝ) / (2 * p) := by ring
  have hexp_rho : -(1 / p) = -(1 : ℝ) / p := by ring
  rw [hexp_2pi, hexp_rho] at h1d_bd
  have h_nn_rhs : 0 ≤ (1 + 2 * (2 * π) ^ (-(1 : ℝ) / (2 * p)) * ρ ^ (-(1 : ℝ) / p)) ^ d *
      (∫ z in euclideanCell d, f z ^ p) ^ (1 / p) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hfp_nn _)
  have hall : ENNReal.ofReal (∫ w : EuclideanSpace ℝ (Fin d),
      f (x + w) * heatKernel d w (ρ ^ 2 / 2)) ≤
      ENNReal.ofReal ((1 + 2 * (2 * π) ^ (-(1 : ℝ) / (2 * p)) * ρ ^ (-(1 : ℝ) / p)) ^ d *
        (∫ z in euclideanCell d, f z ^ p) ^ (1 / p)) := by
    rw [hofReal_lhs, htile]
    calc (∫⁻ z in pi01, ENNReal.ofReal (F z) *
            ∏ i : Fin d, ∑' m : ℤ, ENNReal.ofReal (gauss1D ρ (z i + m)))
        ≤ ∫⁻ z in pi01, ENNReal.ofReal (F z) * ∏ i : Fin d, H1 (z i) := hle_prod
      _ ≤ (∫⁻ z in pi01, ENNReal.ofReal (F z) ^ p) ^ (1 / p) *
            (∫⁻ z in pi01, (∏ i : Fin d, H1 (z i)) ^ p') ^ (1 / p') := hholder
      _ = ENNReal.ofReal ((∫ z in euclideanCell d, f z ^ p) ^ (1 / p)) *
            ((∫⁻ r in Set.Ioc (0 : ℝ) 1, H1 r ^ p') ^ (1 / p')) ^ d := by
          rw [hF_norm, hH_factor]
      _ ≤ ENNReal.ofReal ((∫ z in euclideanCell d, f z ^ p) ^ (1 / p)) *
            (ENNReal.ofReal (1 + 2 * (2 * π) ^ (-(1 : ℝ) / (2 * p)) * ρ ^ (-(1 : ℝ) / p))) ^ d := by
          gcongr
      _ = ENNReal.ofReal ((1 + 2 * (2 * π) ^ (-(1 : ℝ) / (2 * p)) * ρ ^ (-(1 : ℝ) / p)) ^ d *
            (∫ z in euclideanCell d, f z ^ p) ^ (1 / p)) := by
          rw [← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hfp_nn _), mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff h_nn_rhs).mp hall

end PDEBase.HamiltonJacobi
