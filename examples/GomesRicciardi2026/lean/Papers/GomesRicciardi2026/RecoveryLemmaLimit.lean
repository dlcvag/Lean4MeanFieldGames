/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryLemmaPair

/-!
# The error terms of the recovery lemma tend to zero (packet P7)

Record: `docs/proposals/GR-RECOVERY-2.md`.

* `patch_diff_le`: `ζ |ũ - u_T - λ(T-t)| ≤ (3|λ| + L) ε` on the open cylinder (the paper's
  `eq:stima`, used with `ζ_ε = 0` for `t ≤ T - ε`).
* `omegaBound_le`: `0 ≤ ω(ε) ≤ K ε^{ς - θ(N+1)/r}` for `ε ≤ 1`, `K` independent of `ε`
  (`∫_{(0,T+4ε)×U} (1+|ḡ|)^r ≤ ∫_{(0,T+4)×U} (1+|ḡ|)^r`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T ε : ℝ}

section Limits

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

theorem patch_diff_le (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) (hε : 0 < ε)
    (hεab : ∀ i, ε ≤ b i - a i) {ζ : ℝ → ℝ} (hζ01 : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1)
    (hζ0 : ∀ t, t ≤ T - ε → ζ t = 0) {L : NNReal} (hL : LipschitzOnWith L uT (Icc a b))
    {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    ζ z.1 * |mollU a b T ε lam hε uT d z - (uT z.2 + lam * (T - z.1))| ≤
      (3 * |lam| + L) * ε := by
  have hab := hp.box_nondeg
  have hD : 0 ≤ (3 * |lam| + L) * ε := by positivity
  rcases le_or_gt z.1 (T - ε) with ht | ht
  · rw [hζ0 _ ht]; simpa using hD
  · have hext := (recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam).toExtPair
      hp.q_gt hp.r_gt
    have hball := ball_subset_extension hε hεab hz
    have hK := isKernel_bumpKernel (N := N) ε hε
    have h1 := terminal_average_estimate hab (T := T) (lam := lam) hL hext.integrable_v
      (fun w hw => by simp [foldFun, glueFun, not_lt.2 hw]) hK hball
      (by simp; linarith) (by simpa using AnalysisBase.Domains.boxOpen_subset_Icc a b hz.2)
    have h2 : |mollU a b T ε lam hε uT d z - (uT z.2 + lam * (T - z.1))| ≤
        (3 * |lam| + L) * ε := by simpa [mollU, extV] using h1
    calc ζ z.1 * |mollU a b T ε lam hε uT d z - (uT z.2 + lam * (T - z.1))|
        ≤ 1 * ((3 * |lam| + L) * ε) :=
          mul_le_mul (hζ01 _).2 h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- `ω(ε) ≤ K ε^{ς - θ(N+1)/r}` for `ε ≤ 1`. -/
theorem omegaBound_le (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) {CH θ ς : ℝ} (hCH : 0 ≤ CH)
    (hθ : 0 < θ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ omegaBound a b T ε lam uT d CH θ ς r ∧
    omegaBound a b T ε lam uT d CH θ ς r ≤
      CH * Real.sqrt N ^ ς * AnalysisBase.Lp.bumpConst (volume : Measure (SpaceTime N)) ^ (θ / r) *
        ε ^ (ς - θ * ((N : ℝ) + 1) / r) *
        (∫ w, (1 + vnorm (extG a b T uT d w)) ^ r
          ∂(cylMeasure (expLo a b) (expHi a b) (T + 4))) ^ (θ / r) := by
  have hext1 := (recovery_step_one hp hHe hd (δ := 4) (by norm_num) hlam)
  have hG1 : Integrable (fun w => (1 + vnorm (extG a b T uT d w)) ^ r)
      (cylMeasure (expLo a b) (expHi a b) (T + 4)) :=
    integrable_one_add_vnorm_rpow hp.r_gt.le hext1.grad_mem
  have hΛ : (∫ w, (1 + vnorm (extG a b T uT d w)) ^ r
        ∂(cylMeasure (expLo a b) (expHi a b) (T + 4 * ε))) ≤
      ∫ w, (1 + vnorm (extG a b T uT d w)) ^ r ∂(cylMeasure (expLo a b) (expHi a b) (T + 4)) := by
    refine setIntegral_mono_set hG1
      (Eventually.of_forall fun w =>
        Real.rpow_nonneg (by linarith [vnorm_nonneg (extG a b T uT d w)]) _)
      (Eventually.of_forall ?_)
    intro w hw
    exact ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hw.2⟩
  have hΛ0 : 0 ≤ ∫ w, (1 + vnorm (extG a b T uT d w)) ^ r
        ∂(cylMeasure (expLo a b) (expHi a b) (T + 4 * ε)) :=
    integral_nonneg fun w => Real.rpow_nonneg (by linarith [vnorm_nonneg (extG a b T uT d w)]) _
  have hKc := AnalysisBase.Lp.bumpConst_pos (volume : Measure (SpaceTime N))
  unfold omegaBound
  refine ⟨by positivity, ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΛ0 hΛ
    (div_nonneg hθ.le (by linarith [hp.r_gt]))) (by positivity)


theorem boxOpen_subset_ext (hab : ∀ i, a i < b i) :
    boxOpen a b ⊆ boxOpen (expLo a b) (expHi a b) := by
  intro x hx i _
  have := hx i (mem_univ i)
  constructor
  · change 2 * a i - b i < x i
    linarith [this.1, hab i]
  · change x i < 2 * b i - a i
    linarith [this.2, hab i]

/-- The scales: `ε_n ≤ 1/(n+1)`, `ε_n ≤ min (b-a)`, `ε_n → 0`. -/
theorem exists_scales (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n, ε n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n i, ε n ≤ b i - a i) ∧ Tendsto ε atTop (𝓝 0) := by
  have hab := hp.box_nondeg
  have : Nonempty (Fin N) := ⟨⟨0, hp.dim_pos⟩⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i : Fin N => b i - a i)
  set c : ℝ := min 1 (b i0 - a i0) with hc
  have hcpos : 0 < c := lt_min one_pos (by linarith [hab i0])
  refine ⟨fun n => c / ((n : ℝ) + 1), fun n => by positivity, fun n => ?_, fun n i => ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  · calc c / ((n : ℝ) + 1) ≤ c / 1 := div_le_div_of_nonneg_left hcpos.le one_pos
          (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      _ = c := by simp
      _ ≤ b i0 - a i0 := min_le_right _ _
      _ ≤ b i - a i := hi0 i
  · have := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
    exact this.congr (fun n => by simp [Function.comp, Nat.cast_add])

/-- The `ε`-independent function `F` mollified at scales `ε_n` and shifted by `(2ε_n, 0)` converges
in `L^p(Q_T)` to `F` (the version of `tendsto_moll_restrict` for the bump kernels). -/
theorem tendsto_scaled {p : ENNReal} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {F u : SpaceTime N → ℝ}
    (hF : MemLp F p volume) (hu : ∀ z ∈ cylinder a b T, F z = u z) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1)) (hε0 : Tendsto ε atTop (𝓝 0))
    {w : ℕ → SpaceTime N → ℝ}
    (hw : ∀ n, ∀ z ∈ cylinder a b T, w n z =
      moll (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) (ε n) (hε n)) F
        (z + ((2 * ε n, 0) : SpaceTime N))) :
    Tendsto (fun n => eLpNorm (fun z => w n z - u z) p (cylMeasure a b T)) atTop (𝓝 0) := by
  have hK := fun n => isKernel_bumpKernel (N := N) (ε n) (hε n)
  refine tendsto_moll_restrict hp1 hpt hF (S := cylinder a b T) ?_
    (fun n => (hK n).smooth) (fun n => ((hK n).tsupport_sub.trans
      (Metric.closedBall_subset_closedBall (hε1 n)))) (fun n => (hK n).integral_one)
    (fun n => (hK n).nonneg) (h := fun n => ((2 * ε n, 0) : SpaceTime N)) ?_ (w := w) ?_
  · filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz using hu z hz
  · have hc : Continuous (fun x : ℝ => ((2 * x, (0 : Point N)) : SpaceTime N)) :=
      (continuous_const.mul continuous_id).prodMk continuous_const
    have h2 : Tendsto (fun n => ((2 * ε n, (0 : Point N)) : SpaceTime N)) atTop
        (𝓝 ((2 * 0, (0 : Point N)) : SpaceTime N)) := (hc.tendsto 0).comp hε0
    rw [show ((2 * 0, (0 : Point N)) : SpaceTime N) = 0 by simp [Prod.ext_iff]] at h2
    exact h2
  · intro n
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz using hw n z hz

theorem scale_le_one {n : ℕ} {e : ℝ} (h : e ≤ 1 / ((n : ℝ) + 1)) : e ≤ 1 :=
  h.trans ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))

theorem tendsto_mollU (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1)) (hεab : ∀ n i, ε n ≤ b i - a i)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => mollU a b T (ε n) lam (hε n) uT d z - d.v z) 1
      (cylMeasure a b T)) atTop (𝓝 0) := by
  have hrec := recovery_step_one hp hHe hd (δ := 4) (by norm_num) hlam
  have hF : MemLp ((cylinder (expLo a b) (expHi a b) (T + 4)).indicator (extV a b T lam uT d)) 1
      volume := by
    rw [memLp_indicator_iff_restrict (measurableSet_cylinder _ _ _).nullMeasurableSet,
      memLp_one_iff_integrable]
    exact hrec.integrable_v
  refine tendsto_scaled (le_refl 1) ENNReal.one_ne_top hF ?_ hε hε1 hε0 ?_
  · intro z hz
    have hzD : z ∈ cylinder (expLo a b) (expHi a b) (T + 4) :=
      ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, boxOpen_subset_ext hp.box_nondeg hz.2⟩
    rw [Set.indicator_of_mem hzD]
    exact (hrec.agrees z hz).1
  · intro n z hz
    exact mollU_eq_moll (hε n) (scale_le_one (hε1 n)) (hεab n) hz

theorem tendsto_mollA (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1)) (hεab : ∀ n i, ε n ≤ b i - a i)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => mollA a b T (ε n) (hε n) d z - d.α z)
      (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) atTop (𝓝 0) := by
  have hrec := recovery_step_one hp hHe hd (δ := 4) (by norm_num) hlam
  have hF : MemLp ((cylinder (expLo a b) (expHi a b) (T + 4)).indicator (extA a b T d))
      (ENNReal.ofReal (conjExp q)) volume := by
    rw [memLp_indicator_iff_restrict (measurableSet_cylinder _ _ _).nullMeasurableSet]
    exact hrec.alpha_mem
  refine tendsto_scaled (ENNReal.one_le_ofReal.mpr (one_lt_conjExp hp.q_gt).le)
    ENNReal.ofReal_ne_top hF ?_ hε hε1 hε0 ?_
  · intro z hz
    have hzD : z ∈ cylinder (expLo a b) (expHi a b) (T + 4) :=
      ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, boxOpen_subset_ext hp.box_nondeg hz.2⟩
    rw [Set.indicator_of_mem hzD]
    exact (hrec.agrees z hz).2.1
  · intro n z hz
    exact mollA_eq_moll (hε n) (scale_le_one (hε1 n)) (hεab n) hz

theorem tendsto_mollG (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1)) (hεab : ∀ n i, ε n ≤ b i - a i)
    (hε0 : Tendsto ε atTop (𝓝 0)) (i : Fin N) :
    Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (mollU a b T (ε n) lam (hε n) uT d) z
      (0, Pi.single i 1) - d.g z i) (ENNReal.ofReal r) (cylMeasure a b T)) atTop (𝓝 0) := by
  have hrec := recovery_step_one hp hHe hd (δ := 4) (by norm_num) hlam
  have hF : MemLp ((cylinder (expLo a b) (expHi a b) (T + 4)).indicator
      (fun w => extG a b T uT d w i)) (ENNReal.ofReal r) volume := by
    rw [memLp_indicator_iff_restrict (measurableSet_cylinder _ _ _).nullMeasurableSet]
    exact hrec.grad_mem i
  refine tendsto_scaled (ENNReal.one_le_ofReal.mpr hp.r_gt.le) ENNReal.ofReal_ne_top hF ?_ hε hε1
    hε0 ?_
  · intro z hz
    have hzD : z ∈ cylinder (expLo a b) (expHi a b) (T + 4) :=
      ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, boxOpen_subset_ext hp.box_nondeg hz.2⟩
    rw [Set.indicator_of_mem hzD]
    exact congrFun (hrec.agrees z hz).2.2 i
  · intro n z hz
    exact fderiv_mollU_space hp hHe hd hlam (hε n) (scale_le_one (hε1 n)) (hεab n) hz i

end Limits

end GomesRicciardiChallenge

end
