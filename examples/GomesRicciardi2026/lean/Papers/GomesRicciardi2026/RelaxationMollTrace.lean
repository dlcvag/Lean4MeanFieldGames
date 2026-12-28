/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryLemmaMain
import AnalysisBase.Lp.TranslationContinuity

/-!
# Mollified traces (packet P8, "standard results on convolutions" of paper 1771–1774)

Record: `docs/proposals/GR-RELAXATION.md`.

For `u₀ ∈ L¹(Ω)` let `ū₀(t,y) = u₀(fold y)` on the extended slab `(0,T) × U` (zero elsewhere), the
extension of a function independent of `t`. The mollified initial trace of the recovery
sequence compares with `g_ε(x) = (ρ_ε ⋆ ū₀)(2ε, x)`. This file shows `g_ε → u₀` in `L¹(Ω)` along
the scales of the recovery lemma. The route: `(ρ_ε ⋆ ū₀)(· + (2ε,0)) → ū₀` in `L¹(ℝ × ℝᴺ)`
(continuity of translation, `tendsto_eLpNorm_shifted_mollify`), and for `0 < t < T/2` the value at
`(t,x)` is `g_ε(x)` (translation invariance in time of `ū₀` on the ball of the kernel), so the
`L¹` norm over the slab `(0,T/2) × Ω` is `T/2` times that of `g_ε - u₀`.

* `moll_translate_time`: `(f ⋆ ρ)(z + (t,0)) = (f ⋆ ρ)(z)` if `f(w + (t,0)) = f(w)` on the ball;
* `ae_foldFun_of_ae`: an a.e. statement on `Q_T` holds a.e. on the extended slab after the fold;
* `foldSlab`, `integrable_foldSlab`: the extension `ū₀`;
* `tendsto_slice_mollified`: `∫_Ω |g_{ε_n} - u₀| → 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.Domains (boxFold expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- `(f ⋆ ρ)(z + (t,0)) = (f ⋆ ρ)(z)` when `f` is invariant under the time shift `t` on the ball
of radius `ε` about `z`, which contains the support of `ρ(z - ·)`. -/
theorem moll_translate_time {ρ f : SpaceTime N → ℝ} {ε : ℝ}
    (hρ : tsupport ρ ⊆ Metric.closedBall (0 : SpaceTime N) ε) (z : SpaceTime N) (t : ℝ)
    (h : ∀ w ∈ Metric.closedBall z ε, f (w + (t, 0)) = f w) :
    moll ρ f (z + (t, 0)) = moll ρ f z := by
  rw [moll_apply, moll_apply]
  have := integral_add_right_eq_self (μ := (volume : Measure (SpaceTime N)))
    (fun w => f w * ρ (z + (t, 0) - w)) ((t, 0) : SpaceTime N)
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e : z + (t, 0) - (w + (t, 0)) = z - w := by abel
  simp only [e]
  by_cases hw : ρ (z - w) = 0
  · simp [hw]
  · have hmem : z - w ∈ tsupport ρ := subset_tsupport _ hw
    have hball := hρ hmem
    rw [mem_closedBall_zero_iff] at hball
    have hw' : w ∈ Metric.closedBall z ε := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hball
    rw [h w hw']

/-- An a.e. statement on `Q_T` holds, after composition with `id × fold`, a.e. on the extended
slab `(0,T) × U`. -/
theorem ae_foldFun_of_ae {T' : ℝ} (hab : ∀ i, a i < b i) {P : SpaceTime N → Prop}
    (hP : ∀ᵐ z ∂(cylMeasure a b T'), P z) :
    ∀ᵐ w ∂(cylMeasure (expLo a b) (expHi a b) T'), P (w.1, boxFold a b w.2) := by
  have hab' : a ≤ b := fun i => (hab i).le
  have hmeas : Measurable (Prod.map (id : ℝ → ℝ) (boxFold a b)) :=
    measurable_id.prodMap (AnalysisBase.Domains.measurable_boxFold hab')
  rw [cylMeasure_eq_timeProd] at hP ⊢
  have h := AnalysisBase.Domains.map_prodMap_boxFold hab' (volume.restrict (Ioo 0 T'))
  have h2 : ∀ᵐ y ∂((((volume.restrict (Ioo 0 T')).prod
      (volume.restrict (expandedBox a b))).map (Prod.map (id : ℝ → ℝ) (boxFold a b)))), P y := by
    rw [h]
    exact Measure.ae_smul_measure hP _
  exact ae_of_ae_map hmeas.aemeasurable h2

/-- The extension of a function of `x` only to the slab `(0,T) × U`: `ū₀(t,y) = u₀(fold y)`. -/
def foldSlab (a b : Point N) (T : ℝ) (u : Point N → ℝ) : SpaceTime N → ℝ :=
  (cylinder (expLo a b) (expHi a b) T).indicator (fun w => u (boxFold a b w.2))

theorem integrable_foldSlab (hab : ∀ i, a i < b i) {u : Point N → ℝ}
    (hu : Integrable u (boxMeasure a b)) : Integrable (foldSlab a b T u) volume := by
  have hab' : a ≤ b := fun i => (hab i).le
  unfold foldSlab
  rw [integrable_indicator_iff (measurableSet_cylinder _ _ _)]
  change Integrable (fun w => u (boxFold a b w.2)) (cylMeasure (expLo a b) (expHi a b) T)
  have h1 : MemLp (fun z : SpaceTime N => u z.2) 1
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    memLp_one_iff_integrable.2 (hu.comp_snd _)
  have := AnalysisBase.Domains.memLp_prod_expandedBox_comp_boxFold hab'
    (volume.restrict (Ioo 0 T)) h1
  rw [memLp_one_iff_integrable] at this
  have e : cylMeasure (expLo a b) (expHi a b) T =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict (expandedBox a b)) :=
    cylMeasure_eq_timeProd _ _ _
  rw [e]
  exact this

/-- The coordinates in the ball. -/
theorem abs_le_of_mem_closedBall {ε : ℝ} {z w : SpaceTime N} (hε : 0 ≤ ε)
    (h : w ∈ Metric.closedBall z ε) : |w.1 - z.1| ≤ ε ∧ ∀ i, |w.2 i - z.2 i| ≤ ε := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at h
  refine ⟨by simpa [Real.dist_eq] using h.1, fun i => ?_⟩
  have := (dist_pi_le_iff hε).1 h.2 i
  simpa [Real.dist_eq] using this

/-- A point within `ε ≤ min (b - a)` (coordinatewise) of a point of `Ω` lies in the expanded box. -/
theorem mem_boxOpen_exp {x y : Point N} (hx : x ∈ boxOpen a b) {ε : ℝ}
    (hεab : ∀ i, ε ≤ b i - a i) (hy : ∀ i, |y i - x i| ≤ ε) :
    y ∈ boxOpen (expLo a b) (expHi a b) := by
  intro i _
  have h1 := hx i (mem_univ i)
  have h2 := abs_le.1 (hy i)
  have h3 := hεab i
  constructor
  · change 2 * a i - b i < y i
    linarith [h1.1]
  · change y i < 2 * b i - a i
    linarith [h1.2]

/-- **The slice `(ρ_ε ⋆ ū₀)(2ε,·)` converges to `u₀` in `L¹(Ω)`** along scales `ε_n → 0` with
`ε_n ≤ 1/(n+1)`, `ε_n ≤ b - a`. -/
theorem tendsto_slice_mollified (hab : ∀ i, a i < b i) (hT : 0 < T) {u0 : Point N → ℝ}
    (hu0 : Integrable u0 (boxMeasure a b)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε1 : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1)) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεab : ∀ n i, ε n ≤ b i - a i) :
    Tendsto (fun n => ∫ x, |moll (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N))
      (ε n) (hε n)) (foldSlab a b T u0) (2 * ε n, x) - u0 x| ∂(boxMeasure a b)) atTop
      (𝓝 0) := by
  classical
  set ρ : ℕ → SpaceTime N → ℝ := fun n =>
    AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) (ε n) (hε n) with hρ
  set f := foldSlab a b T u0 with hfdef
  have hf : Integrable f volume := integrable_foldSlab hab hu0
  have hsupp : ∀ n, tsupport (ρ n) ⊆ Metric.closedBall (0 : SpaceTime N) (1 / ((n : ℝ) + 1)) :=
    fun n => (AnalysisBase.Lp.tsupport_bumpKernel _ (ε n) (hε n)).trans
      (Metric.closedBall_subset_closedBall (hε1 n))
  have hh : Tendsto (fun n => ((2 * ε n, 0) : SpaceTime N)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by simpa using hε0.const_mul 2
    exact h2.prodMk_nhds tendsto_const_nhds
  have hconv := AnalysisBase.Lp.tendsto_eLpNorm_shifted_mollify
    (μ := (volume : Measure (SpaceTime N))) (p := 1) le_rfl ENNReal.one_ne_top (ρ := ρ)
    (fun n => AnalysisBase.Lp.bumpKernel_contDiff _ (ε n) (hε n)) hsupp
    (fun n => AnalysisBase.Lp.integral_bumpKernel _ (ε n) (hε n))
    (fun n x => AnalysisBase.Lp.bumpKernel_nonneg _ (ε n) (hε n) x)
    (memLp_one_iff_integrable.2 hf) hh
  set e : ℕ → ENNReal := fun n => eLpNorm (fun z => moll (ρ n) f (z + ((2 * ε n, 0) : SpaceTime N))
    - f z) 1 volume with he
  have hconv' : Tendsto e atTop (𝓝 0) := hconv
  have hev : ∀ᶠ n in atTop, e n < ⊤ ∧ 6 * ε n < T := by
    refine (hconv'.eventually (gt_mem_nhds ENNReal.zero_lt_top)).and ?_
    have := hε0.eventually (gt_mem_nhds (show (0 : ℝ) < T / 6 by positivity))
    filter_upwards [this] with n hn
    linarith
  -- the continuous function `g_n`
  set g : ℕ → Point N → ℝ := fun n x => moll (ρ n) f (2 * ε n, x) with hg
  have hρK : ∀ n, IsKernel (ρ n) (ε n) := fun n => isKernel_bumpKernel (ε n) (hε n)
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable
  have hgc : ∀ n, Continuous (g n) := fun n => by
    have := (moll_contDiff (hρK n).smooth (hρK n).compact hfloc).continuous
    exact this.comp (Continuous.prodMk continuous_const continuous_id)
  have hmain : ∀ n, e n < ⊤ ∧ 6 * ε n < T →
      ∫ x, |g n x - u0 x| ∂(boxMeasure a b) ≤ 2 / T * (e n).toReal := by
    rintro n ⟨hen, hεn⟩
    set S : Set (SpaceTime N) := Ioo 0 (T / 2) ×ˢ boxOpen a b with hS
    have hε' := hε n
    -- on `S`, the integrand is that of `g_n - u₀`
    have hSeq : ∀ z ∈ S, moll (ρ n) f (z + ((2 * ε n, 0) : SpaceTime N)) - f z =
        g n z.2 - u0 z.2 := by
      intro z hz
      have hz2 : z.2 ∈ boxOpen a b := hz.2
      have hz1 : z.1 ∈ Ioo 0 (T / 2) := hz.1
      have e1 : z + ((2 * ε n, 0) : SpaceTime N) = (2 * ε n, z.2) + ((z.1, 0) : SpaceTime N) := by
        refine Prod.ext ?_ ?_ <;> simp [add_comm]
      have e2 : moll (ρ n) f (z + ((2 * ε n, 0) : SpaceTime N)) = g n z.2 := by
        rw [e1]
        refine moll_translate_time (hρK n).tsupport_sub _ _ (fun w hw => ?_)
        obtain ⟨hw1, hw2⟩ := abs_le_of_mem_closedBall hε'.le hw
        have hw1' : |w.1 - 2 * ε n| ≤ ε n := hw1
        have hw2' : ∀ i, |w.2 i - z.2 i| ≤ ε n := hw2
        have h1 := abs_le.1 hw1'
        have hwU := mem_boxOpen_exp hz2 (hεab n) hw2'
        have hc1 : w ∈ cylinder (expLo a b) (expHi a b) T :=
          ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hwU⟩
        have e4 : (w + ((z.1, 0) : SpaceTime N)).1 = w.1 + z.1 := rfl
        have hc2 : w + ((z.1, 0) : SpaceTime N) ∈ cylinder (expLo a b) (expHi a b) T :=
          ⟨⟨by rw [e4]; linarith [h1.1, hz1.1], by rw [e4]; linarith [h1.2, hz1.2]⟩,
            by simpa using hwU⟩
        simp only [hfdef, foldSlab, Set.indicator_of_mem hc1, Set.indicator_of_mem hc2]
        simp
      have e3 : f z = u0 z.2 := by
        have hc : z ∈ cylinder (expLo a b) (expHi a b) T :=
          ⟨⟨hz1.1, by linarith [hz1.2]⟩,
            mem_boxOpen_exp hz2 (ε := 0) (fun i => by linarith [hab i]) (fun i => by simp)⟩
        simp only [hfdef, foldSlab, Set.indicator_of_mem hc]
        rw [AnalysisBase.Domains.boxFold_of_mem_Icc
          (AnalysisBase.Domains.boxOpen_subset_Icc a b hz2)]
      rw [e2, e3]
    have hS_meas : MeasurableSet S := measurableSet_Ioo.prod (measurableSet_boxOpen a b)
    have hφ : AEMeasurable (fun x => ‖g n x - u0 x‖ₑ) (boxMeasure a b) :=
      (((hgc n).aestronglyMeasurable).sub hu0.aestronglyMeasurable).aemeasurable.enorm
    have h1 : ENNReal.ofReal (T / 2) * ∫⁻ x, ‖g n x - u0 x‖ₑ ∂(boxMeasure a b) ≤ e n := by
      have hle : ∫⁻ z in S, ‖moll (ρ n) f (z + ((2 * ε n, 0) : SpaceTime N)) - f z‖ₑ ∂volume
          ≤ e n := by
        have hen_eq : e n = ∫⁻ z, ‖moll (ρ n) f (z + ((2 * ε n, 0) : SpaceTime N)) - f z‖ₑ
            ∂volume := by
          have hGm : AEStronglyMeasurable
              (fun z => moll (ρ n) f (z + ((2 * ε n, 0) : SpaceTime N)) - f z) volume :=
            (((moll_contDiff (hρK n).smooth (hρK n).compact hfloc).continuous.comp
              (continuous_id.add continuous_const)).aestronglyMeasurable).sub
              hf.aestronglyMeasurable
          simp only [he]
          exact eLpNorm_one_eq_lintegral_enorm hGm
        rw [hen_eq]
        exact setLIntegral_le_lintegral _ _
      have hcongr : ∫⁻ z in S, ‖moll (ρ n) f (z + ((2 * ε n, 0) : SpaceTime N)) - f z‖ₑ ∂volume =
          ∫⁻ z in S, ‖g n z.2 - u0 z.2‖ₑ ∂volume :=
        setLIntegral_congr_fun hS_meas (fun z hz => by rw [hSeq z hz])
      have hprod : ∫⁻ z in S, ‖g n z.2 - u0 z.2‖ₑ ∂volume =
          ENNReal.ofReal (T / 2) * ∫⁻ x, ‖g n x - u0 x‖ₑ ∂(boxMeasure a b) := by
        have hφ' : AEMeasurable (fun z : SpaceTime N => ‖g n z.2 - u0 z.2‖ₑ)
            ((volume.restrict (Ioo 0 (T / 2))).prod (boxMeasure a b)) :=
          hφ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hφ']
        dsimp only
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        simp [mul_comm]
      rw [← hprod, ← hcongr]; exact hle
    have hne : e n ≠ ⊤ := hen.ne
    have h2 : (T / 2) * (∫⁻ x, ‖g n x - u0 x‖ₑ ∂(boxMeasure a b)).toReal ≤ (e n).toReal := by
      have := ENNReal.toReal_mono hne h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    have h3 : ∫ x, |g n x - u0 x| ∂(boxMeasure a b) =
        (∫⁻ x, ‖g n x - u0 x‖ₑ ∂(boxMeasure a b)).toReal := by
      have := integral_norm_eq_lintegral_enorm
        ((hgc n).aestronglyMeasurable.sub hu0.aestronglyMeasurable)
      simpa [Real.norm_eq_abs] using this
    rw [h3]
    have hT2 : 0 < T / 2 := by positivity
    calc (∫⁻ x, ‖g n x - u0 x‖ₑ ∂(boxMeasure a b)).toReal
        = (2 / T) * ((T / 2) * (∫⁻ x, ‖g n x - u0 x‖ₑ ∂(boxMeasure a b)).toReal) := by
          field_simp
      _ ≤ 2 / T * (e n).toReal := by gcongr
  have hlim : Tendsto (fun n => 2 / T * (e n).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv'
    rw [ENNReal.toReal_zero] at this
    have h2 := this.const_mul (2 / T)
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => abs_nonneg _) ?_
    hlim
  filter_upwards [hev] with n hn using hmain n hn

end GomesRicciardiChallenge
end
