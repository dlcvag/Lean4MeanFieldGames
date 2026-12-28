/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceAdmissible
import Papers.GomesRicciardi2026.RelaxationInitial

/-!
# The initial term of the relaxed functional along the minimizing sequence (P9, paper 1963–1976)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition. The
hypothesis `BoundaryHolder` (proved by `boundaryHolder`) is used here and only here (besides
`thm_duality`).

`initial_limsup`: for `δ > 0`, eventually `∫ v_k(0) m₀ ≤ ∫ v̄(0) m₀ + δ`
(`limsup ∫ v_k(0) m₀ ≤ ∫ v̄(0) m₀`, i.e. `liminf (-∫ v_k(0) m₀) ≥ -∫ v̄(0) m₀`, (`limsup`, 1976)).

**Which instance of the Hölder estimate.** The `s = 0` instance, `BoundaryHolder`, applied to the
smooth pairs `(v_k, α_k)` (admissible: `relaxedDataSrc_admissible`), with `u0 = v_k(0,·)` and the
bound `‖α_k‖_{L^{q'}} ≤ K₁` of `smooth_bounds`: for almost every `(s,y)`,
`v_k(0,y) ≤ v_k(s,y) + C s^κ (K₁ + 1)`. The direction needed is the one of the paper (1963–1972):
the value at `0` is bounded above by the values at later times. The proof is the paper's: multiply
by `m₀(y) 1_{s ≤ ε}` and integrate (the average over `(0,ε)`), use the `L¹` convergence of `v_k`,
and `HasBoxBV.tendsto_L1_initial` for the BV limit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.BoundedVariation

namespace GomesRicciardiChallenge

section Initial

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- The integral of a function of space against the slab `{s ≤ ε}` of the cylinder. -/
theorem integral_slab_mul {ε : ℝ} (hε0 : 0 < ε) (hεT : ε < T) (g : Point (n + 1) → ℝ) :
    ∫ z, (Iic ε).indicator (fun _ => (1 : ℝ)) z.1 * g z.2 ∂(cylMeasure a b T) =
      ε * ∫ y, g y ∂(boxMeasure a b) := by
  have hcm : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  rw [hcm, integral_prod_mul]
  congr 1
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have : Iic ε ∩ Ioo 0 T = Ioc 0 ε := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_one]
  simp [hε0.le]

/-- The slab integral of a function of `(t,x)` is an iterated integral over `(0,ε]`. -/
theorem integral_slab_fubini {ε : ℝ} (hε0 : 0 < ε) (hεT : ε < T) {Φ : SpaceTime (n + 1) → ℝ}
    (hΦ : Integrable Φ (cylMeasure a b T)) :
    ∫ z, (Iic ε).indicator (fun _ => (1 : ℝ)) z.1 * Φ z ∂(cylMeasure a b T) =
      ∫ t in Ioc 0 ε, ∫ x, Φ (t, x) ∂(boxMeasure a b) := by
  have hcm : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  have hbd : ∀ᵐ z ∂(cylMeasure a b T), ‖(Iic ε).indicator (fun _ => (1 : ℝ)) z.1‖ ≤ 1 :=
    Eventually.of_forall fun z => by
      by_cases hs : z.1 ∈ Iic ε <;> simp [hs]
  have hI : Integrable (fun z : SpaceTime (n + 1) =>
      (Iic ε).indicator (fun _ => (1 : ℝ)) z.1 * Φ z) (cylMeasure a b T) := by
    have := hΦ.bdd_mul (c := 1) ((measurable_const.indicator measurableSet_Iic).comp
      measurable_fst).aestronglyMeasurable hbd
    simpa [mul_comm] using this
  rw [hcm] at hI ⊢
  rw [integral_prod _ hI]
  have hin : ∀ s, ∫ y, (Iic ε).indicator (fun _ => (1 : ℝ)) (s, y).1 * Φ (s, y) ∂(boxMeasure a b) =
      (Iic ε).indicator (fun s => ∫ y, Φ (s, y) ∂(boxMeasure a b)) s := fun s => by
    by_cases hs : s ∈ Iic ε
    · simp [hs]
    · simp [hs]
  simp only [hin]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have : Iic ε ∩ Ioo 0 T = Ioc 0 ε := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this]

/-- **The initial term** (E13): see the file header. -/
theorem initial_limsup (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hBH : BoundaryHolder a b T H uT q r)
    {w : ℕ → C1Cyl a b T} (hw : ∀ m, w m ∈ termSet a b T uT) {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hS : ∀ m, (eLpNorm (clipSrc f H (w m)) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T)).toReal ≤ K1)
    {vb : SpaceTime (n + 1) → ℝ} {g : SpaceTime (n + 1) → Point (n + 1)}
    {τ : SignedMeasure (SpaceTime (n + 1))} {v0 vEnd : Point (n + 1) → ℝ}
    {vLat : SpaceTime (n + 1) → ℝ} (hbv : HasBoxBV a b T vb g τ v0 vEnd vLat)
    (hL1 : Tendsto (fun m => ∫ z, |(w m).val z - vb z| ∂(cylMeasure a b T)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∫ x, (w m).val (0, x) * m0 x ∂(boxMeasure a b) ≤
      (∫ x, v0 x * m0 x ∂(boxMeasure a b)) + δ := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hCd := hpos.C_pos
  obtain ⟨Cb, κ, hκ, hBHd⟩ := hBH
  set ν := boxMeasure a b with hν
  set μ := cylMeasure a b T with hμ
  have hcm : μ = (volume.restrict (Ioo 0 T)).prod ν :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  -- the data `m₀`
  have hm0m : AEStronglyMeasurable m0 ν :=
    hp.m0_continuous.aestronglyMeasurable (measurableSet_boxOpen a b)
  have hm0b : ∀ᵐ x ∂ν, 0 ≤ m0 x ∧ m0 x ≤ Cd := by
    filter_upwards [ae_boxOpen a b] with x hx
    obtain ⟨h1, h2⟩ := hpos.m0_bounds x hx
    exact ⟨le_trans (by positivity) h1, h2⟩
  have hm0n : ∀ᵐ x ∂ν, ‖m0 x‖ ≤ Cd := by
    filter_upwards [hm0b] with x hx
    rw [Real.norm_of_nonneg hx.1]; exact hx.2
  have hm0int : Integrable m0 ν := Integrable.of_bound hm0m Cd hm0n
  set Mm : ℝ := ∫ y, m0 y ∂ν with hMm
  have hMm0 : 0 ≤ Mm := integral_nonneg_of_ae (hm0b.mono fun x hx => hx.1)
  -- the weight `χ`
  set fε : ℝ → ℝ → ℝ := fun ε s => (Iic ε).indicator (fun _ => (1 : ℝ)) s with hfε
  have hfε01 : ∀ ε s, 0 ≤ fε ε s ∧ fε ε s ≤ 1 := fun ε s => by
    by_cases hs : s ∈ Iic ε <;> simp [hfε, hs]
  have hfεm : ∀ ε, Measurable (fε ε) := fun ε =>
    (measurable_const.indicator measurableSet_Iic)
  have hm0z : AEStronglyMeasurable (fun z : SpaceTime (n + 1) => m0 z.2) μ := by
    rw [hcm]
    exact hm0m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hχm : ∀ ε, AEStronglyMeasurable (fun z : SpaceTime (n + 1) => fε ε z.1 * m0 z.2) μ :=
    fun ε => ((hfεm ε).comp measurable_fst).aestronglyMeasurable.mul hm0z
  have hm0zb : ∀ᵐ z ∂μ, 0 ≤ m0 z.2 ∧ m0 z.2 ≤ Cd := by
    rw [hcm]
    exact (Measure.quasiMeasurePreserving_snd).ae hm0b
  have hχb : ∀ ε, ∀ᵐ z ∂μ, 0 ≤ fε ε z.1 * m0 z.2 ∧ fε ε z.1 * m0 z.2 ≤ Cd := fun ε => by
    filter_upwards [hm0zb] with z hz
    refine ⟨mul_nonneg (hfε01 ε _).1 hz.1, ?_⟩
    calc fε ε z.1 * m0 z.2 ≤ 1 * Cd :=
          mul_le_mul (hfε01 ε _).2 hz.2 hz.1 zero_le_one
      _ = Cd := one_mul _
  have hχn : ∀ ε, ∀ᵐ z ∂μ, ‖fε ε z.1 * m0 z.2‖ ≤ Cd := fun ε => by
    filter_upwards [hχb ε] with z hz
    rw [Real.norm_of_nonneg hz.1]; exact hz.2
  -- the `L¹` quantities
  have hu : Integrable vb μ := hbv.integrable_u
  have hu0 : Integrable (fun z : SpaceTime (n + 1) => v0 z.2) μ := by
    have h1 := (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 T))).mul_prod
      hbv.integrable_u0
    have h2 : Integrable (fun z : ℝ × (Fin (n + 1) → ℝ) => v0 z.2)
        ((volume.restrict (Ioo 0 T)).prod (AnalysisBase.Domains.boxMeasure a b)) := by
      simpa using h1
    rw [hcm]; exact h2
  have hΦ : Integrable (fun z : SpaceTime (n + 1) => |vb z - v0 z.2|) μ := (hu.sub hu0).abs
  -- choice of `ε`
  have hE := hbv.tendsto_L1_initial hT
  have hK := (((Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  rw [Real.zero_rpow hκ.ne'] at hK
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < T ∧
      Cd * (ε⁻¹ * ∫ t in Ioc 0 ε, ∫ x, |vb (t, x) - v0 x| ∂ν) < δ / 4 ∧
      |Cb| * ε ^ κ * (K1 + 1) * Mm < δ / 4 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Cd * (ε⁻¹ * ∫ t in Ioc 0 ε, ∫ x, |vb (t, x) - v0 x| ∂ν) <
        δ / 4 := by
      have := hE.const_mul Cd
      rw [mul_zero] at this
      exact (tendsto_order.1 this).2 _ (by linarith)
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |Cb| * ε ^ κ * (K1 + 1) * Mm < δ / 4 := by
      have := ((hK.const_mul |Cb|).mul_const (K1 + 1)).mul_const Mm
      simp only [mul_zero, zero_mul] at this
      exact (tendsto_order.1 this).2 _ (by linarith)
    have hIoo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 T := Ioo_mem_nhdsGT hT
    exact (hIoo.and (h1.and h2)).mono fun ε h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  obtain ⟨ε, hε0, hεT, hE1, hK2⟩ := hε.exists
  -- the `L¹` convergence
  have hL1' : ∀ᶠ m in atTop, Cd * (ε⁻¹ * ∫ z, |(w m).val z - vb z| ∂μ) < δ / 4 := by
    have := hL1.const_mul (Cd * ε⁻¹)
    rw [mul_zero] at this
    filter_upwards [(tendsto_order.1 this).2 (δ / 4) (by linarith)] with m hm
    rw [← mul_assoc]; exact hm
  filter_upwards [hL1'] with m hm
  -- the Hölder estimate for the smooth pair
  have hadm := relaxedDataSrc_admissible hp (w m) (hw m) (clipSrc_memLp hp (w m))
    (Eventually.of_forall fun z => le_clipSrc (w m) z)
  have hHold := hBHd _ hadm
  set Kb : ℝ := |Cb| * ε ^ κ * (K1 + 1) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  set wm := (w m).val with hwm
  have hwu : Integrable wm μ := hadm.bv.integrable_u
  -- pointwise inequality
  have hpt : ∀ᵐ z ∂μ, wm (0, z.2) * (fε ε z.1 * m0 z.2) ≤
      wm z * (fε ε z.1 * m0 z.2) + Kb * (fε ε z.1 * m0 z.2) := by
    filter_upwards [hHold, ae_restrict_mem (measurableSet_cylinder a b T), hχb ε] with z hz hzc hχ
    by_cases hs : z.1 ≤ ε
    · have hpow : z.1 ^ κ ≤ ε ^ κ := Real.rpow_le_rpow hzc.1.1.le hs hκ.le
      have hpow0 : 0 ≤ z.1 ^ κ := Real.rpow_nonneg hzc.1.1.le _
      have hM : (eLpNorm (clipSrc f H (w m)) (ENNReal.ofReal (conjExp q)) μ).toReal + 1 ≤
          K1 + 1 := by linarith [hS m]
      have hM0 : 0 ≤ (eLpNorm (clipSrc f H (w m)) (ENNReal.ofReal (conjExp q)) μ).toReal + 1 := by
        have := ENNReal.toReal_nonneg (a := eLpNorm (clipSrc f H (w m))
          (ENNReal.ofReal (conjExp q)) μ); linarith
      have hCb : Cb * z.1 ^ κ * ((eLpNorm (clipSrc f H (w m)) (ENNReal.ofReal (conjExp q))
          μ).toReal + 1) ≤ Kb := by
        calc _ ≤ |Cb| * z.1 ^ κ * ((eLpNorm (clipSrc f H (w m)) (ENNReal.ofReal (conjExp q))
              μ).toReal + 1) := by gcongr; exact le_abs_self _
          _ ≤ |Cb| * ε ^ κ * (K1 + 1) := by gcongr
      have h1 : wm (0, z.2) ≤ wm z + Kb := by
        have : wm (0, z.2) ≤ wm z + Cb * z.1 ^ κ * ((eLpNorm (clipSrc f H (w m))
            (ENNReal.ofReal (conjExp q)) μ).toReal + 1) := hz
        linarith
      nlinarith [hχ.1]
    · have : fε ε z.1 = 0 := by simp [hfε, hs]
      simp [this]
  -- integrability
  have hI1 : Integrable (fun z => wm z * (fε ε z.1 * m0 z.2)) μ :=
    hwu.mul_bdd (hχm ε) (hχn ε)
  have hI3 : Integrable (fun z => Kb * (fε ε z.1 * m0 z.2)) μ :=
    (Integrable.of_bound (hχm ε) Cd (hχn ε)).const_mul Kb
  have hbd0 : ∀ y ∈ boxOpen a b, |wm (0, y)| ≤ ‖w m‖ := fun y hy => by
    have := (w m).abs_val_le (z := (0, y)) ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hy⟩
    exact this
  have hmeas0 : AEStronglyMeasurable (fun z : SpaceTime (n + 1) => wm (0, z.2)) μ :=
    ((w m).measurable_val.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable
  have hI2 : Integrable (fun z => wm (0, z.2) * (fε ε z.1 * m0 z.2)) μ := by
    refine Integrable.bdd_mul (c := ‖w m‖) (Integrable.of_bound (hχm ε) Cd (hχn ε)) hmeas0 ?_
    rw [hcm]
    have hz : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod ν), z.2 ∈ boxOpen a b :=
      (Measure.quasiMeasurePreserving_snd).ae (ae_boxOpen a b)
    filter_upwards [hz] with z hz
    rw [Real.norm_eq_abs]; exact hbd0 _ hz
  have hI13 : Integrable (fun z => wm z * (fε ε z.1 * m0 z.2) + Kb * (fε ε z.1 * m0 z.2)) μ :=
    hI1.add hI3
  have h1 := integral_mono_ae hI2 hI13 hpt
  rw [integral_add hI1 hI3] at h1
  -- the left side
  have hL : ∫ z, wm (0, z.2) * (fε ε z.1 * m0 z.2) ∂μ =
      ε * ∫ x, wm (0, x) * m0 x ∂ν := by
    rw [← integral_slab_mul (a := a) (b := b) (T := T) hε0 hεT (fun x => wm (0, x) * m0 x)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hfε]; ring
  have hR3 : ∫ z, Kb * (fε ε z.1 * m0 z.2) ∂μ = Kb * (ε * Mm) := by
    rw [integral_const_mul, ← integral_slab_mul (a := a) (b := b) (T := T) hε0 hεT m0]
  -- comparison with the limit `v̄`
  have hA : ∫ z, wm z * (fε ε z.1 * m0 z.2) ∂μ ≤
      (∫ z, vb z * (fε ε z.1 * m0 z.2) ∂μ) + Cd * ∫ z, |wm z - vb z| ∂μ := by
    have hbi : Integrable (fun z => vb z * (fε ε z.1 * m0 z.2)) μ := hu.mul_bdd (hχm ε) (hχn ε)
    have hdiff : ∫ z, wm z * (fε ε z.1 * m0 z.2) ∂μ - ∫ z, vb z * (fε ε z.1 * m0 z.2) ∂μ ≤
        Cd * ∫ z, |wm z - vb z| ∂μ := by
      rw [← integral_sub hI1 hbi, ← integral_const_mul]
      refine integral_mono_ae (hI1.sub hbi) ((hwu.sub hu).abs.const_mul Cd) ?_
      filter_upwards [hχb ε] with z hz
      have e1 : (wm z - vb z) * (fε ε z.1 * m0 z.2) ≤ |wm z - vb z| * (fε ε z.1 * m0 z.2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hz.1
      have e2 : |wm z - vb z| * (fε ε z.1 * m0 z.2) ≤ |wm z - vb z| * Cd :=
        mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)
      change wm z * (fε ε z.1 * m0 z.2) - vb z * (fε ε z.1 * m0 z.2) ≤ Cd * |wm z - vb z|
      nlinarith
    linarith
  -- the average of `v̄` against `m₀`
  have hB : ∫ z, vb z * (fε ε z.1 * m0 z.2) ∂μ ≤
      ε * (∫ x, v0 x * m0 x ∂ν) + Cd * ∫ t in Ioc 0 ε, ∫ x, |vb (t, x) - v0 x| ∂ν := by
    have e1 : ε * (∫ x, v0 x * m0 x ∂ν) = ∫ z, v0 z.2 * (fε ε z.1 * m0 z.2) ∂μ := by
      rw [← integral_slab_mul (a := a) (b := b) (T := T) hε0 hεT (fun x => v0 x * m0 x)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hfε]; ring
    have hbi : Integrable (fun z => vb z * (fε ε z.1 * m0 z.2)) μ := hu.mul_bdd (hχm ε) (hχn ε)
    have hvi : Integrable (fun z : SpaceTime (n + 1) => v0 z.2 * (fε ε z.1 * m0 z.2)) μ :=
      hu0.mul_bdd (hχm ε) (hχn ε)
    have e2 : Cd * ∫ t in Ioc 0 ε, ∫ x, |vb (t, x) - v0 x| ∂ν =
        ∫ z, Cd * (fε ε z.1 * |vb z - v0 z.2|) ∂μ := by
      rw [integral_const_mul]
      congr 1
      exact (integral_slab_fubini (a := a) (b := b) (T := T) hε0 hεT hΦ).symm
    have hΨ : Integrable (fun z : SpaceTime (n + 1) => fε ε z.1 * |vb z - v0 z.2|) μ := by
      have := hΦ.bdd_mul (c := 1) ((hfεm ε).comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          have h := hfε01 ε z.1
          change ‖fε ε z.1‖ ≤ 1
          rw [Real.norm_of_nonneg h.1]; exact h.2)
      simpa [mul_comm] using this
    have hle : ∫ z, vb z * (fε ε z.1 * m0 z.2) ∂μ - ∫ z, v0 z.2 * (fε ε z.1 * m0 z.2) ∂μ ≤
        ∫ z, Cd * (fε ε z.1 * |vb z - v0 z.2|) ∂μ := by
      rw [← integral_sub hbi hvi]
      refine integral_mono_ae (hbi.sub hvi) (hΨ.const_mul Cd) ?_
      filter_upwards [hm0zb] with z hz
      have hf := hfε01 ε z.1
      have e1 : fε ε z.1 * m0 z.2 ≤ fε ε z.1 * Cd := mul_le_mul_of_nonneg_left hz.2 hf.1
      have e2 : (vb z - v0 z.2) * (fε ε z.1 * m0 z.2) ≤
          |vb z - v0 z.2| * (fε ε z.1 * m0 z.2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hf.1 hz.1)
      have e3 : |vb z - v0 z.2| * (fε ε z.1 * m0 z.2) ≤ |vb z - v0 z.2| * (fε ε z.1 * Cd) :=
        mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
      change vb z * (fε ε z.1 * m0 z.2) - v0 z.2 * (fε ε z.1 * m0 z.2) ≤
        Cd * (fε ε z.1 * |vb z - v0 z.2|)
      nlinarith
    linarith
  -- conclusion
  have hD : Cd * ∫ z, |wm z - vb z| ∂μ = ε * (Cd * (ε⁻¹ * ∫ z, |wm z - vb z| ∂μ)) := by
    field_simp
  have hEE : Cd * ∫ t in Ioc 0 ε, ∫ x, |vb (t, x) - v0 x| ∂ν =
      ε * (Cd * (ε⁻¹ * ∫ t in Ioc 0 ε, ∫ x, |vb (t, x) - v0 x| ∂ν)) := by
    field_simp
  have hKM : Kb * (ε * Mm) = ε * (|Cb| * ε ^ κ * (K1 + 1) * Mm) := by
    simp only [hKb]; ring
  have t1 := mul_lt_mul_of_pos_left hm hε0
  have t2 := mul_lt_mul_of_pos_left hE1 hε0
  have t3 := mul_lt_mul_of_pos_left hK2 hε0
  have hfinal : ε * ∫ x, wm (0, x) * m0 x ∂ν ≤ ε * ((∫ x, v0 x * m0 x ∂ν) + δ) := by
    rw [hL, hR3] at h1
    nlinarith
  exact le_of_mul_le_mul_left hfinal hε0

end Initial

end GomesRicciardiChallenge
end
