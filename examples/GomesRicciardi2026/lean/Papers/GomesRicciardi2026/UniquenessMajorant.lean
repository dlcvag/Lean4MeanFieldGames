/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.UniquenessMajorantSeq
import Papers.GomesRicciardi2026.UniquenessOrdered
import Papers.GomesRicciardi2026.LocalEnergyLateral
import AnalysisBase.BoundedVariation.BoxBVTransferMax
import AnalysisBase.BoundedVariation.BoxBVUnique

/-!
# The maximum of two subsolutions, as the paper prints it (packet P16, `uniq_var3`, 2310-2328)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`.

`exists_max_datum_paper`: two admissible data `d₁`, `d₂` with the same source `α` (a.e.) have a
datum `dz` with `dz.v = max (d₁.v, d₂.v)`, source `α`, initial trace the maximum of the initial
traces and `dz ∈ 𝒦`. As in the paper:

* `(z, α, ∇z) ∈ BV × L^{q'} × L^r` ("the regularity of `u` and `v` implies", 2308): the library's BV
  calculus for the maximum (`HasBoxBV.exists_max`: structure, gradient `boxMaxGrad`, traces). It is
  used **only for the membership in the class, not for the inequality**;
* the inequality `eq:distribution` for `z` (2314-2328): two recovery sequences (`recovery_lemma`) of
  `d₁` and `d₂` (`lem:regularization`), with the common source majorant
  `S_k = max(S¹_k, S²_k)`; the maximum `z_k = u_k ∨ v_k` of the smooth subsolutions satisfies
  `-z_k,t + H(x,∇z_k) ≤ S_k` and (integration by parts in time, `max_time_ibp`)
  `∫∫ z_k φ_t + H(∇z_k) φ ≤ ∫∫ S_k φ + ∫ u_T φ(T)`; the limit is taken for `z_k φ_t` and `S_k φ` by
  `L¹` convergence, and for `H(∇z_k) φ` by Fatou's lemma (`H ≥ -C`, `H(x,·)` continuous, almost
  everywhere convergence of the selected gradients: `∇u = ∇v` almost everywhere on `{u = v}`).

The tacit points of the paper that this uses are listed in the proposal.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open AnalysisBase.BoundedVariation
open scoped ENNReal ContDiff

namespace GomesRicciardiChallenge

section MajorantMain

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- **The inequality `eq:distribution` for the maximum of two admissible data** (2314-2328): see
the file header. The gradient of the maximum is `gz`, the selected gradient; `htie` says that
`∇u = ∇v` almost everywhere on `{u = v}`. -/
theorem hj_of_two_recoveries (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
    {d₁ d₂ : RelaxedData (n + 1)} (hd₁ : d₁.IsAdmissible a b T H uT q r)
    (hd₂ : d₂.IsAdmissible a b T H uT q r) (hα : d₁.α =ᵐ[cylMeasure a b T] d₂.α)
    (htie : ∀ᵐ z ∂(cylMeasure a b T), d₁.v z = d₂.v z → d₁.g z = d₂.g z)
    {gz : SpaceTime (n + 1) → Point (n + 1)}
    (hgz : ∀ z, gz z = if d₂.v z < d₁.v z then d₁.g z else d₂.g z)
    (hgzm : ∀ i, MemLp (fun z => gz z i) (ENNReal.ofReal r) (cylMeasure a b T))
    (φ : TestTimeC1 (n + 1)) (hφ0 : ∀ z, 0 ≤ φ.toFun z) :
    (∫ z, (max (d₁.v z) (d₂.v z) * φ.dt z + H z.2 (gz z) * φ.toFun z) ∂(cylMeasure a b T)) ≤
      (∫ z, d₁.α z * φ.toFun z ∂(cylMeasure a b T)) +
        ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hq := hp.q_gt
  have hr1 : 1 ≤ r := hp.r_gt.le
  have hr0 : 0 < r := by linarith
  have hC := hp.C_pos
  set μ := cylMeasure a b T with hμ
  have hμfin : IsFiniteMeasure μ := by
    rw [hμ, cylMeasure_eq_volume_prod]; infer_instance
  have hq1 : 1 ≤ ENNReal.ofReal (conjExp q) := ENNReal.one_le_ofReal.2 (one_lt_conjExp hq).le
  have hr1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr1
  -- the two recovery sequences
  obtain ⟨ua, Sa, huaT, hSaS, hSaI, hua1, hSa1, huar⟩ := recovery_lemma hp hHe hHold hd₁
  obtain ⟨vb, Sb, hvbT, hSbS, hSbI, hvb1, hSb1, hvbr⟩ := recovery_lemma hp hHe hHold hd₂
  -- a common almost everywhere convergent subsequence
  let F : (Option (Fin (n + 1)) ⊕ Option (Fin (n + 1))) → ℕ → SpaceTime (n + 1) → ℝ :=
    Sum.elim
      (fun o k z => Option.elim o ((ua k).val z - d₁.v z) (fun i => (ua k).grad z i - d₁.g z i))
      (fun o k z => Option.elim o ((vb k).val z - d₂.v z) (fun i => (vb k).grad z i - d₂.g z i))
  have hFm : ∀ j k, AEStronglyMeasurable (F j k) μ := by
    rintro (o | o) k
    · cases o
      · exact ((ua k).measurable_val.aestronglyMeasurable).sub
          hd₁.bv.integrable_u.aestronglyMeasurable
      · exact ((ua k).aestronglyMeasurable_der_apply (0, Pi.single _ 1)).sub
          (hd₁.bv.integrable_g _).aestronglyMeasurable
    · cases o
      · exact ((vb k).measurable_val.aestronglyMeasurable).sub
          hd₂.bv.integrable_u.aestronglyMeasurable
      · exact ((vb k).aestronglyMeasurable_der_apply (0, Pi.single _ 1)).sub
          (hd₂.bv.integrable_g _).aestronglyMeasurable
  have hFt : ∀ j, Tendsto (fun k => eLpNorm (F j k) 1 μ) atTop (𝓝 0) := by
    rintro (o | o)
    · cases o
      · exact hua1
      · rename_i i
        exact tendsto_eLpNorm_one_of_eLpNorm hr1' (fun k => hFm (Sum.inl (some i)) k)
          (huar i)
    · cases o
      · exact hvb1
      · rename_i i
        exact tendsto_eLpNorm_one_of_eLpNorm hr1' (fun k => hFm (Sum.inr (some i)) k)
          (hvbr i)
  obtain ⟨σ, hσ, hae⟩ := exists_subseq_ae_of_family F hFm hFt
  have hlim := hσ.tendsto_atTop
  -- the selected gradients converge almost everywhere
  have hG : ∀ᵐ z ∂μ, Tendsto (fun k => selGrad (ua (σ k)) (vb (σ k)) z) atTop (𝓝 (gz z)) := by
    filter_upwards [hae, htie] with z hz ht
    have ha : Tendsto (fun k => (ua (σ k)).val z) atTop (𝓝 (d₁.v z)) :=
      tendsto_sub_nhds_zero_iff.1 (hz (Sum.inl none))
    have hb' : Tendsto (fun k => (vb (σ k)).val z) atTop (𝓝 (d₂.v z)) :=
      tendsto_sub_nhds_zero_iff.1 (hz (Sum.inr none))
    have hga : ∀ i, Tendsto (fun k => (ua (σ k)).grad z i) atTop (𝓝 (d₁.g z i)) := fun i =>
      tendsto_sub_nhds_zero_iff.1 (hz (Sum.inl (some i)))
    have hgb : ∀ i, Tendsto (fun k => (vb (σ k)).grad z i) atTop (𝓝 (d₂.g z i)) := fun i =>
      tendsto_sub_nhds_zero_iff.1 (hz (Sum.inr (some i)))
    refine tendsto_pi_nhds.2 fun i => ?_
    rcases lt_trichotomy (d₂.v z) (d₁.v z) with h | h | h
    · have hev : ∀ᶠ k in atTop, (vb (σ k)).val z < (ua (σ k)).val z := hb'.eventually_lt ha h
      have hgi : gz z i = d₁.g z i := by simp [hgz, h]
      rw [hgi]
      refine (hga i).congr' ?_
      filter_upwards [hev] with k hk
      simp [selGrad, hk]
    · have hg12 : d₁.g z = d₂.g z := ht h.symm
      have hgi : gz z i = d₁.g z i := by
        rw [hgz]; simp only [h, lt_irrefl, ite_false]; rw [hg12]
      rw [hgi]
      have hgb' : Tendsto (fun k => (vb (σ k)).grad z i) atTop (𝓝 (d₁.g z i)) := by
        rw [hg12]; exact hgb i
      have hmx := (hga i).max hgb'
      have hmn := (hga i).min hgb'
      simp only [max_self] at hmx
      simp only [min_self] at hmn
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmn hmx
        (fun k => ?_) (fun k => ?_) <;> by_cases hk : (vb (σ k)).val z < (ua (σ k)).val z <;>
        simp [selGrad, hk]
    · have hev : ∀ᶠ k in atTop, (ua (σ k)).val z < (vb (σ k)).val z := ha.eventually_lt hb' h
      have hgi : gz z i = d₂.g z i := by simp [hgz, not_lt.2 h.le]
      rw [hgi]
      refine (hgb i).congr' ?_
      filter_upwards [hev] with k hk
      simp [selGrad, not_lt.2 hk.le]
  -- continuity of `H(x,·)`, and almost everywhere convergence of `H(x, selGrad)`
  have hHc : ∀ x ∈ boxOpen a b, Continuous (H x) := fun x hx => by
    have hcomp : ContinuousOn (fun p : Point (n + 1) => (x, p)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    have := hp.H_continuous.comp hcomp (fun p _ => ⟨hx, mem_univ p⟩)
    exact continuousOn_univ.1 this
  have hHtend : ∀ᵐ z ∂μ, Tendsto (fun k => H z.2 (selGrad (ua (σ k)) (vb (σ k)) z)) atTop
      (𝓝 (H z.2 (gz z))) := by
    filter_upwards [hG, ae_cylMeasure_mem_box a b T] with z hz hzb
    exact ((hHc z.2 hzb).tendsto _).comp hz
  have hGk : ∀ k i, MemLp (fun z => selGrad (ua (σ k)) (vb (σ k)) z i) (ENNReal.ofReal r) μ :=
    fun k i => memLp_selGrad _ _ r i
  have hGkm : ∀ k, AEStronglyMeasurable (fun z => H z.2 (selGrad (ua (σ k)) (vb (σ k)) z)) μ :=
    fun k => H_comp_aestronglyMeasurable hp (memLp_pi_iff.mpr (hGk k)).aestronglyMeasurable
  have hHi : ∀ k, Integrable (fun z => H z.2 (selGrad (ua (σ k)) (vb (σ k)) z) * φ.toFun z) μ :=
    fun k => integrable_mul_toFun (H_integrable hp (hGk k)) φ
  have hHgz : Integrable (fun z => H z.2 (gz z) * φ.toFun z) μ :=
    integrable_mul_toFun (H_integrable hp hgzm) φ
  have hφi : Integrable φ.toFun μ := φ.integrable a b T
  obtain ⟨Mφ, hMφ⟩ := φ.exists_bound (K := Icc (0 : ℝ) T ×ˢ Icc a b)
    (isCompact_Icc.prod isCompact_Icc)
  have hbd1 : ∀ᵐ z ∂μ, ‖φ.toFun z‖ ≤ Mφ := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact (hMφ z (cylinder_subset_Icc_prod a b T hz)).1
  have hbd2 : ∀ᵐ z ∂μ, ‖φ.dt z‖ ≤ Mφ := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact (hMφ z (cylinder_subset_Icc_prod a b T hz)).2
  -- the limits of the two linear terms
  have hua_int : ∀ k, Integrable (fun z => (ua k).val z) μ := fun k =>
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      (ua k).continuousOn_val_Icc
  have hvb_int : ∀ k, Integrable (fun z => (vb k).val z) μ := fun k =>
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      (vb k).continuousOn_val_Icc
  have hAk : Tendsto (fun k => ∫ z, |(ua (σ k)).val z - d₁.v z| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_abs_of_eLpNorm (μ := μ) (p := 1) le_rfl
      (F := fun k z => (ua k).val z - d₁.v z)
      (fun k => ((ua k).measurable_val.aestronglyMeasurable).sub
        hd₁.bv.integrable_u.aestronglyMeasurable) (by simpa using hua1)
    exact h.comp hlim
  have hBk : Tendsto (fun k => ∫ z, |(vb (σ k)).val z - d₂.v z| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_abs_of_eLpNorm (μ := μ) (p := 1) le_rfl
      (F := fun k z => (vb k).val z - d₂.v z)
      (fun k => ((vb k).measurable_val.aestronglyMeasurable).sub
        hd₂.bv.integrable_u.aestronglyMeasurable) (by simpa using hvb1)
    exact h.comp hlim
  have hmaxint : Integrable (fun z => max (d₁.v z) (d₂.v z)) μ := by
    have h1 := hd₁.bv.integrable_u
    have h2 := hd₂.bv.integrable_u
    refine (h1.abs.add h2.abs).mono'
      ((h1.aestronglyMeasurable.aemeasurable.max h2.aestronglyMeasurable.aemeasurable
        ).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    rcases max_cases (d₁.v z) (d₂.v z) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · simp only [Pi.add_apply]; linarith [abs_nonneg (d₂.v z)]
    · simp only [Pi.add_apply]; linarith [abs_nonneg (d₁.v z)]
  have hI1 : Tendsto (fun k => ∫ z, max ((ua (σ k)).val z) ((vb (σ k)).val z) * φ.dt z ∂μ)
      atTop (𝓝 (∫ z, max (d₁.v z) (d₂.v z) * φ.dt z ∂μ)) := by
    refine tendsto_integral_mul_of_L1 (μ := μ) (un := fun k z => max ((ua (σ k)).val z)
      ((vb (σ k)).val z)) (v := fun z => max (d₁.v z) (d₂.v z)) (ψ := φ.dt)
      (fun k => AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
        (continuousOn_max_real (ua _).continuousOn_val_Icc (vb _).continuousOn_val_Icc)) hmaxint
      φ.continuous_dt.aestronglyMeasurable hbd2 ?_
    refine squeeze_zero (fun k => integral_nonneg fun z => abs_nonneg _) (fun k => ?_)
      (by simpa using hAk.add hBk)
    have hA' : Integrable (fun z => |(ua (σ k)).val z - d₁.v z|) μ :=
      ((hua_int _).sub hd₁.bv.integrable_u).abs
    have hB' : Integrable (fun z => |(vb (σ k)).val z - d₂.v z|) μ :=
      ((hvb_int _).sub hd₂.bv.integrable_u).abs
    rw [← integral_add hA' hB']
    refine integral_mono (((AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn
      a b T (continuousOn_max_real (ua _).continuousOn_val_Icc
        (vb _).continuousOn_val_Icc)).sub hmaxint).abs)
      (hA'.add hB') fun z => ?_
    exact AnalysisBase.BoundedVariation.abs_max_sub_max_le _ _ _ _
  -- the sources
  have hSa_int : ∀ k, Integrable (Sa k) μ := fun k =>
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      ((hSaS k).continuous.continuousOn)
  have hSb_int : ∀ k, Integrable (Sb k) μ := fun k =>
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      ((hSbS k).continuous.continuousOn)
  have hα1 : Integrable d₁.α μ := hd₁.alpha_mem.integrable hq1
  have hα2 : Integrable d₂.α μ := hd₂.alpha_mem.integrable hq1
  have hAS : Tendsto (fun k => ∫ z, |Sa (σ k) z - d₁.α z| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_abs_of_eLpNorm (μ := μ) (one_lt_conjExp hq).le
      (F := fun k z => Sa k z - d₁.α z)
      (fun k => (hSaS k).continuous.aestronglyMeasurable.sub
        hd₁.alpha_mem.aestronglyMeasurable) hSa1
    exact h.comp hlim
  have hBS : Tendsto (fun k => ∫ z, |Sb (σ k) z - d₂.α z| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_abs_of_eLpNorm (μ := μ) (one_lt_conjExp hq).le
      (F := fun k z => Sb k z - d₂.α z)
      (fun k => (hSbS k).continuous.aestronglyMeasurable.sub
        hd₂.alpha_mem.aestronglyMeasurable) hSb1
    exact h.comp hlim
  have hI2 : Tendsto (fun k => ∫ z, max (Sa (σ k) z) (Sb (σ k) z) * φ.toFun z ∂μ)
      atTop (𝓝 (∫ z, d₁.α z * φ.toFun z ∂μ)) := by
    refine tendsto_integral_mul_of_L1 (μ := μ) (un := fun k z => max (Sa (σ k) z) (Sb (σ k) z))
      (v := d₁.α) (ψ := φ.toFun)
      (fun k => AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
        (((hSaS _).continuous.max (hSbS _).continuous).continuousOn)) hα1
      φ.continuous.aestronglyMeasurable hbd1 ?_
    refine squeeze_zero (fun k => integral_nonneg fun z => abs_nonneg _) (fun k => ?_)
      (by simpa using hAS.add hBS)
    have hA' : Integrable (fun z => |Sa (σ k) z - d₁.α z|) μ := ((hSa_int _).sub hα1).abs
    have hB' : Integrable (fun z => |Sb (σ k) z - d₂.α z|) μ := ((hSb_int _).sub hα2).abs
    rw [← integral_add hA' hB']
    refine integral_mono_ae
      (((AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn
      a b T (((hSaS _).continuous.max (hSbS _).continuous).continuousOn)).sub hα1).abs)
      (hA'.add hB') ?_
    filter_upwards [hα] with z hz
    have := AnalysisBase.BoundedVariation.abs_max_sub_max_le (Sa (σ k) z) (Sb (σ k) z)
      (d₁.α z) (d₂.α z)
    have e : max (d₁.α z) (d₂.α z) = d₁.α z := by rw [← hz, max_self]
    rw [e] at this
    exact this
  -- Fatou
  set Gk : ℕ → SpaceTime (n + 1) → Point (n + 1) := fun k => selGrad (ua (σ k)) (vb (σ k))
    with hGkdef
  set fk : ℕ → SpaceTime (n + 1) → ℝ≥0∞ := fun k z =>
    ENNReal.ofReal (H z.2 (Gk k z) * φ.toFun z + C * φ.toFun z) with hfk
  set fInf : SpaceTime (n + 1) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (H z.2 (gz z) * φ.toFun z + C * φ.toFun z) with hfInf
  have hflim : ∀ᵐ z ∂μ, Tendsto (fun k => fk k z) atTop (𝓝 (fInf z)) := by
    filter_upwards [hHtend] with z hz
    exact ENNReal.tendsto_ofReal ((hz.mul_const _).add_const _)
  have hfm : ∀ k, AEMeasurable (fk k) μ := fun k =>
    (((hGkm k).aemeasurable.mul φ.continuous.measurable.aemeasurable).add
      (φ.continuous.measurable.const_mul C).aemeasurable).ennreal_ofReal
  have hnn : ∀ᵐ z ∂μ, ∀ p : Point (n + 1), 0 ≤ H z.2 p * φ.toFun z + C * φ.toFun z := by
    filter_upwards [ae_cylMeasure_mem_box a b T] with z hz p
    have h1 := (hp.H_growth z.2 hz p).1
    have h3 : 0 ≤ C⁻¹ * vnorm p ^ r :=
      mul_nonneg (inv_nonneg.2 hC.le) (Real.rpow_nonneg (vnorm_nonneg _) _)
    have : 0 ≤ (H z.2 p + C) * φ.toFun z := mul_nonneg (by linarith) (hφ0 z)
    linarith
  have hfat : ∫⁻ z, fInf z ∂μ ≤ liminf (fun k => ∫⁻ z, fk k z ∂μ) atTop :=
    calc ∫⁻ z, fInf z ∂μ = ∫⁻ z, liminf (fun k => fk k z) atTop ∂μ :=
          lintegral_congr_ae (hflim.mono fun z hz => hz.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' hfm
  have hCφ : Integrable (fun z => C * φ.toFun z) μ := hφi.const_mul C
  have hXk : ∀ k, ∫⁻ z, fk k z ∂μ = ENNReal.ofReal ((∫ z, H z.2 (Gk k z) * φ.toFun z ∂μ) +
      C * ∫ z, φ.toFun z ∂μ) := by
    intro k
    have e1 : (∫ z, H z.2 (Gk k z) * φ.toFun z ∂μ) + C * ∫ z, φ.toFun z ∂μ =
        ∫ z, (H z.2 (Gk k z) * φ.toFun z + C * φ.toFun z) ∂μ := by
      rw [integral_add (hHi k) hCφ, integral_const_mul]
    have hsI : Integrable (fun z => H z.2 (Gk k z) * φ.toFun z + C * φ.toFun z) μ :=
      (hHi k).add hCφ
    rw [e1, ofReal_integral_eq_lintegral_ofReal hsI]
    filter_upwards [hnn] with z hz using hz _
  have hXInf : ∫⁻ z, fInf z ∂μ = ENNReal.ofReal ((∫ z, H z.2 (gz z) * φ.toFun z ∂μ) +
      C * ∫ z, φ.toFun z ∂μ) := by
    have e1 : (∫ z, H z.2 (gz z) * φ.toFun z ∂μ) + C * ∫ z, φ.toFun z ∂μ =
        ∫ z, (H z.2 (gz z) * φ.toFun z + C * φ.toFun z) ∂μ := by
      rw [integral_add hHgz hCφ, integral_const_mul]
    have hsI : Integrable (fun z => H z.2 (gz z) * φ.toFun z + C * φ.toFun z) μ :=
      hHgz.add hCφ
    rw [e1, ofReal_integral_eq_lintegral_ofReal hsI]
    filter_upwards [hnn] with z hz using hz _
  -- the smooth inequality along the subsequence
  have hsm : ∀ k, (∫ z, max ((ua (σ k)).val z) ((vb (σ k)).val z) * φ.dt z ∂μ) +
      (∫ z, H z.2 (Gk k z) * φ.toFun z ∂μ) ≤
      (∫ z, max (Sa (σ k) z) (Sb (σ k) z) * φ.toFun z ∂μ) +
        ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := fun k =>
    max_smooth_inequality hp (huaT _) (hvbT _) (hSaS _).continuous (hSbS _).continuous
      (hSaI _) (hSbI _) φ hφ0
  -- the limit
  set Y : ℕ → ℝ := fun k => (∫ z, max (Sa (σ k) z) (Sb (σ k) z) * φ.toFun z ∂μ) +
    (∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b)) -
    (∫ z, max ((ua (σ k)).val z) ((vb (σ k)).val z) * φ.dt z ∂μ) +
    C * ∫ z, φ.toFun z ∂μ with hY
  have hYlim : Tendsto Y atTop (𝓝 ((∫ z, d₁.α z * φ.toFun z ∂μ) +
      (∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b)) -
      (∫ z, max (d₁.v z) (d₂.v z) * φ.dt z ∂μ) + C * ∫ z, φ.toFun z ∂μ)) :=
    ((hI2.add_const _).sub hI1).add_const _
  have hXY : ∀ k, (∫ z, H z.2 (Gk k z) * φ.toFun z ∂μ) + C * ∫ z, φ.toFun z ∂μ ≤ Y k := by
    intro k
    have := hsm k
    simp only [hY]
    linarith
  have hX0 : ∀ k, 0 ≤ (∫ z, H z.2 (Gk k z) * φ.toFun z ∂μ) + C * ∫ z, φ.toFun z ∂μ := by
    intro k
    rw [← integral_const_mul, ← integral_add (hHi k) hCφ]
    exact integral_nonneg_of_ae (by filter_upwards [hnn] with z hz using hz _)
  have hY0 := ge_of_tendsto' hYlim (fun k => (hX0 k).trans (hXY k))
  have hmain : ENNReal.ofReal ((∫ z, H z.2 (gz z) * φ.toFun z ∂μ) + C * ∫ z, φ.toFun z ∂μ) ≤
      ENNReal.ofReal ((∫ z, d₁.α z * φ.toFun z ∂μ) +
        (∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b)) -
        (∫ z, max (d₁.v z) (d₂.v z) * φ.dt z ∂μ) + C * ∫ z, φ.toFun z ∂μ) := by
    calc ENNReal.ofReal ((∫ z, H z.2 (gz z) * φ.toFun z ∂μ) + C * ∫ z, φ.toFun z ∂μ)
        = ∫⁻ z, fInf z ∂μ := hXInf.symm
      _ ≤ liminf (fun k => ∫⁻ z, fk k z ∂μ) atTop := hfat
      _ = liminf (fun k => ENNReal.ofReal ((∫ z, H z.2 (Gk k z) * φ.toFun z ∂μ) +
            C * ∫ z, φ.toFun z ∂μ)) atTop := by
          congr 1; funext k; exact hXk k
      _ ≤ liminf (fun k => ENNReal.ofReal (Y k)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal (hXY k))
      _ = _ := (ENNReal.tendsto_ofReal hYlim).liminf_eq
  have hfin := (ENNReal.ofReal_le_ofReal_iff hY0).1 hmain
  rw [integral_add (φ.integrable_mul_dt a b T hmaxint) hHgz]
  linarith

/-- **The maximum of two admissible data with the same source, as the paper proves it** (see the
file header): `dz.v = max (d₁.v, d₂.v)`, source `α`, initial trace the maximum of the initial traces
and `dz ∈ 𝒦`. -/
theorem exists_max_datum_paper (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
    {d₁ d₂ : RelaxedData (n + 1)} (hd₁ : d₁.IsAdmissible a b T H uT q r)
    (hd₂ : d₂.IsAdmissible a b T H uT q r) (hα : d₁.α =ᵐ[cylMeasure a b T] d₂.α) :
    ∃ dz : RelaxedData (n + 1), dz.IsAdmissible a b T H uT q r ∧ dz.α = d₁.α ∧
      (∀ z, dz.v z = max (d₁.v z) (d₂.v z)) ∧
      (∀ x, dz.u0 x = max (d₁.u0 x) (d₂.u0 x)) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hq := hp.q_gt
  set μ := cylMeasure a b T with hμ
  have h₁ := hd₁.bv.toHasBoxBV
  have h₂ := hd₂.bv.toHasBoxBV
  -- (z, α, ∇z) ∈ BV × L^{q'} × L^r: the BV calculus of the maximum (the regularity of `u`, `v`)
  obtain ⟨τm, uLm, hB⟩ := HasBoxBV.exists_max hab hT h₁ h₂
  obtain ⟨τm', uLm', hB'⟩ := HasBoxBV.exists_max hab hT h₂ h₁
  set gz : SpaceTime (n + 1) → Point (n + 1) := boxMaxGrad d₁.v d₂.v d₁.g d₂.g with hgzdef
  have hgz : ∀ z, gz z = if d₂.v z < d₁.v z then d₁.g z else d₂.g z := fun z => by
    funext i
    by_cases hlt : d₂.v z < d₁.v z <;> simp [hgzdef, boxMaxGrad, hlt]
  have hgzm : ∀ i, MemLp (fun z => gz z i) (ENNReal.ofReal r) μ := by
    intro i
    refine MemLp.mono' (g := fun z => ‖d₁.g z i‖ + ‖d₂.g z i‖)
      (((hd₁.grad_mem i).norm).add ((hd₂.grad_mem i).norm)) (hB.integrable_g i).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [hgzdef, boxMaxGrad]
    split_ifs
    · simp
    · simp
  -- `∇u = ∇v` almost everywhere on `{u = v}` (uniqueness of the weak gradient of `u ∨ v = v ∨ u`)
  have htie : ∀ᵐ z ∂μ, d₁.v z = d₂.v z → d₁.g z = d₂.g z := by
    have e : (fun z => max (d₂.v z) (d₁.v z)) = fun z => max (d₁.v z) (d₂.v z) :=
      funext fun z => max_comm _ _
    rw [e] at hB'
    have hall : ∀ᵐ z ∂μ, ∀ i, boxMaxGrad d₁.v d₂.v d₁.g d₂.g z i =
        boxMaxGrad d₂.v d₁.v d₂.g d₁.g z i :=
      ae_all_iff.2 fun i => HasBoxBV.gradient_unique hB hB' i
    filter_upwards [hall] with z hz h
    funext i
    have := hz i
    simp only [boxMaxGrad] at this
    simpa [h, lt_irrefl] using this.symm
  refine ⟨⟨fun z => max (d₁.v z) (d₂.v z), d₁.α, gz, τm, fun x => max (d₁.u0 x) (d₂.u0 x),
    fun x => max (d₁.uEnd x) (d₂.uEnd x), uLm⟩, ⟨isAnisoBV_iff_hasBoxBV.2 hB, hd₁.alpha_mem, hgzm,
    ?_, ?_⟩, rfl, fun z => rfl, fun x => rfl⟩
  · intro φ hφ0
    exact ⟨integrable_mul_toFun (H_integrable hp hgzm) φ,
      hj_of_two_recoveries hp hHe hHold hd₁ hd₂ hα htie hgz hgzm φ hφ0⟩
  · filter_upwards [hd₁.terminal, hd₂.terminal] with x h1 h2
    exact max_le h1 h2

end MajorantMain

end GomesRicciardiChallenge
end
