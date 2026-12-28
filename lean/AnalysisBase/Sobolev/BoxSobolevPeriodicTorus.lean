/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevPeriodicCube
import AnalysisBase.Sobolev.TorusCube

/-!
# From `W^{1,p}` of a box to `W^{1,p}` of the torus

For a box `Ω = ∏ (aᵢ, bᵢ)` and `u ∈ W^{1,p}(Ω)` the even reflection `u ∘ boxFold`, rescaled by
`cubeAffine a b` to the unit cube, is a function on the torus `𝕋^N = ℝ^N / ℤ^N` which belongs to
`W^{1,p}(𝕋^N)` (`exists_torus_of_boxW1p`), with the gradient

`∂ᵢ (u ∘ fold ∘ T) = 2 (bᵢ - aᵢ) σᵢ (gᵢ ∘ fold ∘ T)`.

The two estimates it comes with are the whole use of the construction:

* `‖u‖_{L^q(Ω)} ≤ max 1 (vol) · ‖value U‖_{L^q(𝕋^N)}` for every `q ≥ 1`: the box is a part of the
  fundamental domain, on which the extension is `u`;
* `‖U‖_{W^{1,p}(𝕋^N)} ≤ C ‖u‖_{W^{1,p}(Ω)}`, with `C = embedConst a b` depending on the box only:
  the fundamental domain is covered by the `3^N` cells of the expanded box.

Any Sobolev embedding of the torus therefore passes to the box.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev AnalysisBase.Sobolev.BoxSobolev
  AnalysisBase.Sobolev.BoxFoldSobolev

namespace AnalysisBase.Sobolev.BoxSobolevPeriodic

noncomputable section

/-- The weak partial derivative of a Sobolev function on a box (the name `gradient` is taken by
Mathlib). -/
local notation "bgrad" => AnalysisBase.Sobolev.BoxSobolev.gradient

variable {N : ℕ} {a b : Fin N → ℝ}

theorem foldSign_eq (x : Fin N → ℝ) (i : Fin N) :
    boxFoldSign a b x i = 1 ∨ boxFoldSign a b x i = -1 := by
  unfold boxFoldSign foldSign1D
  split_ifs <;> simp

theorem measurable_boxFoldSign (i : Fin N) : Measurable fun x => boxFoldSign a b x i := by
  unfold boxFoldSign foldSign1D
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (measurable_pi_apply i) measurable_const).union
    (measurableSet_lt measurable_const (measurable_pi_apply i))

theorem boxOpen_subset_periodDomain (hlt : ∀ i, a i < b i) : boxOpen a b ⊆ periodDomain a b :=
  fun y hy => mem_univ_pi.2 fun i => by
    have := (mem_boxOpen a b).1 hy i
    have := hlt i
    exact ⟨by linarith [(mem_boxOpen a b).1 hy i |>.1], by linarith [(mem_boxOpen a b).1 hy i |>.2]⟩

theorem ennreal_rpow_le_max {c : ℝ≥0∞} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    c ^ t ≤ max 1 c := by
  rcases le_total 1 c with hc | hc
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hc h1).trans (by simp)
  · exact (ENNReal.rpow_le_one hc h0).trans (le_max_left _ _)

theorem one_div_toReal_bounds {q : ℝ≥0∞} (hq : 1 ≤ q) :
    0 ≤ (1 / q).toReal ∧ (1 / q).toReal ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have : 1 / q ≤ 1 := by
    rw [one_div]; exact ENNReal.inv_le_one.2 hq
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top this

/-- The fold increases `L^q` norms by at most `3^{N/q}`, on the fundamental domain. -/
theorem eLpNorm_comp_boxFold_periodDomain_le (hlt : ∀ i, a i < b i) {H : (Fin N → ℝ) → ℝ}
    (hH : AEStronglyMeasurable H (boxMeasure a b)) (q : ℝ≥0∞) :
    eLpNorm (fun x => H (boxFold a b x)) q (volume.restrict (periodDomain a b)) ≤
      ((3 : ℝ≥0∞) ^ N) ^ (1 / q).toReal * eLpNorm H q (boxMeasure a b) := by
  have hab : a ≤ b := fun i => (hlt i).le
  have hDm : volume.restrict (periodDomain a b) ≤ volume.restrict (expandedBox a b) :=
    Measure.restrict_mono (periodDomain_subset_expandedBox hlt) le_rfl
  refine (eLpNorm_mono_measure _ hDm).trans ?_
  have hH' : AEStronglyMeasurable H
      (Measure.map (boxFold a b) (volume.restrict (expandedBox a b))) := by
    rw [map_boxFold_restrict_expandedBox hab]
    exact hH.smul_measure _
  have h : eLpNorm (fun x => H (boxFold a b x)) q (volume.restrict (expandedBox a b)) =
      eLpNorm H q (Measure.map (boxFold a b) (volume.restrict (expandedBox a b))) :=
    (eLpNorm_map_measure (p := q) hH' (measurable_boxFold hab).aemeasurable).symm
  rw [h, map_boxFold_restrict_expandedBox hab, eLpNorm_smul_measure_of_ne_zero (by simp)]
  simp

/-- On the fundamental domain the extension is at least as large as the original. -/
theorem eLpNorm_le_comp_boxFold_periodDomain (hlt : ∀ i, a i < b i) (H : (Fin N → ℝ) → ℝ)
    (q : ℝ≥0∞) :
    eLpNorm H q (boxMeasure a b) ≤
      eLpNorm (fun x => H (boxFold a b x)) q (volume.restrict (periodDomain a b)) := by
  have hmono : boxMeasure a b ≤ volume.restrict (periodDomain a b) :=
    Measure.restrict_mono (boxOpen_subset_periodDomain hlt) le_rfl
  refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ hmono)
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
  rw [boxFold_of_mem_Icc (boxOpen_subset_Icc a b hy)]

/-- The rescaled extension: `L^q` bound by the box norm. -/
theorem eLpNorm_cube_comp_boxFold_le (hlt : ∀ i, a i < b i) {H : (Fin N → ℝ) → ℝ}
    (hH : AEStronglyMeasurable H (boxMeasure a b)) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun z => H (boxFold a b (cubeAffine a b z))) q (volume.restrict (unitCube N)) ≤
      max 1 (ENNReal.ofReal (periodVol a b)⁻¹ * 3 ^ N) * eLpNorm H q (boxMeasure a b) := by
  obtain ⟨ht0, ht1⟩ := one_div_toReal_bounds hq
  refine (eLpNorm_cube_comp hlt (fun x => H (boxFold a b x)) q).le.trans ?_
  refine (mul_le_mul' le_rfl (eLpNorm_comp_boxFold_periodDomain_le hlt hH q)).trans ?_
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ ht0]
  exact mul_le_mul' (ennreal_rpow_le_max ht0 ht1) le_rfl

/-- The constant of the extension: it depends on the box only. -/
def embedConst (a b : Fin N → ℝ) : ℝ≥0∞ :=
  max 1 (ENNReal.ofReal (periodVol a b)⁻¹ * 3 ^ N) *
    max 1 (ENNReal.ofReal (∑ i, 2 * (b i - a i)))

theorem embedConst_ne_top : embedConst a b ≠ ⊤ := by
  unfold embedConst
  refine ENNReal.mul_ne_top ?_ ?_
  · exact (max_lt ENNReal.one_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (by simp)))).ne
  · exact (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top).ne

theorem norm_le_of_eLpNorm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {x : Lp ℝ p μ} {E : ℝ≥0∞} (hE : E ≠ ⊤) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm x p μ ≤ E * ENNReal.ofReal B) : ‖x‖ ≤ E.toReal * B := by
  rw [Lp.norm_def]
  calc (eLpNorm x p μ).toReal ≤ (E * ENNReal.ofReal B).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top) h
    _ = E.toReal * B := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

theorem eLpNorm_lp_le_ofReal_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (x : Lp ℝ p μ) : eLpNorm x p μ = ENNReal.ofReal ‖x‖ := by
  rw [← Lp.enorm_def, ofReal_norm]

/-- **A Sobolev function on a box is the restriction of a Sobolev function on the torus.**
For `u ∈ W^{1,p}(Ω)` there is `U ∈ W^{1,p}(𝕋^N)` whose function class is the even reflection of
`u`, periodized and rescaled to the unit cube, such that

* `‖u‖_{L^q(Ω)} ≤ max 1 (vol) · ‖U‖_{L^q(𝕋^N)}` for all `q ≥ 1`;
* `‖U‖_{W^{1,p}(𝕋^N)} ≤ C ‖u‖_{W^{1,p}(Ω)}`, with `C = (embedConst a b).toReal`. -/
theorem exists_torus_of_boxW1p (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : BoxW1p a b p) :
    ∃ U : Torus.W1p N p,
      (∀ q : ℝ≥0∞, 1 ≤ q → eLpNorm (⇑(value u)) q (boxMeasure a b) ≤
        max 1 (ENNReal.ofReal (periodVol a b)) * eLpNorm (⇑(Torus.value U)) q (torusMeasure N)) ∧
      ‖U‖ ≤ (embedConst a b).toReal * ‖u‖ := by
  classical
  have hab : a ≤ b := fun i => (hlt i).le
  have hp1 : 1 ≤ p := Fact.out
  haveI : IsFiniteMeasure (volume.restrict (unitCube N)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (show unitCube N ⊆ Icc (0 : Fin N → ℝ) 1 from fun z hz =>
      ⟨fun i => (hz i (mem_univ i)).1, fun i => (hz i (mem_univ i)).2.le⟩))
      isCompact_Icc.measure_lt_top⟩
  have hfmem : MemLp (⇑(value u)) p (boxMeasure a b) := Lp.memLp (value u)
  have hgmem : ∀ i, MemLp (⇑(bgrad i u)) p (boxMeasure a b) := fun i => Lp.memLp (bgrad i u)
  have hDm : volume.restrict (periodDomain a b) ≤ volume.restrict (expandedBox a b) :=
    Measure.restrict_mono (periodDomain_subset_expandedBox hlt) le_rfl
  have hFmem : MemLp (fun x => value u (boxFold a b x)) p (volume.restrict (periodDomain a b)) :=
    (memLp_expandedBox_comp_boxFold hab hfmem).mono_measure hDm
  have hgfold : ∀ i, MemLp (fun x => bgrad i u (boxFold a b x)) p
        (volume.restrict (periodDomain a b)) := fun i =>
      (memLp_expandedBox_comp_boxFold hab (hgmem i)).mono_measure hDm
  have hGmem : ∀ i, MemLp (fun x => boxFoldSign a b x i * bgrad i u (boxFold a b x)) p
      (volume.restrict (periodDomain a b)) := fun i => by
    have h1 := hgfold i
    refine h1.of_le ((measurable_boxFoldSign i).aestronglyMeasurable.mul h1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rcases foldSign_eq (a := a) (b := b) x i with h | h <;> simp [h]
  have hGcube := memLp_cube_comp hlt hFmem
  have hDucube : ∀ i, MemLp (fun z => 2 * (b i - a i) *
      (boxFoldSign a b (cubeAffine a b z) i * bgrad i u (boxFold a b (cubeAffine a b z)))) p
      (volume.restrict (unitCube N)) := fun i =>
    (memLp_cube_comp hlt (hGmem i)).const_mul _
  obtain ⟨U, hU1, hU2⟩ := Torus.exists_w1p_of_cube (p := p)
    (fun z => value u (boxFold a b (cubeAffine a b z)))
    (fun z i => 2 * (b i - a i) *
      (boxFoldSign a b (cubeAffine a b z) i * bgrad i u (boxFold a b (cubeAffine a b z))))
    hGcube hDucube (fun i => ⟨(hDucube i).mono_exponent hp1, fun φ hφ hper => by
      have := weak_deriv_cube hlt (hasWeakDeriv u i) hφ hper
      simpa [Pi.basisFun_apply] using this⟩)
  have hUval : ∀ q : ℝ≥0∞, eLpNorm (⇑(Torus.value U)) q (torusMeasure N) =
      eLpNorm (fun z => value u (boxFold a b (cubeAffine a b z))) q
        (volume.restrict (unitCube N)) := fun q => by
    rw [eLpNorm_congr_ae hU1, cubeToTorus_eLpNorm]
  have hUgrad : ∀ (i : Fin N) (q : ℝ≥0∞), eLpNorm (⇑(Torus.gradient i U)) q (torusMeasure N) =
      eLpNorm (fun z => 2 * (b i - a i) *
        (boxFoldSign a b (cubeAffine a b z) i * bgrad i u (boxFold a b (cubeAffine a b z))))
        q (volume.restrict (unitCube N)) := fun i q => by
    rw [eLpNorm_congr_ae (hU2 i), cubeToTorus_eLpNorm]
  refine ⟨U, fun q hq => ?_, ?_⟩
  · obtain ⟨ht0, ht1⟩ := one_div_toReal_bounds hq
    rw [hUval q]
    calc eLpNorm (⇑(value u)) q (boxMeasure a b)
        ≤ eLpNorm (fun x => value u (boxFold a b x)) q (volume.restrict (periodDomain a b)) :=
          eLpNorm_le_comp_boxFold_periodDomain hlt _ q
      _ = ENNReal.ofReal (periodVol a b) ^ (1 / q).toReal *
            eLpNorm (fun z => value u (boxFold a b (cubeAffine a b z))) q
              (volume.restrict (unitCube N)) := eLpNorm_periodDomain_eq hlt _ q
      _ ≤ _ := mul_le_mul' (ennreal_rpow_le_max ht0 ht1) le_rfl
  · -- the norm of `U`
    have hB : 0 ≤ ‖u‖ := norm_nonneg _
    have hA1 : (1 : ℝ≥0∞) ≤ max 1 (ENNReal.ofReal (∑ i, 2 * (b i - a i))) := le_max_left _ _
    have hfn : eLpNorm (⇑(value u)) p (boxMeasure a b) ≤ ENNReal.ofReal ‖u‖ := by
      rw [eLpNorm_lp_le_ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_value_le u)
    have hgn : ∀ i, eLpNorm (⇑(bgrad i u)) p (boxMeasure a b) ≤ ENNReal.ofReal ‖u‖ := fun i => by
      rw [eLpNorm_lp_le_ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_gradient_le u i)
    have hval : eLpNorm (⇑(Torus.value U)) p (torusMeasure N) ≤
        embedConst a b * ENNReal.ofReal ‖u‖ := by
      rw [hUval p]
      refine (eLpNorm_cube_comp_boxFold_le hlt (Lp.aestronglyMeasurable (value u)) hp1).trans ?_
      refine (mul_le_mul' le_rfl hfn).trans ?_
      unfold embedConst
      exact mul_le_mul' (le_mul_of_one_le_right' hA1) le_rfl
    have hgrad : ∀ i, eLpNorm (⇑(Torus.gradient i U)) p (torusMeasure N) ≤
        embedConst a b * ENNReal.ofReal ‖u‖ := fun i => by
      rw [hUgrad i p]
      have hnorm : eLpNorm (fun z => 2 * (b i - a i) *
          (boxFoldSign a b (cubeAffine a b z) i * bgrad i u (boxFold a b (cubeAffine a b z))))
          p (volume.restrict (unitCube N)) =
          ENNReal.ofReal (2 * (b i - a i)) * eLpNorm (fun z => bgrad i u
            (boxFold a b (cubeAffine a b z))) p (volume.restrict (unitCube N)) := by
        have h1 : eLpNorm (fun z => boxFoldSign a b (cubeAffine a b z) i *
            bgrad i u (boxFold a b (cubeAffine a b z))) p (volume.restrict (unitCube N)) =
            eLpNorm (fun z => bgrad i u (boxFold a b (cubeAffine a b z))) p
              (volume.restrict (unitCube N)) := by
          refine eLpNorm_congr_norm_ae (memLp_cube_comp hlt (hGmem i)).aestronglyMeasurable
            (memLp_cube_comp hlt (hgfold i)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
          rcases foldSign_eq (a := a) (b := b) (cubeAffine a b z) i with h | h <;> simp [h]
        have h2 := eLpNorm_const_smul (2 * (b i - a i)) (fun z => boxFoldSign a b
          (cubeAffine a b z) i * bgrad i u (boxFold a b (cubeAffine a b z))) p
          (volume.restrict (unitCube N))
        have hpos : 0 ≤ 2 * (b i - a i) := by linarith [hlt i]
        rw [← h1]
        simp only [smul_eq_mul, Real.enorm_eq_ofReal hpos] at h2
        exact h2
      rw [hnorm]
      have hle : ENNReal.ofReal (2 * (b i - a i)) ≤
          max 1 (ENNReal.ofReal (∑ j, 2 * (b j - a j))) := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans (le_max_right _ _)
        exact Finset.single_le_sum (f := fun j => 2 * (b j - a j))
          (fun j _ => by linarith [hlt j]) (Finset.mem_univ i)
      have h3 := eLpNorm_cube_comp_boxFold_le hlt (Lp.aestronglyMeasurable (bgrad i u)) hp1
      calc ENNReal.ofReal (2 * (b i - a i)) * eLpNorm (fun z => bgrad i u
            (boxFold a b (cubeAffine a b z))) p (volume.restrict (unitCube N))
          ≤ max 1 (ENNReal.ofReal (∑ j, 2 * (b j - a j))) *
              (max 1 (ENNReal.ofReal (periodVol a b)⁻¹ * 3 ^ N) *
                eLpNorm (⇑(bgrad i u)) p (boxMeasure a b)) := mul_le_mul' hle h3
        _ ≤ max 1 (ENNReal.ofReal (∑ j, 2 * (b j - a j))) *
              (max 1 (ENNReal.ofReal (periodVol a b)⁻¹ * 3 ^ N) * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (hgn i))
        _ = embedConst a b * ENNReal.ofReal ‖u‖ := by unfold embedConst; ring
    rw [Torus.norm_eq]
    refine max_le ?_ ?_
    · exact norm_le_of_eLpNorm_le embedConst_ne_top hB hval
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      exact norm_le_of_eLpNorm_le embedConst_ne_top hB (hgrad i)

end

end AnalysisBase.Sobolev.BoxSobolevPeriodic
