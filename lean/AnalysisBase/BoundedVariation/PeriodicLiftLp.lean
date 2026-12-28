/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifier
import AnalysisBase.Lp.AdaptedMaximal

/-!
# `L^p` of the periodic lift, and Lebesgue points on the periodic cylinder

For `θ ∈ L^p((−2, T+2) × 𝕋ᵈ)` the lift `θ̃(t, y) = θ(t, [y])` is not in `L^p(ℝ × ℝᵈ)`, but its
cut-off to the box `(−2,T+2) × (−2,3]ᵈ` (a union of `5ᵈ` lattice translates of the cell) is
(`memLp_boxCutoff`). The maximal function and Lebesgue-point theorems of `AdaptedMaximal` apply
to the cut-off, and the cylinders `C_{ξₙ,τₙ}(z)` with `z` in the cell strip `(0,T) × (0,1]ᵈ` lie in
the box when `ξₙ, τₙ < 1`. This gives the wrapper for the periodic cylinder
(`lebesgue_point_cylinder`, `main.tex` 1286–1310, first half of
`lem:mollification-convergence-with-adapted.Lebesgue`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Lp.AdaptedMaximal AnalysisBase.Sobolev.Cylinder
open scoped ENNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The lattice indices of the `5ᵈ` translates covering `(−2,3]ᵈ`. -/
def boxIdx (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-2) 2

/-- The cut-off of the lift of `θ` to `I × ⋃_{n ∈ S} (cell + n)`. -/
def boxCutoff {F : Type*} (I : Set ℝ) (S : Finset (Fin d → ℤ)) (θ : ℝ × UnitAddTorus (Fin d) → F)
    [AddCommMonoid F] (w : ℝ × EuclideanSpace ℝ (Fin d)) : F :=
  ∑ n ∈ S, (I ×ˢ PeriodicYoung.translate n).indicator (fun w => θ (w.1, torusQuotient d w.2)) w

theorem boxCutoff_eq {F : Type*} [AddCommMonoid F] {I : Set ℝ} {S : Finset (Fin d → ℤ)}
    {θ : ℝ × UnitAddTorus (Fin d) → F} {w : ℝ × EuclideanSpace ℝ (Fin d)} (hw : w.1 ∈ I)
    {m : Fin d → ℤ} (hm : m ∈ S) (hwm : w.2 ∈ PeriodicYoung.translate m) :
    boxCutoff I S θ w = θ (w.1, torusQuotient d w.2) := by
  unfold boxCutoff
  rw [Finset.sum_eq_single m]
  · exact indicator_of_mem (show w ∈ I ×ˢ PeriodicYoung.translate m from ⟨hw, hwm⟩) _
  · intro n _ hn
    refine indicator_of_notMem (fun h => ?_) _
    exact Set.disjoint_left.1 (translate_pairwise_disjoint d hn) h.2 hwm
  · exact fun h => absurd hm h

/-- The cut-off of the lift of an `L^p` function on `I × 𝕋ᵈ` is in `L^p(ℝ × ℝᵈ)`. -/
theorem memLp_boxCutoff {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {I : Set ℝ}
    (hI : MeasurableSet I) {θ : ℝ × UnitAddTorus (Fin d) → F}
    (hθ : MemLp θ p ((volume.restrict I).prod (torusMeasure d))) (S : Finset (Fin d → ℤ)) :
    MemLp (boxCutoff I S θ) p volume := by
  unfold boxCutoff
  refine memLp_finsetSum S (f := fun n => (I ×ˢ PeriodicYoung.translate n).indicator
    (fun w : ℝ × EuclideanSpace ℝ (Fin d) => θ (w.1, torusQuotient d w.2))) (fun n _ => ?_)
  rw [memLp_indicator_iff_restrict (hI.prod (translate_measurable n)).nullMeasurableSet]
  set v : ℝ × EuclideanSpace ℝ (Fin d) := (0, shift n) with hv
  have hmcell : MeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, torusQuotient d p.2))
      (volume.restrict (I ×ˢ cell d)) ((volume.restrict I).prod (torusMeasure d)) := by
    have h := (MeasurePreserving.id (volume.restrict I)).prod (torusQuotient_measurePreserving d)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h
  have hemb : MeasurableEmbedding (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have himage : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p + v) '' (I ×ˢ cell d) =
      I ×ˢ PeriodicYoung.translate n := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨⟨t', y'⟩, ⟨ht, hy⟩, h⟩
      simp only [hv, Prod.mk_add_mk, add_zero, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ht, ⟨y', hy, rfl⟩⟩
    · rintro ⟨ht, y', hy', rfl⟩
      exact ⟨(t, y'), ⟨ht, hy'⟩, by simp [hv]⟩
  have hmp : MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p + v)
      (volume.restrict (I ×ˢ cell d)) (volume.restrict (I ×ˢ PeriodicYoung.translate n)) := by
    have := (measurePreserving_add_right
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) v).restrict_image_emb hemb (I ×ˢ cell d)
    rwa [himage] at this
  rw [← hmp.map_eq, hemb.memLp_map_measure_iff]
  have hθc := hθ.comp_measurePreserving hmcell
  refine hθc.ae_eq (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply, hv]
  have : (p + ((0 : ℝ), shift n) : ℝ × EuclideanSpace ℝ (Fin d)) = (p.1, p.2 + shift n) := by
    ext <;> simp
  rw [this]
  simp only
  rw [show torusQuotient d (p.2 + shift n) = torusQuotient d p.2 from
    torusQuotient_integer d p.2 n]

/-- A point within distance `r < 1` of a point of the cell lies in a translate of the cell
indexed by `boxIdx d`. -/
theorem exists_mem_translate_boxIdx {z w : EuclideanSpace ℝ (Fin d)} (hz : z ∈ cell d) {r : ℝ}
    (hr : r < 1) (hw : ‖w - z‖ ≤ r) : ∃ m ∈ boxIdx d, w ∈ PeriodicYoung.translate m := by
  have hcoord : ∀ i, -1 < w i ∧ w i < 2 := by
    intro i
    have h1 : |w i - z i| ≤ r := by
      have := PiLp.norm_apply_le (w - z) i
      simpa using this.trans hw
    have h2 := hz i
    rw [abs_le] at h1
    constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
  refine ⟨fun i => ⌈w i⌉ - 1, ?_, ?_⟩
  · simp only [boxIdx, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : (-1 : ℤ) < ⌈w i⌉ := Int.lt_ceil.2 (by simpa using (hcoord i).1)
    have h2 : ⌈w i⌉ ≤ (2 : ℤ) := Int.ceil_le.2 (by have := (hcoord i).2; push_cast; linarith)
    constructor <;> omega
  · rw [mem_translate_iff_ceil]
    intro i
    omega

/-- **Lebesgue points of a function on the periodic cylinder** (`main.tex` 1295–1310): for
`θ ∈ L^σ((−2,T+2) × 𝕋ᵈ)` and a.e. point `q` of the cylinder `(0,T) × 𝕋ᵈ`, the averages of
`‖θ̃ - θ(q)‖^σ` over the cylinders `C_{ξₙ,τₙ}` at the lift point `cylinderSection d q` tend to
`0`. -/
theorem lebesgue_point_cylinder {ξ τ : ℕ → ℝ} (hξ : Antitone ξ) (hτ : Antitone τ)
    (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n) (hξl : Tendsto ξ atTop (𝓝 0))
    (hτl : Tendsto τ atTop (𝓝 0)) {σ : ℝ} (hσ : 1 ≤ σ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} {θ : ℝ × UnitAddTorus (Fin d) → F}
    (hθ : MemLp θ (ENNReal.ofReal σ) ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d))) :
    ∀ᵐ q ∂cylinderMeasure d T, Tendsto (fun n => cylAvg ξ τ
      (fun w => ‖θ (w.1, torusQuotient d w.2) - θ q‖ₑ ^ σ) n (cylinderSection d q))
      atTop (𝓝 0) := by
  set I : Set ℝ := Ioo (-2) (T + 2) with hI
  set g := boxCutoff I (boxIdx d) θ with hg
  have hgL : MemLp g (ENNReal.ofReal σ) volume := memLp_boxCutoff measurableSet_Ioo hθ _
  have hmain := adaptedMax_lebesgue hξ hτ hξ0 hτ0 hξl hτl hσ hgL
  have hsec : MeasurePreserving (cylinderSection d) (cylinderMeasure d T)
      (volume.restrict (Ioo 0 T ×ˢ cell d)) := by
    have h := (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod (section_measurePreserving d)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h
  have hq := hsec.quasiMeasurePreserving.ae (ae_restrict_of_ae hmain)
  have hq1 : ∀ᵐ q ∂cylinderMeasure d T, q.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hq, hq1] with q hP hq1
  set z := cylinderSection d q with hz
  have hz2 : z.2 ∈ cell d := fun i => torusSection_mem_cell d q.2 i
  have hlift : θ (z.1, torusQuotient d z.2) = θ q := by
    simp only [hz, cylinderSection]
    rw [show torusQuotient d (torusSection d q.2) = q.2 from quotient_section d q.2]
  have hev : ∀ᶠ n in atTop, τ n < 1 ∧ ξ n < 1 :=
    (hτl.eventually (gt_mem_nhds one_pos)).and (hξl.eventually (gt_mem_nhds one_pos))
  have hgeq : ∀ n, τ n < 1 → ξ n < 1 → ∀ w ∈ halfCylinder (τ n) (ξ n) z,
      g w = θ (w.1, torusQuotient d w.2) := by
    intro n hτn hξn w hw
    obtain ⟨hw1, hw2⟩ := hw
    have hwI : w.1 ∈ I := by
      have := hq1.1
      have := hq1.2
      simp only [hz, cylinderSection] at hw1
      constructor <;> linarith [hw1.1, hw1.2]
    obtain ⟨m, hm, hwm⟩ := exists_mem_translate_boxIdx hz2 hξn
      (by rw [← mem_closedBall_iff_norm]; exact hw2)
    exact boxCutoff_eq hwI hm hwm
  have hgz : g z = θ q := by
    have hzC : z ∈ halfCylinder (τ 0) (ξ 0) z := mem_halfCylinder_self (hτ0 0) (hξ0 0).le z
    obtain ⟨m, hm, hwm⟩ := exists_mem_translate_boxIdx (w := z.2) (r := 0) hz2 one_pos (by simp)
    have hzI : z.1 ∈ I := ⟨by simp only [hz, cylinderSection]; linarith [hq1.1], by
      simp only [hz, cylinderSection]; linarith [hq1.2]⟩
    rw [hg, boxCutoff_eq hzI hm hwm, hlift]
  refine (hP.congr' ?_)
  · filter_upwards [hev] with n ⟨hτn, hξn⟩
    unfold cylAvg
    congr 1
    refine setLIntegral_congr_fun (measurableSet_halfCylinder _ _ _) fun w hw => ?_
    rw [hgeq n hτn hξn w hw, hgz]

/-- **`L^p` convergence of the half mollification on the periodic cylinder.** If `f` is measurable
and in `L^p((−2,T+2) × 𝕋ᵈ)`, `1 ≤ p < ∞`, and `kᵢ` are continuous, nonnegative, compactly
supported kernels of integral `1` supported in `closedBall 0 (rᵢ)` with `rᵢ → 0`, then
`halfMollify kᵢ f → f` in `L^p((0,T) × 𝕋ᵈ)`. This is `main.tex` 2330–2332 (and, with `f = υ*`,
`υ_{ξ,τ} → υ`) for the periodic cylinder. -/
theorem tendsto_eLpNorm_halfMollify_cylinder {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hfm : Measurable f)
    (hf : MemLp f p ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d)))
    {ι : Type*} {l : Filter ι} {k : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk0 : ∀ i v, 0 ≤ k i v) (hkc : ∀ i, Continuous (k i)) (hkcs : ∀ i, HasCompactSupport (k i))
    (hk1 : ∀ i, ∫ v, k i v = 1) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hsupp : ∀ i v, k i v ≠ 0 → ‖v‖ ≤ r i) :
    Tendsto (fun i => eLpNorm (fun q => halfMollify (k i) f (cylinderSection d q) - f q) p
      (cylinderMeasure d T)) l (𝓝 0) := by
  set I : Set ℝ := Ioo (-2) (T + 2) with hI
  set g := boxCutoff I (boxIdx d) f with hg
  have hgL : MemLp g p volume := memLp_boxCutoff measurableSet_Ioo hf _
  have hlift : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin d) => f (w.1, torusQuotient d w.2)) :=
    hfm.comp (measurable_fst.prodMk ((torusQuotient_continuous d).measurable.comp measurable_snd))
  have hgm : Measurable g :=
    Finset.measurable_sum _ fun n _ =>
      hlift.indicator (measurableSet_Ioo.prod (PeriodicYoung.translate_measurable n))
  have hmain := tendsto_eLpNorm_mollify_sub hp1 hpt hgm hgL hk0 hkc hkcs hk1 hr hsupp
  have hsec : MeasurePreserving (cylinderSection d) (cylinderMeasure d T)
      (volume.restrict (Ioo 0 T ×ˢ cell d)) := by
    have h := (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod (section_measurePreserving d)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h
  have hembsec : MeasurableEmbedding (cylinderSection d) :=
    MeasurableEmbedding.id.prodMap (section_measurableEmbedding d)
  have hbound : ∀ i, r i < 1 → eLpNorm (fun q => halfMollify (k i) f (cylinderSection d q) - f q)
      p (cylinderMeasure d T) ≤
      eLpNorm (fun z => (∫ v, g (z + v) * k i v) - g z) p volume := by
    intro i hri
    -- the descended function is a function of `cylinderSection`
    have hD : (fun q => halfMollify (k i) f (cylinderSection d q) - f q) =
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => halfMollify (k i) f z - periodicLift f z) ∘
          cylinderSection d := by
      funext q
      simp only [Function.comp_apply, periodicLift, cylinderSection]
      rw [show torusQuotient d (torusSection d q.2) = q.2 from quotient_section d q.2]
    rw [hD, ← hembsec.eLpNorm_map_measure, hsec.map_eq]
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    refine (ae_restrict_iff' ((measurableSet_Ioo).prod (cell_measurable d))).2
      (Eventually.of_forall fun z hz => ?_)
    have hzg : ∀ w : ℝ × EuclideanSpace ℝ (Fin d), ‖w - z‖ < 1 → g w = periodicLift f w := by
      intro w hw
      have h1 : ‖(w - z).1‖ < 1 := lt_of_le_of_lt (norm_fst_le _) hw
      have h2 : ‖w.2 - z.2‖ < 1 := lt_of_le_of_lt (by simpa using norm_snd_le (w - z)) hw
      have hwI : w.1 ∈ I := by
        rw [Prod.fst_sub, Real.norm_eq_abs, abs_lt] at h1
        constructor <;> linarith [hz.1.1, hz.1.2]
      obtain ⟨m, hm, hwm⟩ := exists_mem_translate_boxIdx hz.2 h2 le_rfl
      exact boxCutoff_eq hwI hm hwm
    have hz0 : g z = periodicLift f z := hzg z (by simp)
    beta_reduce
    unfold halfMollify
    rw [hz0]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : k i v = 0
    · simp [hv]
    · have : ‖(z + v) - z‖ < 1 := by
        rw [add_sub_cancel_left]; exact lt_of_le_of_lt (hsupp i v hv) hri
      simp only
      rw [hzg _ this]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hr.eventually (gt_mem_nhds one_pos)] with i hi using hbound i hi

end

end AnalysisBase.BoundedVariation
