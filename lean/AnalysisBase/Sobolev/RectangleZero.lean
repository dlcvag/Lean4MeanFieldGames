/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.RectangleParts

/-!
# Zero-boundary Sobolev space `W^{1,q}_0` on an open rectangle

This module defines the first-order zero-boundary Sobolev space `RectW1p0` on a non-degenerate open
rectangle `Ω = Ioo a b ×ˢ Ioo c d ⊆ ℝ × ℝ` (`a < b`, `c < d`) as the closure in
`L^q(Ω) × L^q(Ω) × L^q(Ω)` (with the restricted Lebesgue measure `rectMeasure a b c d`) of the
triples `(w, ∂_t w, ∂_x w)` for `w ∈ C¹([a, b] × [c, d])` vanishing on `frontier ([a, b] × [c, d])`.

This provides the Banach-space setting `W^{1,q}_0(Ω)` used in Section 3.2–3.3 (equations
`admissible_sets`, lines 986–996; Proposition 3.14 `Monotonicity theorem`, lines 1136–1142;
Proposition 3.15 `Coercivity theorem`, lines 1159–1160; Corollary 3.17 `approx_existence`,
lines 1185–1193) of Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`, `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`).

Completeness, reflexivity, separability, and weak sequential compactness are proved in
`AnalysisBase.Sobolev.RectangleZeroReflexive`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev

noncomputable section

/-! ### 1. Rectangle measure, `L^q` space, and ambient jet product -/

/-- Restricted Lebesgue measure on the open rectangle `Ioo a b ×ˢ Ioo c d ⊆ ℝ × ℝ`. -/
def rectMeasure (a b c d : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Ioo a b ×ˢ Ioo c d)

/-- Native `L^q` space on the open rectangle `Ioo a b ×ˢ Ioo c d`. -/
abbrev RectLp (a b c d : ℝ) (q : ℝ≥0∞) :=
  Lp ℝ q (rectMeasure a b c d)

/-- Ambient product `L^q(Ω) × L^q(Ω) × L^q(Ω)` carrying value and first-order partial
derivatives on the open rectangle `Ω = Ioo a b ×ˢ Ioo c d`, with its inherited maximum norm. -/
abbrev RectJet (a b c d : ℝ) (q : ℝ≥0∞) :=
  RectLp a b c d q × RectLp a b c d q × RectLp a b c d q

instance rectMeasure_isFiniteMeasure (a b c d : ℝ) :
    IsFiniteMeasure (rectMeasure a b c d) := by
  refine ⟨?_⟩
  rw [rectMeasure, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top

instance rectMeasure_isSeparable (a b c d : ℝ) :
    IsSeparable (rectMeasure a b c d) :=
  isSeparable_of_sigmaFinite (rectMeasure a b c d)

private theorem open_rect_subset_closed_rect (a b c d : ℝ) :
    Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private theorem memLp_top_rectMeasure_of_continuousOn {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    MemLp f ⊤ (rectMeasure a b c d) := by
  have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (rectMeasure a b c d) :=
    (hf.mono (open_rect_subset_closed_rect a b c d)).aestronglyMeasurable
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  refine memLp_top_of_bound hmeas C ?_
  refine ae_restrict_of_forall_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z hz => ?_
  exact hC z (open_rect_subset_closed_rect a b c d hz)

private theorem memLp_rectMeasure_of_continuousOn {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) (q : ℝ≥0∞) :
    MemLp f q (rectMeasure a b c d) :=
  (memLp_top_rectMeasure_of_continuousOn hf).mono_exponent le_top

/-! ### 2. `C¹` zero-boundary jets and the space `W^{1,q}_0(Ω)` -/

/-- The `L^q`-jet `(w, ∂_t w, ∂_x w)` of a function `w ∈ C¹([a, b] × [c, d])` on the open rectangle
`(a, b) × (c, d)` (`a < b`, `c < d`). -/
def rectC1Jet {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d)) :
    RectJet a b c d q :=
  ((memLp_rectMeasure_of_continuousOn hw.continuousOn q).toLp w,
   (memLp_rectMeasure_of_continuousOn
      (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hw).1 q).toLp
      (fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (1, 0)),
   (memLp_rectMeasure_of_continuousOn
      (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hw).2 q).toLp
      (fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (0, 1)))

private theorem rectC1Jet_fst_ae {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d)) :
    ((rectC1Jet hab hcd q hw).1 : ℝ × ℝ → ℝ) =ᵐ[rectMeasure a b c d] w :=
  MemLp.coeFn_toLp (memLp_rectMeasure_of_continuousOn hw.continuousOn q)

private theorem rectC1Jet_snd_fst_ae {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d)) :
    ((rectC1Jet hab hcd q hw).2.1 : ℝ × ℝ → ℝ) =ᵐ[rectMeasure a b c d]
      fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (1, 0) :=
  MemLp.coeFn_toLp (memLp_rectMeasure_of_continuousOn
    (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hw).1 q)

private theorem rectC1Jet_snd_snd_ae {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d)) :
    ((rectC1Jet hab hcd q hw).2.2 : ℝ × ℝ → ℝ) =ᵐ[rectMeasure a b c d]
      fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (0, 1) :=
  MemLp.coeFn_toLp (memLp_rectMeasure_of_continuousOn
    (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hw).2 q)

private theorem uniqueDiffOn_closed_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    UniqueDiffOn ℝ (Icc a b ×ˢ Icc c d) :=
  (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)

private theorem rectC1Jet_zero {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞) :
    rectC1Jet hab hcd q (w := fun _ => (0 : ℝ)) contDiffOn_const = 0 := by
  ext1
  · apply Lp.ext
    filter_upwards [rectC1Jet_fst_ae hab hcd q (w := fun _ => (0 : ℝ)) contDiffOn_const,
      Lp.coeFn_zero ℝ q (rectMeasure a b c d)] with z h1 h2
    change (rectC1Jet hab hcd q (w := fun _ => (0 : ℝ)) contDiffOn_const).1 z =
      (0 : RectLp a b c d q) z
    rw [h1, h2]
    rfl
  · ext1
    · apply Lp.ext
      filter_upwards [rectC1Jet_snd_fst_ae hab hcd q (w := fun _ => (0 : ℝ)) contDiffOn_const,
        Lp.coeFn_zero ℝ q (rectMeasure a b c d)] with z h1 h2
      change (rectC1Jet hab hcd q (w := fun _ => (0 : ℝ)) contDiffOn_const).2.1 z =
        (0 : RectLp a b c d q) z
      rw [h1, h2]
      simp
    · apply Lp.ext
      filter_upwards [rectC1Jet_snd_snd_ae hab hcd q (w := fun _ => (0 : ℝ)) contDiffOn_const,
        Lp.coeFn_zero ℝ q (rectMeasure a b c d)] with z h1 h2
      change (rectC1Jet hab hcd q (w := fun _ => (0 : ℝ)) contDiffOn_const).2.2 z =
        (0 : RectLp a b c d q) z
      rw [h1, h2]
      simp

private theorem rectC1Jet_add {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    {w₁ w₂ : ℝ × ℝ → ℝ}
    (hw₁ : ContDiffOn ℝ 1 w₁ (Icc a b ×ˢ Icc c d))
    (hw₂ : ContDiffOn ℝ 1 w₂ (Icc a b ×ˢ Icc c d)) :
    rectC1Jet hab hcd q (hw₁.add hw₂) =
      rectC1Jet hab hcd q hw₁ + rectC1Jet hab hcd q hw₂ := by
  let R := Icc a b ×ˢ Icc c d
  have huniq : UniqueDiffOn ℝ R := uniqueDiffOn_closed_rect hab hcd
  have hdiff₁ : DifferentiableOn ℝ w₁ R := hw₁.differentiableOn (by norm_num)
  have hdiff₂ : DifferentiableOn ℝ w₂ R := hw₂.differentiableOn (by norm_num)
  ext1
  · apply Lp.ext
    filter_upwards [rectC1Jet_fst_ae hab hcd q (hw₁.add hw₂),
      Lp.coeFn_add (rectC1Jet hab hcd q hw₁).1 (rectC1Jet hab hcd q hw₂).1,
      rectC1Jet_fst_ae hab hcd q hw₁,
      rectC1Jet_fst_ae hab hcd q hw₂] with z hsum hadd h1 h2
    change (rectC1Jet hab hcd q (hw₁.add hw₂)).1 z =
      ((rectC1Jet hab hcd q hw₁).1 + (rectC1Jet hab hcd q hw₂).1) z
    rw [hsum, hadd, Pi.add_apply, h1, h2]
  · ext1
    · apply Lp.ext
      filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
        rectC1Jet_snd_fst_ae hab hcd q (hw₁.add hw₂),
        Lp.coeFn_add (rectC1Jet hab hcd q hw₁).2.1 (rectC1Jet hab hcd q hw₂).2.1,
        rectC1Jet_snd_fst_ae hab hcd q hw₁,
        rectC1Jet_snd_fst_ae hab hcd q hw₂] with z hz hsum hadd h1 h2
      have hzR : z ∈ R := open_rect_subset_closed_rect a b c d hz
      change (rectC1Jet hab hcd q (hw₁.add hw₂)).2.1 z =
        ((rectC1Jet hab hcd q hw₁).2.1 + (rectC1Jet hab hcd q hw₂).2.1) z
      rw [hsum, hadd, Pi.add_apply, h1, h2]
      change fderivWithin ℝ (w₁ + w₂) R z (1, 0) =
        fderivWithin ℝ w₁ R z (1, 0) + fderivWithin ℝ w₂ R z (1, 0)
      rw [fderivWithin_add (huniq z hzR) (hdiff₁ z hzR) (hdiff₂ z hzR)]
      rfl
    · apply Lp.ext
      filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
        rectC1Jet_snd_snd_ae hab hcd q (hw₁.add hw₂),
        Lp.coeFn_add (rectC1Jet hab hcd q hw₁).2.2 (rectC1Jet hab hcd q hw₂).2.2,
        rectC1Jet_snd_snd_ae hab hcd q hw₁,
        rectC1Jet_snd_snd_ae hab hcd q hw₂] with z hz hsum hadd h1 h2
      have hzR : z ∈ R := open_rect_subset_closed_rect a b c d hz
      change (rectC1Jet hab hcd q (hw₁.add hw₂)).2.2 z =
        ((rectC1Jet hab hcd q hw₁).2.2 + (rectC1Jet hab hcd q hw₂).2.2) z
      rw [hsum, hadd, Pi.add_apply, h1, h2]
      change fderivWithin ℝ (w₁ + w₂) R z (0, 1) =
        fderivWithin ℝ w₁ R z (0, 1) + fderivWithin ℝ w₂ R z (0, 1)
      rw [fderivWithin_add (huniq z hzR) (hdiff₁ z hzR) (hdiff₂ z hzR)]
      rfl

private theorem rectC1Jet_smul {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    (r : ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d)) :
    rectC1Jet hab hcd q (hw.const_smul r) = r • rectC1Jet hab hcd q hw := by
  let R := Icc a b ×ˢ Icc c d
  have huniq : UniqueDiffOn ℝ R := uniqueDiffOn_closed_rect hab hcd
  have hdiff : DifferentiableOn ℝ w R := hw.differentiableOn (by norm_num)
  ext1
  · apply Lp.ext
    filter_upwards [rectC1Jet_fst_ae hab hcd q (hw.const_smul r),
      Lp.coeFn_smul r (rectC1Jet hab hcd q hw).1,
      rectC1Jet_fst_ae hab hcd q hw] with z hsm h1 h2
    change (rectC1Jet hab hcd q (hw.const_smul r)).1 z = (r • (rectC1Jet hab hcd q hw).1) z
    rw [hsm, h1, Pi.smul_apply, h2]
  · ext1
    · apply Lp.ext
      filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
        rectC1Jet_snd_fst_ae hab hcd q (hw.const_smul r),
        Lp.coeFn_smul r (rectC1Jet hab hcd q hw).2.1,
        rectC1Jet_snd_fst_ae hab hcd q hw] with z hz hsm h1 h2
      have hzR : z ∈ R := open_rect_subset_closed_rect a b c d hz
      change (rectC1Jet hab hcd q (hw.const_smul r)).2.1 z = (r • (rectC1Jet hab hcd q hw).2.1) z
      rw [hsm, h1, Pi.smul_apply, h2]
      change fderivWithin ℝ (r • w) R z (1, 0) = r • fderivWithin ℝ w R z (1, 0)
      rw [fderivWithin_const_smul (huniq z hzR) (hdiff z hzR)]
      rfl
    · apply Lp.ext
      filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
        rectC1Jet_snd_snd_ae hab hcd q (hw.const_smul r),
        Lp.coeFn_smul r (rectC1Jet hab hcd q hw).2.2,
        rectC1Jet_snd_snd_ae hab hcd q hw] with z hz hsm h1 h2
      have hzR : z ∈ R := open_rect_subset_closed_rect a b c d hz
      change (rectC1Jet hab hcd q (hw.const_smul r)).2.2 z = (r • (rectC1Jet hab hcd q hw).2.2) z
      rw [hsm, h1, Pi.smul_apply, h2]
      change fderivWithin ℝ (r • w) R z (0, 1) = r • fderivWithin ℝ w R z (0, 1)
      rw [fderivWithin_const_smul (huniq z hzR) (hdiff z hzR)]
      rfl

/-- The linear subspace of `L^q(Ω) × L^q(Ω) × L^q(Ω)` consisting of triples `(w, ∂_t w, ∂_x w)`
for `w ∈ C¹([a, b] × [c, d])` vanishing on `frontier ([a, b] × [c, d])`
(`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`, lines 988–998). -/
def rectC1ZeroSubmodule {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞) :
    Submodule ℝ (RectJet a b c d q) where
  carrier := {u | ∃ (w : ℝ × ℝ → ℝ) (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d)),
    (∀ z ∈ frontier (Icc a b ×ˢ Icc c d), w z = 0) ∧ u = rectC1Jet hab hcd q hw}
  zero_mem' := ⟨fun _ => 0, contDiffOn_const, fun _ _ => rfl, (rectC1Jet_zero hab hcd q).symm⟩
  add_mem' := by
    rintro _ _ ⟨w₁, hw₁, hb₁, rfl⟩ ⟨w₂, hw₂, hb₂, rfl⟩
    refine ⟨w₁ + w₂, hw₁.add hw₂, fun z hz => ?_, (rectC1Jet_add hab hcd q hw₁ hw₂).symm⟩
    simp [hb₁ z hz, hb₂ z hz]
  smul_mem' := by
    rintro r _ ⟨w, hw, hb, rfl⟩
    refine ⟨r • w, hw.const_smul r, fun z hz => ?_, (rectC1Jet_smul hab hcd q r hw).symm⟩
    simp [hb z hz]

/-- The closed submodule `W^{1,q}_0(Ω) ⊆ L^q(Ω) × L^q(Ω) × L^q(Ω)` defined as the closure of the
`C¹([a, b] × [c, d])` zero-boundary jets (`almadehRankingMeanFieldPlanning2026`, Section 3.2,
`admissible_sets`, lines 988–998). -/
def rectW1p0Submodule {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Submodule ℝ (RectJet a b c d q) :=
  (rectC1ZeroSubmodule hab hcd q).topologicalClosure

/-- **Zero-boundary Sobolev space on an open rectangle**
(`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`, lines 988–998;
Corollary 3.17, `approx_existence`, lines 1185–1193). The space `W^{1,q}_0((a, b) × (c, d))` as a
normed vector space with the maximum norm inherited from `L^q(Ω) × L^q(Ω) × L^q(Ω)`. -/
abbrev RectW1p0 {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞) [Fact (1 ≤ q)] :=
  ↥(rectW1p0Submodule hab hcd q)

/-- Embed a `C¹([a, b] × [c, d])` function vanishing on the boundary into `RectW1p0`. -/
def RectW1p0.ofC1Zero {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d))
    (hw_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), w z = 0) :
    RectW1p0 hab hcd q :=
  ⟨rectC1Jet hab hcd q hw,
    Submodule.le_topologicalClosure _ ⟨w, hw, hw_bdry, rfl⟩⟩

/-- Embed a smooth compactly supported test function `w ∈ C_c^∞((a, b) × (c, d))` into
`RectW1p0`. -/
def RectW1p0.ofCompactSupport {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw_supp : tsupport w ⊆ Ioo a b ×ˢ Ioo c d) :
    RectW1p0 hab hcd q :=
  RectW1p0.ofC1Zero hab hcd q (hw.contDiffOn.of_le (by simp)) fun z hz => by
    rw [AnalysisBase.Domains.rect_frontier_eq] at hz
    by_contra hne
    exact hz.2 (hw_supp (subset_tsupport w (Function.mem_support.mpr hne)))

/-! ### 3. Bounded value and partial-derivative maps -/

/-- The value coordinate `w ↦ w` as a bounded linear map `W^{1,q}_0(Ω) →L[ℝ] L^q(Ω)`
(`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`, lines 988–998). -/
def RectW1p0.valueMap {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    RectW1p0 hab hcd q →L[ℝ] RectLp a b c d q :=
  (ContinuousLinearMap.fst ℝ (RectLp a b c d q) (RectLp a b c d q × RectLp a b c d q)).comp
    (rectW1p0Submodule hab hcd q).subtypeL

/-- The weak first-coordinate derivative `w ↦ w_t` as a bounded linear map
`W^{1,q}_0(Ω) →L[ℝ] L^q(Ω)` (`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`,
lines 988–998). -/
def RectW1p0.derivFstMap {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    RectW1p0 hab hcd q →L[ℝ] RectLp a b c d q :=
  ((ContinuousLinearMap.fst ℝ (RectLp a b c d q) (RectLp a b c d q)).comp
    (ContinuousLinearMap.snd ℝ (RectLp a b c d q) (RectLp a b c d q × RectLp a b c d q))).comp
      (rectW1p0Submodule hab hcd q).subtypeL

/-- The weak second-coordinate derivative `w ↦ w_x` as a bounded linear map
`W^{1,q}_0(Ω) →L[ℝ] L^q(Ω)` (`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`,
lines 988–998). -/
def RectW1p0.derivSndMap {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    RectW1p0 hab hcd q →L[ℝ] RectLp a b c d q :=
  ((ContinuousLinearMap.snd ℝ (RectLp a b c d q) (RectLp a b c d q)).comp
    (ContinuousLinearMap.snd ℝ (RectLp a b c d q) (RectLp a b c d q × RectLp a b c d q))).comp
      (rectW1p0Submodule hab hcd q).subtypeL

@[simp]
theorem RectW1p0.valueMap_apply {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    RectW1p0.valueMap hab hcd q u = u.1.1 :=
  rfl

@[simp]
theorem RectW1p0.derivFstMap_apply {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    RectW1p0.derivFstMap hab hcd q u = u.1.2.1 :=
  rfl

@[simp]
theorem RectW1p0.derivSndMap_apply {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    RectW1p0.derivSndMap hab hcd q u = u.1.2.2 :=
  rfl

theorem RectW1p0.norm_valueMap_le {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ‖RectW1p0.valueMap hab hcd q u‖ ≤ ‖u‖ :=
  norm_fst_le u.1

theorem RectW1p0.norm_derivFstMap_le {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ‖RectW1p0.derivFstMap hab hcd q u‖ ≤ ‖u‖ :=
  (norm_fst_le u.1.2).trans (norm_snd_le u.1)

theorem RectW1p0.norm_derivSndMap_le {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ‖RectW1p0.derivSndMap hab hcd q u‖ ≤ ‖u‖ :=
  (norm_snd_le u.1.2).trans (norm_snd_le u.1)

/-! ### 4. Equivalence with the `q`-power Sobolev norm -/

/-- The `q`-power norm `(‖w‖_q^q + ‖w_t‖_q^q + ‖w_x‖_q^q)^{1/q}` on `RectW1p0`
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.15, `Coercivity theorem`, lines 1159–1160). -/
def RectW1p0.qNorm {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : RectW1p0 hab hcd q) : ℝ :=
  (‖RectW1p0.valueMap hab hcd q u‖ ^ q.toReal +
    ‖RectW1p0.derivFstMap hab hcd q u‖ ^ q.toReal +
    ‖RectW1p0.derivSndMap hab hcd q u‖ ^ q.toReal) ^ (1 / q.toReal)

/-- **Lower bound for the `q`-power norm** (`almadehRankingMeanFieldPlanning2026`, Proposition 3.15,
`Coercivity theorem`, lines 1159–1160). For `1 ≤ q < ∞`, the inherited product norm is bounded
above by `(‖w‖_q^q + ‖w_t‖_q^q + ‖w_x‖_q^q)^{1/q}`. -/
theorem RectW1p0.norm_le_qNorm {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (u : RectW1p0 hab hcd q) :
    ‖u‖ ≤ u.qNorm := by
  have hqr_pos : 0 < q.toReal := by
    have h1 : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
    linarith
  have h0 : 0 ≤ ‖u.1.1‖ ^ q.toReal := Real.rpow_nonneg (norm_nonneg _) _
  have h1 : 0 ≤ ‖u.1.2.1‖ ^ q.toReal := Real.rpow_nonneg (norm_nonneg _) _
  have h2 : 0 ≤ ‖u.1.2.2‖ ^ q.toReal := Real.rpow_nonneg (norm_nonneg _) _
  have hle : ∀ x : ℝ, 0 ≤ x → x ^ q.toReal ≤
      ‖u.1.1‖ ^ q.toReal + ‖u.1.2.1‖ ^ q.toReal + ‖u.1.2.2‖ ^ q.toReal → x ≤ u.qNorm := by
    intro x hx hxp
    calc x = (x ^ q.toReal) ^ (1 / q.toReal) := by
          rw [← Real.rpow_mul hx, mul_one_div_cancel hqr_pos.ne', Real.rpow_one]
      _ ≤ u.qNorm := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hxp (by positivity)
  change max ‖u.1.1‖ (max ‖u.1.2.1‖ ‖u.1.2.2‖) ≤ u.qNorm
  refine max_le ?_ (max_le ?_ ?_)
  · exact hle _ (norm_nonneg _) (by linarith)
  · exact hle _ (norm_nonneg _) (by linarith)
  · exact hle _ (norm_nonneg _) (by linarith)

/-- **Upper bound for the `q`-power norm** (`almadehRankingMeanFieldPlanning2026`, Proposition 3.15,
`Coercivity theorem`, lines 1159–1160). For `1 ≤ q < ∞`,
`(‖w‖_q^q + ‖w_t‖_q^q + ‖w_x‖_q^q)^{1/q} ≤ 3^{1/q} ‖u‖`. -/
theorem RectW1p0.qNorm_le_mul_norm {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (u : RectW1p0 hab hcd q) :
    u.qNorm ≤ (3 : ℝ) ^ (1 / q.toReal) * ‖u‖ := by
  have hqr_pos : 0 < q.toReal := by
    have h1 : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
    linarith
  have hv : ‖u.1.1‖ ^ q.toReal ≤ ‖u‖ ^ q.toReal :=
    Real.rpow_le_rpow (norm_nonneg _) (RectW1p0.norm_valueMap_le u) hqr_pos.le
  have ht : ‖u.1.2.1‖ ^ q.toReal ≤ ‖u‖ ^ q.toReal :=
    Real.rpow_le_rpow (norm_nonneg _) (RectW1p0.norm_derivFstMap_le u) hqr_pos.le
  have hx : ‖u.1.2.2‖ ^ q.toReal ≤ ‖u‖ ^ q.toReal :=
    Real.rpow_le_rpow (norm_nonneg _) (RectW1p0.norm_derivSndMap_le u) hqr_pos.le
  have hsum : ‖u.1.1‖ ^ q.toReal + ‖u.1.2.1‖ ^ q.toReal + ‖u.1.2.2‖ ^ q.toReal ≤
      3 * ‖u‖ ^ q.toReal := by linarith
  have hnonneg : 0 ≤ ‖u.1.1‖ ^ q.toReal + ‖u.1.2.1‖ ^ q.toReal + ‖u.1.2.2‖ ^ q.toReal := by
    positivity
  calc u.qNorm
      ≤ (3 * ‖u‖ ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow hnonneg hsum (by positivity)
    _ = (3 : ℝ) ^ (1 / q.toReal) * (‖u‖ ^ q.toReal) ^ (1 / q.toReal) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (3 : ℝ) ^ (1 / q.toReal) * ‖u‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hqr_pos.ne', Real.rpow_one]

/-! ### 5. Zero-trace integration by parts and injectivity of the value map -/

private def rectTestPairing {a b c d : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (ψ : ℝ × ℝ → ℝ) (hψ : MemLp ψ ⊤ (rectMeasure a b c d)) :
    RectLp a b c d q →L[ℝ] ℝ := by
  let q' := ENNReal.conjExponent q
  have : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (rectMeasure a b c d) q q').flip
    ((hψ.mono_exponent le_top).toLp ψ)

private theorem rectTestPairing_apply {a b c d : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (ψ : ℝ × ℝ → ℝ) (hψ : MemLp ψ ⊤ (rectMeasure a b c d)) (f : RectLp a b c d q) :
    rectTestPairing (q := q) ψ hψ f = ∫ z in Ioo a b ×ˢ Ioo c d, f z * ψ z := by
  have : Fact (1 ≤ ENNReal.conjExponent q) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
  dsimp [rectTestPairing]
  rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
  exact integral_congr_ae ((ae_eq_refl f).mul (MemLp.coeFn_toLp _))

private theorem integrableOn_lp_mul_continuousOn {a b c d : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : RectLp a b c d q) {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => f z * ψ z) (Ioo a b ×ˢ Ioo c d) volume := by
  have hf1 : Integrable f (rectMeasure a b c d) := (Lp.memLp f).integrable (Fact.out : 1 ≤ q)
  have hψtop : MemLp ψ ⊤ (rectMeasure a b c d) := memLp_top_rectMeasure_of_continuousOn hψ
  exact ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
    (memLp_one_iff_integrable.mpr hf1) hψtop).integrable le_rfl

/-- **Zero-trace integration by parts in the first variable on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`, lines 988–998;
Lemma 3.8, `lem:limit_bv`, lines 943–954). For every `u ∈ W^{1,q}_0((a, b) × (c, d))` (`1 ≤ q ≤ ∞`)
and every `ζ ∈ C¹([a, b] × [c, d])` (not required to vanish on the boundary), both products
`u_t * ζ` and `u * ζ_t` are integrable on `(a, b) × (c, d)` and
`∫ u_t * ζ = -∫ u * ζ_t`. -/
theorem RectW1p0.ibp_fst {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : RectW1p0 hab hcd q) {ζ : ℝ × ℝ → ℝ}
    (hζ : ContDiffOn ℝ 1 ζ (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => (RectW1p0.derivFstMap hab hcd q u) z * ζ z)
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => (RectW1p0.valueMap hab hcd q u) z *
          fderivWithin ℝ ζ (Icc a b ×ˢ Icc c d) z (1, 0))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, (RectW1p0.derivFstMap hab hcd q u) z * ζ z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            (RectW1p0.valueMap hab hcd q u) z *
              fderivWithin ℝ ζ (Icc a b ×ˢ Icc c d) z (1, 0)) := by
  let R := Icc a b ×ˢ Icc c d
  let ζt := fun z => fderivWithin ℝ ζ R z (1, 0)
  have hζt_cont : ContinuousOn ζt R :=
    (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hζ).1
  refine ⟨integrableOn_lp_mul_continuousOn _ hζ.continuousOn,
    integrableOn_lp_mul_continuousOn _ hζt_cont, ?_⟩
  let L : RectJet a b c d q →L[ℝ] ℝ :=
    (rectTestPairing (q := q) ζ (memLp_top_rectMeasure_of_continuousOn hζ.continuousOn)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
      (rectTestPairing (q := q) ζt (memLp_top_rectMeasure_of_continuousOn hζt_cont)).comp
        (ContinuousLinearMap.fst ℝ _ _)
  have hle : rectW1p0Submodule hab hcd q ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal (s := rectC1ZeroSubmodule hab hcd q)
      (t := L.ker) ?_ L.isClosed_ker
    rintro _ ⟨w, hw, hw_bdry, rfl⟩
    change L (rectC1Jet hab hcd q hw) = 0
    simp only [L, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', rectTestPairing_apply]
    have h1 : (∫ z in Ioo a b ×ˢ Ioo c d, (rectC1Jet hab hcd q hw).2.1 z * ζ z) =
        ∫ z in Ioo a b ×ˢ Ioo c d, fderivWithin ℝ w R z (1, 0) * ζ z :=
      integral_congr_ae ((rectC1Jet_snd_fst_ae hab hcd q hw).mul (ae_eq_refl ζ))
    have h2 : (∫ z in Ioo a b ×ˢ Ioo c d, (rectC1Jet hab hcd q hw).1 z * ζt z) =
        ∫ z in Ioo a b ×ˢ Ioo c d, w z * ζt z :=
      integral_congr_ae ((rectC1Jet_fst_ae hab hcd q hw).mul (ae_eq_refl ζt))
    rw [h1, h2]
    obtain ⟨-, -, hibp⟩ := AnalysisBase.Domains.rect_ibp_zero_boundary_fst hab hcd hζ hw hw_bdry
    have hcomm1 : (∫ z in Ioo a b ×ˢ Ioo c d, fderivWithin ℝ w R z (1, 0) * ζ z) =
        ∫ z in Ioo a b ×ˢ Ioo c d, ζ z * fderivWithin ℝ w R z (1, 0) :=
      setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => mul_comm _ _
    have hcomm2 : (∫ z in Ioo a b ×ˢ Ioo c d, w z * ζt z) =
        ∫ z in Ioo a b ×ˢ Ioo c d, ζt z * w z :=
      setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => mul_comm _ _
    rw [hcomm1, hcomm2]
    linarith
  have hu_ker : L u.1 = 0 := hle u.2
  simp only [L, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', rectTestPairing_apply] at hu_ker
  exact eq_neg_of_add_eq_zero_left hu_ker

/-- **Zero-trace integration by parts in the second variable on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`, lines 988–998;
Lemma 3.8, `lem:limit_bv`, lines 943–954). For every `u ∈ W^{1,q}_0((a, b) × (c, d))` (`1 ≤ q ≤ ∞`)
and every `ζ ∈ C¹([a, b] × [c, d])` (not required to vanish on the boundary), both products
`u_x * ζ` and `u * ζ_x` are integrable on `(a, b) × (c, d)` and
`∫ u_x * ζ = -∫ u * ζ_x`. -/
theorem RectW1p0.ibp_snd {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : RectW1p0 hab hcd q) {ζ : ℝ × ℝ → ℝ}
    (hζ : ContDiffOn ℝ 1 ζ (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => (RectW1p0.derivSndMap hab hcd q u) z * ζ z)
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => (RectW1p0.valueMap hab hcd q u) z *
          fderivWithin ℝ ζ (Icc a b ×ˢ Icc c d) z (0, 1))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, (RectW1p0.derivSndMap hab hcd q u) z * ζ z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            (RectW1p0.valueMap hab hcd q u) z *
              fderivWithin ℝ ζ (Icc a b ×ˢ Icc c d) z (0, 1)) := by
  let R := Icc a b ×ˢ Icc c d
  let ζx := fun z => fderivWithin ℝ ζ R z (0, 1)
  have hζx_cont : ContinuousOn ζx R :=
    (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hζ).2
  refine ⟨integrableOn_lp_mul_continuousOn _ hζ.continuousOn,
    integrableOn_lp_mul_continuousOn _ hζx_cont, ?_⟩
  let L : RectJet a b c d q →L[ℝ] ℝ :=
    (rectTestPairing (q := q) ζ (memLp_top_rectMeasure_of_continuousOn hζ.continuousOn)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
      (rectTestPairing (q := q) ζx (memLp_top_rectMeasure_of_continuousOn hζx_cont)).comp
        (ContinuousLinearMap.fst ℝ _ _)
  have hle : rectW1p0Submodule hab hcd q ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal (s := rectC1ZeroSubmodule hab hcd q)
      (t := L.ker) ?_ L.isClosed_ker
    rintro _ ⟨w, hw, hw_bdry, rfl⟩
    change L (rectC1Jet hab hcd q hw) = 0
    simp only [L, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', rectTestPairing_apply]
    have h1 : (∫ z in Ioo a b ×ˢ Ioo c d, (rectC1Jet hab hcd q hw).2.2 z * ζ z) =
        ∫ z in Ioo a b ×ˢ Ioo c d, fderivWithin ℝ w R z (0, 1) * ζ z :=
      integral_congr_ae ((rectC1Jet_snd_snd_ae hab hcd q hw).mul (ae_eq_refl ζ))
    have h2 : (∫ z in Ioo a b ×ˢ Ioo c d, (rectC1Jet hab hcd q hw).1 z * ζx z) =
        ∫ z in Ioo a b ×ˢ Ioo c d, w z * ζx z :=
      integral_congr_ae ((rectC1Jet_fst_ae hab hcd q hw).mul (ae_eq_refl ζx))
    rw [h1, h2]
    obtain ⟨-, -, hibp⟩ := AnalysisBase.Domains.rect_ibp_zero_boundary_snd hab hcd hζ hw hw_bdry
    have hcomm1 : (∫ z in Ioo a b ×ˢ Ioo c d, fderivWithin ℝ w R z (0, 1) * ζ z) =
        ∫ z in Ioo a b ×ˢ Ioo c d, ζ z * fderivWithin ℝ w R z (0, 1) :=
      setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => mul_comm _ _
    have hcomm2 : (∫ z in Ioo a b ×ˢ Ioo c d, w z * ζx z) =
        ∫ z in Ioo a b ×ˢ Ioo c d, ζx z * w z :=
      setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => mul_comm _ _
    rw [hcomm1, hcomm2]
    linarith
  have hu_ker : L u.1 = 0 := hle u.2
  simp only [L, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', rectTestPairing_apply] at hu_ker
  exact eq_neg_of_add_eq_zero_left hu_ker

/-- **Injectivity of the value map on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Section 3.2, `admissible_sets`, lines 988–998). An element
of `W^{1,q}_0((a, b) × (c, d))` (`1 ≤ q ≤ ∞`) is uniquely determined by its `L^q` value
coordinate. -/
theorem RectW1p0.valueMap_injective {a b c d : ℝ} (hab : a < b) (hcd : c < d) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] :
    Function.Injective (RectW1p0.valueMap hab hcd q) := by
  have hopen : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  intro u v huv
  have hval : u.1.1 = v.1.1 := huv
  apply Subtype.ext
  ext1
  · exact hval
  · ext1
    · apply Lp.ext
      rw [← sub_ae_eq_zero]
      have hsub_int : Integrable (fun z => u.1.2.1 z - v.1.2.1 z) (rectMeasure a b c d) :=
        ((Lp.memLp u.1.2.1).integrable (Fact.out : 1 ≤ q)).sub
          ((Lp.memLp v.1.2.1).integrable (Fact.out : 1 ≤ q))
      have hz := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hopen
        (hsub_int.locallyIntegrable.locallyIntegrableOn _)
        fun ζ hζ_smooth _ _ => by
          have hζ1 : ContDiffOn ℝ 1 ζ (Icc a b ×ˢ Icc c d) :=
            hζ_smooth.contDiffOn.of_le (by simp)
          obtain ⟨hu_int, -, hu_eq⟩ := RectW1p0.ibp_fst u hζ1
          obtain ⟨hv_int, -, hv_eq⟩ := RectW1p0.ibp_fst v hζ1
          simp only [RectW1p0.derivFstMap_apply, RectW1p0.valueMap_apply]
            at hu_int hv_int hu_eq hv_eq
          change (∫ z in Ioo a b ×ˢ Ioo c d, ζ z • (u.1.2.1 z - v.1.2.1 z)) = 0
          have hcomm : (∫ z in Ioo a b ×ˢ Ioo c d, ζ z • (u.1.2.1 z - v.1.2.1 z)) =
              (∫ z in Ioo a b ×ˢ Ioo c d, u.1.2.1 z * ζ z) -
                ∫ z in Ioo a b ×ˢ Ioo c d, v.1.2.1 z * ζ z := by
            rw [← integral_sub hu_int hv_int]
            refine setIntegral_congr_fun hopen.measurableSet fun z _ => ?_
            simp [smul_eq_mul]
            ring
          rw [hcomm, hu_eq, hv_eq]
          simp [hval]
      filter_upwards [hz, ae_restrict_mem hopen.measurableSet] with z hzz hz_mem
      exact hzz hz_mem
    · apply Lp.ext
      rw [← sub_ae_eq_zero]
      have hsub_int : Integrable (fun z => u.1.2.2 z - v.1.2.2 z) (rectMeasure a b c d) :=
        ((Lp.memLp u.1.2.2).integrable (Fact.out : 1 ≤ q)).sub
          ((Lp.memLp v.1.2.2).integrable (Fact.out : 1 ≤ q))
      have hz := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hopen
        (hsub_int.locallyIntegrable.locallyIntegrableOn _)
        fun ζ hζ_smooth _ _ => by
          have hζ1 : ContDiffOn ℝ 1 ζ (Icc a b ×ˢ Icc c d) :=
            hζ_smooth.contDiffOn.of_le (by simp)
          obtain ⟨hu_int, -, hu_eq⟩ := RectW1p0.ibp_snd u hζ1
          obtain ⟨hv_int, -, hv_eq⟩ := RectW1p0.ibp_snd v hζ1
          simp only [RectW1p0.derivSndMap_apply, RectW1p0.valueMap_apply]
            at hu_int hv_int hu_eq hv_eq
          change (∫ z in Ioo a b ×ˢ Ioo c d, ζ z • (u.1.2.2 z - v.1.2.2 z)) = 0
          have hcomm : (∫ z in Ioo a b ×ˢ Ioo c d, ζ z • (u.1.2.2 z - v.1.2.2 z)) =
              (∫ z in Ioo a b ×ˢ Ioo c d, u.1.2.2 z * ζ z) -
                ∫ z in Ioo a b ×ˢ Ioo c d, v.1.2.2 z * ζ z := by
            rw [← integral_sub hu_int hv_int]
            refine setIntegral_congr_fun hopen.measurableSet fun z _ => ?_
            simp [smul_eq_mul]
            ring
          rw [hcomm, hu_eq, hv_eq]
          simp [hval]
      filter_upwards [hz, ae_restrict_mem hopen.measurableSet] with z hzz hz_mem
      exact hzz hz_mem

/-! ### 6. Vanishing self-pairing for `q ≥ 2` -/

private def rectLpToL2 {a b c d : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) :
    RectLp a b c d q →L[ℝ] RectLp a b c d 2 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let μ := rectMeasure a b c d
  let toFun : RectLp a b c d q → RectLp a b c d 2 :=
    fun f => ((Lp.memLp f).mono_exponent hq).toLp f
  have hadd : ∀ f g : RectLp a b c d q, toFun (f + g) = toFun f + toFun g := by
    intro f g
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent hq),
      Lp.coeFn_add f g, Lp.coeFn_add (toFun f) (toFun g),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hq),
      MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent hq)] with z h1 h2 h3 h4 h5
    dsimp only [toFun] at h3 ⊢
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
  have hsmul : ∀ (r : ℝ) (f : RectLp a b c d q), toFun (r • f) = r • toFun f := by
    intro r f
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (r • f)).mono_exponent hq),
      Lp.coeFn_smul r f, Lp.coeFn_smul r (toFun f),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hq)] with z h1 h2 h3 h4
    dsimp only [toFun] at h3 ⊢
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]
  let L : RectLp a b c d q →ₗ[ℝ] RectLp a b c d 2 :=
    { toFun := toFun
      map_add' := hadd
      map_smul' := hsmul }
  refine L.mkContinuous ((μ Set.univ).toReal ^ (1 / (2 : ℝ) - 1 / q.toReal)) fun f => ?_
  change ‖((Lp.memLp f).mono_exponent hq).toLp f‖ ≤ _
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hq))]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (Lp.aestronglyMeasurable f)
  have hfin_rhs : eLpNorm f q μ ≠ ⊤ := (Lp.memLp f).eLpNorm_lt_top.ne
  have hfin_meas : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hsub_nonneg : 0 ≤ 1 / (2 : ℝ) - 1 / q.toReal := by
    by_cases hqtop : q = ⊤
    · subst hqtop
      norm_num
    · have h2le : (2 : ℝ) ≤ q.toReal := by
        simpa using ENNReal.toReal_mono hqtop hq
      have hdiv : 1 / q.toReal ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) h2le
      linarith
  have hpow_ne_top : μ Set.univ ^ (1 / (2 : ℝ) - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hsub_nonneg hfin_meas
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_rhs hpow_ne_top) hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htoReal
  simpa [mul_comm] using htoReal

private theorem rectLpToL2_ae_eq {a b c d : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q)
    (f : RectLp a b c d q) :
    (rectLpToL2 hq f : ℝ × ℝ → ℝ) =ᵐ[rectMeasure a b c d] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hq)

private theorem integrableOn_lp_mul_lp_of_two_le {a b c d : ℝ} {q : ℝ≥0∞} (hq : 2 ≤ q)
    (f g : RectLp a b c d q) :
    IntegrableOn (fun z => f z * g z) (Ioo a b ×ˢ Ioo c d) volume :=
  ((Lp.memLp f).mono_exponent hq).integrable_mul ((Lp.memLp g).mono_exponent hq)

private theorem continuous_l2_self_pairing {a b c d : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q)
    (P Q : RectJet a b c d q →L[ℝ] RectLp a b c d q) :
    Continuous (fun u : RectJet a b c d q =>
      ∫ z in Ioo a b ×ˢ Ioo c d, P u z * Q u z) := by
  have hcont : Continuous (fun u : RectJet a b c d q =>
      inner ℝ (rectLpToL2 hq (P u)) (rectLpToL2 hq (Q u))) :=
    continuous_inner.comp
      (((rectLpToL2 hq).comp P).continuous.prodMk ((rectLpToL2 hq).comp Q).continuous)
  refine hcont.congr fun u => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rectLpToL2_ae_eq hq (P u), rectLpToL2_ae_eq hq (Q u)] with z hP hQ
  simp [hP, hQ, mul_comm]

/-- **Vanishing self-pairing in the second variable on `W^{1,q}_0(Ω)` for `q ≥ 2`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.14, `Monotonicity theorem`, lines 1136–1142).
For every `q ≥ 2` and `u ∈ W^{1,q}_0((a, b) × (c, d))`, the product `u_x * u` is integrable on
`(a, b) × (c, d)` and `∫ u_x * u = 0`. This is the identity behind monotonicity of the ranking
operator `𝒜_g`. -/
theorem RectW1p0.integral_derivSnd_mul_value_eq_zero {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (u : RectW1p0 hab hcd q) :
    IntegrableOn (fun z => (RectW1p0.derivSndMap hab hcd q u) z *
        (RectW1p0.valueMap hab hcd q u) z) (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d,
          (RectW1p0.derivSndMap hab hcd q u) z *
            (RectW1p0.valueMap hab hcd q u) z) = 0 := by
  refine ⟨integrableOn_lp_mul_lp_of_two_le hq _ _, ?_⟩
  let P : RectJet a b c d q →L[ℝ] RectLp a b c d q :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let Q : RectJet a b c d q →L[ℝ] RectLp a b c d q := ContinuousLinearMap.fst ℝ _ _
  let Φ : RectJet a b c d q → ℝ := fun v => ∫ z in Ioo a b ×ˢ Ioo c d, P v z * Q v z
  have hΦ_cont : Continuous Φ := continuous_l2_self_pairing hq P Q
  have hclosed : IsClosed (Φ ⁻¹' {(0 : ℝ)}) := isClosed_singleton.preimage hΦ_cont
  have hsub : (rectC1ZeroSubmodule hab hcd q : Set (RectJet a b c d q)) ⊆ Φ ⁻¹' {(0 : ℝ)} := by
    rintro _ ⟨w, hw, hw_bdry, rfl⟩
    change (∫ z in Ioo a b ×ˢ Ioo c d,
      (rectC1Jet hab hcd q hw).2.2 z * (rectC1Jet hab hcd q hw).1 z) = 0
    have hcongr : (∫ z in Ioo a b ×ˢ Ioo c d,
        (rectC1Jet hab hcd q hw).2.2 z * (rectC1Jet hab hcd q hw).1 z) =
        ∫ z in Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (0, 1) * w z :=
      integral_congr_ae ((rectC1Jet_snd_snd_ae hab hcd q hw).mul (rectC1Jet_fst_ae hab hcd q hw))
    rw [hcongr]
    exact (AnalysisBase.Domains.rect_ibp_self_snd hab hcd hw hw_bdry).2
  exact closure_minimal hsub hclosed u.2

/-- **Vanishing self-pairing in the first variable on `W^{1,q}_0(Ω)` for `q ≥ 2`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.14, `Monotonicity theorem`, lines 1136–1142).
First-coordinate counterpart of `RectW1p0.integral_derivSnd_mul_value_eq_zero`: for `q ≥ 2` and
`u ∈ W^{1,q}_0((a, b) × (c, d))`, `u_t * u` is integrable on `(a, b) × (c, d)` and
`∫ u_t * u = 0`. -/
theorem RectW1p0.integral_derivFst_mul_value_eq_zero {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (u : RectW1p0 hab hcd q) :
    IntegrableOn (fun z => (RectW1p0.derivFstMap hab hcd q u) z *
        (RectW1p0.valueMap hab hcd q u) z) (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d,
          (RectW1p0.derivFstMap hab hcd q u) z *
            (RectW1p0.valueMap hab hcd q u) z) = 0 := by
  refine ⟨integrableOn_lp_mul_lp_of_two_le hq _ _, ?_⟩
  let P : RectJet a b c d q →L[ℝ] RectLp a b c d q :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let Q : RectJet a b c d q →L[ℝ] RectLp a b c d q := ContinuousLinearMap.fst ℝ _ _
  let Φ : RectJet a b c d q → ℝ := fun v => ∫ z in Ioo a b ×ˢ Ioo c d, P v z * Q v z
  have hΦ_cont : Continuous Φ := continuous_l2_self_pairing hq P Q
  have hclosed : IsClosed (Φ ⁻¹' {(0 : ℝ)}) := isClosed_singleton.preimage hΦ_cont
  have hsub : (rectC1ZeroSubmodule hab hcd q : Set (RectJet a b c d q)) ⊆ Φ ⁻¹' {(0 : ℝ)} := by
    rintro _ ⟨w, hw, hw_bdry, rfl⟩
    change (∫ z in Ioo a b ×ˢ Ioo c d,
      (rectC1Jet hab hcd q hw).2.1 z * (rectC1Jet hab hcd q hw).1 z) = 0
    have hcongr : (∫ z in Ioo a b ×ˢ Ioo c d,
        (rectC1Jet hab hcd q hw).2.1 z * (rectC1Jet hab hcd q hw).1 z) =
        ∫ z in Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (1, 0) * w z :=
      integral_congr_ae ((rectC1Jet_snd_fst_ae hab hcd q hw).mul (rectC1Jet_fst_ae hab hcd q hw))
    rw [hcongr]
    exact (AnalysisBase.Domains.rect_ibp_self_fst hab hcd hw hw_bdry).2
  exact closure_minimal hsub hclosed u.2

end
end AnalysisBase.Sobolev
