/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.RectangleZero
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential

/-!
# The admissible sets `S⁺` and `M₀⁺` of the regularized problem

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, `admissible_sets`
(lines 991-996) and Proposition 3.10 (lines 1000-1019).

* `admissibleSet T hT q m₀ mT` is `M₀⁺ = {w ∈ W^{1,q}_0(Ω) : w_x + φ⁰_x ≥ 0 a.e.}`, inside the
  library's `RectW1p0` on `Ω = (0,T) × (0,1)`.
* `admissibleSet_nonempty`, `isClosed_admissibleSet`, `convex_admissibleSet`: Proposition 3.10.
* `SPlus T m₀ mT` is `S⁺ ⊂ C¹(Ω̄)` as a set of functions;
  `isTestPotential_iff_sub_phi0_mem_SPlus` says `η` is a test potential iff `η - φ⁰ ∈ S⁺`;
  `SPlus.toW` embeds `S⁺` in `W^{1,q}_0` and `SPlus.toW_mem_admissibleSet` shows the image lies in
  `M₀⁺`.

The exponent `q : ℝ≥0∞` is any exponent with `1 ≤ q`; the paper's `l + 1 ≤ q` is not needed here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev
open scoped ENNReal

namespace RankingMFPChallenge.Existence

/-! ## 1. Calculus on `Ω̄` -/

theorem frontier_closedRect (T : ℝ) : frontier (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) = boundaryRect T :=
  AnalysisBase.Domains.rect_frontier_eq 0 T 0 1

theorem partialX_add {T : ℝ} (hT : 0 < T) {f g : SpaceTime → ℝ}
    (hf : ContDiffOn ℝ 1 f (closedRect T)) (hg : ContDiffOn ℝ 1 g (closedRect T))
    {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialX T (f + g) z = partialX T f z + partialX T g z := by
  unfold partialX
  rw [fderivWithin_add (uniqueDiffOn_closedRect_of_pos hT z hz)
    ((hf.differentiableOn one_ne_zero) z hz) ((hg.differentiableOn one_ne_zero) z hz)]
  rfl

theorem partialX_sub {T : ℝ} (hT : 0 < T) {f g : SpaceTime → ℝ}
    (hf : ContDiffOn ℝ 1 f (closedRect T)) (hg : ContDiffOn ℝ 1 g (closedRect T))
    {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialX T (f - g) z = partialX T f z - partialX T g z := by
  unfold partialX
  rw [fderivWithin_sub (uniqueDiffOn_closedRect_of_pos hT z hz)
    ((hf.differentiableOn one_ne_zero) z hz) ((hg.differentiableOn one_ne_zero) z hz)]
  rfl

/-- `φ⁰_x` is continuous on `Ω̄`. -/
theorem continuousOn_partialX_phi0 {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) :
    ContinuousOn (partialX T (phi0 T m₀ mT)) (closedRect T) :=
  (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1)
    ((contDiffOn_phi0 (T := T) hdata).of_le (by norm_num))).2

/-- `φ⁰_x ∈ L^q(Ω)`. -/
theorem memLp_partialX_phi0 {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) (q : ℝ≥0∞) :
    MemLp (partialX T (phi0 T m₀ mT)) q (rectMeasure 0 T 0 1) := by
  have hc := continuousOn_partialX_phi0 hT hdata
  have hcomp : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hmeas : AEStronglyMeasurable (partialX T (phi0 T m₀ mT)) (rectMeasure 0 T 0 1) :=
    (hc.mono hsub).aestronglyMeasurable hopen
  refine (memLp_top_of_bound hmeas C ?_).mono_exponent le_top
  exact ae_restrict_of_forall_mem hopen fun z hz => hC z (hsub hz)

/-- `φ⁰_x` as an element of `L^q(Ω)`. -/
def phi0X {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ} (hdata : HypothesisData m₀ mT) (q : ℝ≥0∞) :
    Lp ℝ q (rectMeasure 0 T 0 1) :=
  (memLp_partialX_phi0 hT hdata q).toLp _

/-! ## 2. The set `M₀⁺` and Proposition 3.10 -/

/-- The space `W^{1,q}_0(Ω)` on `Ω = (0,T) × (0,1)`. -/
abbrev W {T : ℝ} (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] :=
  RectW1p0 hT (zero_lt_one : (0 : ℝ) < 1) q

/-- `M₀⁺ = {w ∈ W^{1,q}_0(Ω) : w_x + φ⁰_x ≥ 0 a.e.}` (`admissible_sets`, lines 991-996). -/
def admissibleSet (T : ℝ) (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m₀ mT : ℝ → ℝ) :
    Set (W hT q) :=
  {w | ∀ᵐ z ∂(rectMeasure 0 T 0 1),
    0 ≤ (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) q w : SpaceTime → ℝ) z +
      partialX T (phi0 T m₀ mT) z}

/-- `M₀⁺` is nonempty: it contains `0`, since `φ⁰_x > 0` (Proposition 3.10, line 1000). -/
theorem zero_mem_admissibleSet {T : ℝ} (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {m₀ mT : ℝ → ℝ} (hdata : HypothesisData m₀ mT) :
    (0 : W hT q) ∈ admissibleSet T hT q m₀ mT := by
  have h0 : (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) q (0 : W hT q) :
      SpaceTime → ℝ) =ᵐ[rectMeasure 0 T 0 1] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ q _
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hpos : ∀ᵐ z ∂(rectMeasure 0 T 0 1), 0 < partialX T (phi0 T m₀ mT) z :=
    ae_restrict_of_forall_mem hopen fun z hz =>
      partialX_phi0_pos hT hdata (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hz)
  filter_upwards [h0, hpos] with z h1 h2
  rw [h1]; simpa using h2.le

theorem admissibleSet_nonempty {T : ℝ} (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {m₀ mT : ℝ → ℝ} (hdata : HypothesisData m₀ mT) :
    (admissibleSet T hT q m₀ mT).Nonempty :=
  ⟨0, zero_mem_admissibleSet hT q hdata⟩

/-- `M₀⁺` is the preimage of the closed cone `{f ≥ 0}` of `L^q(Ω)` under the continuous affine map
`w ↦ w_x + φ⁰_x`. -/
theorem admissibleSet_eq_preimage {T : ℝ} (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {m₀ mT : ℝ → ℝ} (hdata : HypothesisData m₀ mT) :
    admissibleSet T hT q m₀ mT =
      {w | (0 : Lp ℝ q (rectMeasure 0 T 0 1)) ≤
        RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) q w + phi0X hT hdata q} := by
  ext w
  simp only [admissibleSet, mem_ofPred_eq]
  rw [← Lp.coeFn_nonneg]
  refine eventually_congr ?_
  filter_upwards [Lp.coeFn_add (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) q w)
    (phi0X hT hdata q), MemLp.coeFn_toLp (memLp_partialX_phi0 hT hdata q)] with z h1 h2
  rw [h1]
  simp only [Pi.zero_apply, Pi.add_apply]
  rw [show (phi0X hT hdata q : SpaceTime → ℝ) z = partialX T (phi0 T m₀ mT) z from h2]

/-- `M₀⁺` is closed (Proposition 3.10, line 1000). The paper extracts an a.e. convergent
subsequence; here that step is Mathlib's closedness of the nonnegative cone of `L^q`. -/
theorem isClosed_admissibleSet {T : ℝ} (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {m₀ mT : ℝ → ℝ} (hdata : HypothesisData m₀ mT) :
    IsClosed (admissibleSet T hT q m₀ mT) := by
  rw [admissibleSet_eq_preimage hT q hdata]
  exact isClosed_le continuous_const
    ((RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) q).continuous.add continuous_const)

/-- `M₀⁺` is convex (Proposition 3.10, line 1000). -/
theorem convex_admissibleSet (T : ℝ) (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m₀ mT : ℝ → ℝ) :
    Convex ℝ (admissibleSet T hT q m₀ mT) := by
  intro w₁ h₁ w₂ h₂ a b ha hb hab
  simp only [admissibleSet, mem_ofPred_eq] at h₁ h₂ ⊢
  set D := RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) q
  have e : D (a • w₁ + b • w₂) = a • D w₁ + b • D w₂ := by simp
  rw [e]
  filter_upwards [h₁, h₂, Lp.coeFn_add (a • D w₁) (b • D w₂), Lp.coeFn_smul a (D w₁),
    Lp.coeFn_smul b (D w₂)] with z x₁ x₂ h3 h4 h5
  rw [h3]
  simp only [Pi.add_apply, h4, h5, Pi.smul_apply, smul_eq_mul]
  have : 0 ≤ a * (D w₁ z + partialX T (phi0 T m₀ mT) z) +
      b * (D w₂ z + partialX T (phi0 T m₀ mT) z) :=
    add_nonneg (mul_nonneg ha x₁) (mul_nonneg hb x₂)
  have e2 : partialX T (phi0 T m₀ mT) z =
      a * partialX T (phi0 T m₀ mT) z + b * partialX T (phi0 T m₀ mT) z := by
    rw [← add_mul, hab, one_mul]
  linarith

/-! ## 3. The set `S⁺` -/

/-- `w_x ∈ L^q(Ω)` for `w` of class `C¹` on `Ω̄`. -/
theorem memLp_partialX_of_contDiffOn {T : ℝ} (hT : 0 < T) {w : SpaceTime → ℝ}
    (hw : ContDiffOn ℝ 1 w (closedRect T)) (q : ℝ≥0∞) :
    MemLp (fun z => fderivWithin ℝ w (Icc 0 T ×ˢ Icc 0 1) z ((0 : ℝ), (1 : ℝ))) q
      (rectMeasure 0 T 0 1) := by
  have hc := (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hw).2
  have hcomp : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hmeas : AEStronglyMeasurable
      (fun z => fderivWithin ℝ w (Icc 0 T ×ˢ Icc 0 1) z ((0 : ℝ), (1 : ℝ)))
      (rectMeasure 0 T 0 1) := (hc.mono hsub).aestronglyMeasurable hopen
  refine (memLp_top_of_bound hmeas C ?_).mono_exponent le_top
  exact ae_restrict_of_forall_mem hopen fun z hz => hC z (hsub hz)

/-- `S⁺ = {w ∈ C¹(Ω̄) : w = 0 on ∂Ω, w_x + φ⁰_x > 0}`, as a set of functions (`admissible_sets`,
line 991). The inequality is imposed on the closed rectangle. -/
def SPlus (T : ℝ) (m₀ mT : ℝ → ℝ) : Set (SpaceTime → ℝ) :=
  {w | ContDiffOn ℝ 1 w (closedRect T) ∧ (∀ z ∈ boundaryRect T, w z = 0) ∧
    ∀ z ∈ closedRect T, 0 < partialX T w z + partialX T (phi0 T m₀ mT) z}

/-- `η` is an admissible test potential iff `η - φ⁰ ∈ S⁺`. -/
theorem isTestPotential_iff_sub_phi0_mem_SPlus {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) (η : SpaceTime → ℝ) :
    IsTestPotential T m₀ mT η ↔ η - phi0 T m₀ mT ∈ SPlus T m₀ mT := by
  have hφ : ContDiffOn ℝ 1 (phi0 T m₀ mT) (closedRect T) :=
    (contDiffOn_phi0 (T := T) hdata).of_le (by norm_num)
  constructor
  · intro h
    refine ⟨h.contDiffOn.sub hφ, fun z hz => ?_, fun z hz => ?_⟩
    · simp [h.boundary z hz]
    · rw [partialX_sub hT h.contDiffOn hφ hz]
      simpa using h.partialX_pos z hz
  · rintro ⟨h1, h2, h3⟩
    have hη : ContDiffOn ℝ 1 η (closedRect T) := by
      have := h1.add hφ
      refine this.congr fun z _ => ?_
      simp
    refine ⟨hη, fun z hz => ?_, fun z hz => ?_⟩
    · have := h3 z hz
      rw [partialX_sub hT hη hφ hz] at this
      linarith
    · have := h2 z hz
      simp at this; linarith

/-- An element of `S⁺` defines an element of `W^{1,q}_0(Ω)`. -/
def SPlus.toW {T : ℝ} (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] {m₀ mT : ℝ → ℝ} {w : SpaceTime → ℝ}
    (hw : w ∈ SPlus T m₀ mT) : W hT q :=
  RectW1p0.ofC1Zero hT (zero_lt_one : (0 : ℝ) < 1) q hw.1 (by
    rw [frontier_closedRect]; exact hw.2.1)

/-- The element of `W` defined by `w ∈ S⁺` lies in `M₀⁺` (the paper's `S⁺ ⊂ M₀⁺`). -/
theorem SPlus.toW_mem_admissibleSet {T : ℝ} (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {m₀ mT : ℝ → ℝ} {w : SpaceTime → ℝ} (hw : w ∈ SPlus T m₀ mT) :
    SPlus.toW hT q hw ∈ admissibleSet T hT q m₀ mT := by
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hcoe : (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) q (SPlus.toW hT q hw) :
      SpaceTime → ℝ) =ᵐ[rectMeasure 0 T 0 1] fun z => partialX T w z :=
    MemLp.coeFn_toLp (memLp_partialX_of_contDiffOn hT hw.1 q)
  have hpos : ∀ᵐ z ∂(rectMeasure 0 T 0 1), 0 < partialX T w z + partialX T (phi0 T m₀ mT) z :=
    ae_restrict_of_forall_mem hopen fun z hz =>
      hw.2.2 z (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hz)
  filter_upwards [hcoe, hpos] with z h1 h2
  rw [h1]; exact h2.le

end RankingMFPChallenge.Existence
end
