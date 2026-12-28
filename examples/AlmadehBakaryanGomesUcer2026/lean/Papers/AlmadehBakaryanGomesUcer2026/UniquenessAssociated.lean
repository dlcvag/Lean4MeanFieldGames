/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.RectangleCalculus
import AnalysisBase.Domains.RectangleParts
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Lagrangian
import Papers.AlmadehBakaryanGomesUcer2026.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential

/-!
# Uniqueness of classical solutions of the associated problem

Theorem 1.2 (`uniq. assoc. prob.`, line 358; proof in lines 631-659) of Almadeh, Bakaryan, Gomes,
and Üçer, *Ranking Mean-Field Planning Games*: under Assumptions 1 and 2, two classical solutions
`φ¹`, `φ²` of the associated problem with `φ_x > 0` agree on the closed rectangle.

The proof follows the paper. With `w = φ² - φ¹` (which is `C²` and vanishes on `∂Ω`), the
equation for the difference is multiplied by `w` and integrated over `Ω`; integration by parts
(`AnalysisBase.Domains.rect_ibp_zero_boundary_fst` and `..._snd`, `rect_ibp_self_snd`) leaves the
integral of `(F_j² - F_j¹)(j² - j¹) + (F_m² - F_m¹)(m² - m¹)` with `j = -φ_t`, `m = φ_x`. That
integrand is nonnegative and continuous (monotonicity of the gradient of the perspective function,
`perspective_monotone_nonneg_paper`, which is the paper's displayed computation with `L` and
`D_vL`), so it vanishes (`rect_eq_zero_of_integral_eq_zero`), and strict convexity gives
`v¹ = v²` (`perspective_monotone_eq_zero_iff_paper`). Then `F_j¹ = F_j²` and `F_m¹ = F_m²`, the
equation gives `φ¹_x = φ²_x`, hence `φ¹_t = φ²_t`, so `w` is constant
(`rect_is_const_of_partials_eq_zero`), and the boundary condition gives `w = 0`.

The integrability of the derivative witnesses `a`, `b` of `IsClassicalPotential.equation` is not
needed as a hypothesis: `F_j` and `F_m` along a `C²` function with `φ_x > 0` are `C¹` on `Ω̄`
(`uniqAssoc_contDiffOn_FjAlong`, `uniqAssoc_contDiffOn_FmAlong`), so the witnesses are identified
with the continuous
within-rectangle partials (`uniqAssoc_equation_partials`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace RankingMFPChallenge

open AnalysisBase.Domains

/-! ## 1. Regularity of `F_j` and `F_m` along a potential -/

/-- `F_j(x, -φ_t, φ_x)` is `C¹` on `Ω̄` when `φ` is `C²` on `Ω̄` with `φ_x > 0` (used in the
integration by parts of Theorem 1.2, lines 633-637, which needs `F_j` to be `C¹` in `t`). -/
theorem uniqAssoc_contDiffOn_FjAlong {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH)
    {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ 2 φ (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T φ z) :
    ContDiffOn ℝ 1 (FjAlong T H φ) (closedRect T) := by
  obtain ⟨hct, hcx⟩ := rect_contDiffOn_partials hT zero_lt_one hφ
  have hin : ContDiffOn ℝ 1
      (fun z : SpaceTime => (z.2, -(partialT T φ z), partialX T φ z)) (closedRect T) :=
    contDiffOn_snd.prodMk (hct.neg.prodMk hcx)
  have hmaps : MapsTo (fun z : SpaceTime => (z.2, -(partialT T φ z), partialX T φ z))
      (closedRect T) (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) :=
    fun z hz => ⟨hz.2, mem_univ _, hpos z hz⟩
  exact (contDiffOn_Fj hH).comp hin hmaps

/-- `F_m(x, -φ_t, φ_x)` is `C¹` on `Ω̄` when `φ` is `C²` on `Ω̄` with `φ_x > 0` (used in the
integration by parts of Theorem 1.2, lines 633-637, which needs `F_m` to be `C¹` in `x`). -/
theorem uniqAssoc_contDiffOn_FmAlong {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH)
    {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ 2 φ (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T φ z) :
    ContDiffOn ℝ 1 (FmAlong T H φ) (closedRect T) := by
  obtain ⟨hct, hcx⟩ := rect_contDiffOn_partials hT zero_lt_one hφ
  have hin : ContDiffOn ℝ 1
      (fun z : SpaceTime => (z.2, -(partialT T φ z), partialX T φ z)) (closedRect T) :=
    contDiffOn_snd.prodMk (hct.neg.prodMk hcx)
  have hmaps : MapsTo (fun z : SpaceTime => (z.2, -(partialT T φ z), partialX T φ z))
      (closedRect T) (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) :=
    fun z hz => ⟨hz.2, mem_univ _, hpos z hz⟩
  exact (contDiffOn_Fm hH).comp hin hmaps

/-- The open rectangle lies in the closed one. -/
theorem uniqAssoc_openRect_subset_closedRect (T : ℝ) : openRect T ⊆ closedRect T :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-! ## 2. The equation in terms of within-rectangle partials -/

/-- Step (2) of the proof of Theorem 1.2 (lines 633-637): the witnesses `a`, `b` of
`IsClassicalPotential.equation` are the within-rectangle partials of `F_j` in `t` and of `F_m` in
`x`, so at every point of `Ω` the equation reads
`(F_j)_t - (F_m)_x - φ_x = 0` with continuous terms. This is what makes the witnesses integrable
without an extra hypothesis. -/
theorem uniqAssoc_equation_partials {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH)
    {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ} (h : IsClassicalPotential T H m₀ mT φ)
    {z : SpaceTime} (hz : z ∈ openRect T) :
    partialT T (FjAlong T H φ) z - partialX T (FmAlong T H φ) z - partialX T φ z = 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := h.equation z hz
  have hj := uniqAssoc_contDiffOn_FjAlong hT hH h.contDiffOn h.partialX_pos
  have hm := uniqAssoc_contDiffOn_FmAlong hT hH h.contDiffOn h.partialX_pos
  obtain ⟨t, x⟩ := z
  have hz' : t ∈ Ioo (0 : ℝ) T ∧ x ∈ Ioo (0 : ℝ) 1 := hz
  have e1 := (rect_hasDerivAt_interior hT zero_lt_one hj hz'.1 hz'.2).1
  have e2 := (rect_hasDerivAt_interior hT zero_lt_one hm hz'.1 hz'.2).2.2.2.1
  have ea := ha.unique e1
  have eb := hb.unique e2
  subst ea eb
  exact hab

/-! ## 3. Differences of two potentials -/

/-- `F_j² - F_j¹` along two functions. -/
def uniqAssoc_dFj (T : ℝ) (H : ℝ → ℝ → ℝ) (φ₁ φ₂ : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  FjAlong T H φ₂ z - FjAlong T H φ₁ z

/-- `F_m² - F_m¹` along two functions. -/
def uniqAssoc_dFm (T : ℝ) (H : ℝ → ℝ → ℝ) (φ₁ φ₂ : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  FmAlong T H φ₂ z - FmAlong T H φ₁ z

/-- `w = φ² - φ¹`. -/
def uniqAssoc_dPhi (φ₁ φ₂ : SpaceTime → ℝ) (z : SpaceTime) : ℝ := φ₂ z - φ₁ z

/-- `∂_t` within `Ω̄` of a difference of two `C¹` functions. -/
theorem uniqAssoc_partialT_sub {T : ℝ} (hT : 0 < T) {f g : SpaceTime → ℝ}
    (hf : ContDiffOn ℝ 1 f (closedRect T)) (hg : ContDiffOn ℝ 1 g (closedRect T))
    {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialT T (fun y => f y - g y) z = partialT T f z - partialT T g z := by
  unfold partialT
  rw [fderivWithin_fun_sub (uniqueDiffOn_closedRect_of_pos hT z hz)
    (hf.differentiableOn one_ne_zero z hz) (hg.differentiableOn one_ne_zero z hz)]
  rfl

/-- `∂_x` within `Ω̄` of a difference of two `C¹` functions. -/
theorem uniqAssoc_partialX_sub {T : ℝ} (hT : 0 < T) {f g : SpaceTime → ℝ}
    (hf : ContDiffOn ℝ 1 f (closedRect T)) (hg : ContDiffOn ℝ 1 g (closedRect T))
    {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialX T (fun y => f y - g y) z = partialX T f z - partialX T g z := by
  unfold partialX
  rw [fderivWithin_fun_sub (uniqueDiffOn_closedRect_of_pos hT z hz)
    (hf.differentiableOn one_ne_zero z hz) (hg.differentiableOn one_ne_zero z hz)]
  rfl

/-- The difference of the two equations (lines 631-633): at every point of `Ω`,
`(F_j² - F_j¹)_t - (F_m² - F_m¹)_x - (φ² - φ¹)_x = 0`. -/
theorem uniqAssoc_difference_equation {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ₁ φ₂ : SpaceTime → ℝ}
    (h₁ : IsClassicalPotential T H m₀ mT φ₁) (h₂ : IsClassicalPotential T H m₀ mT φ₂)
    {z : SpaceTime} (hz : z ∈ openRect T) :
    partialT T (uniqAssoc_dFj T H φ₁ φ₂) z - partialX T (uniqAssoc_dFm T H φ₁ φ₂) z
      - partialX T (uniqAssoc_dPhi φ₁ φ₂) z = 0 := by
  have hzc := uniqAssoc_openRect_subset_closedRect T hz
  have hj1 := uniqAssoc_contDiffOn_FjAlong hT hH h₁.contDiffOn h₁.partialX_pos
  have hj2 := uniqAssoc_contDiffOn_FjAlong hT hH h₂.contDiffOn h₂.partialX_pos
  have hm1 := uniqAssoc_contDiffOn_FmAlong hT hH h₁.contDiffOn h₁.partialX_pos
  have hm2 := uniqAssoc_contDiffOn_FmAlong hT hH h₂.contDiffOn h₂.partialX_pos
  have hp1 : ContDiffOn ℝ 1 φ₁ (closedRect T) := h₁.contDiffOn.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 1 φ₂ (closedRect T) := h₂.contDiffOn.of_le (by norm_num)
  have e1 := uniqAssoc_equation_partials hT hH h₁ hz
  have e2 := uniqAssoc_equation_partials hT hH h₂ hz
  have r1 : partialT T (uniqAssoc_dFj T H φ₁ φ₂) z =
      partialT T (FjAlong T H φ₂) z - partialT T (FjAlong T H φ₁) z :=
    uniqAssoc_partialT_sub hT hj2 hj1 hzc
  have r2 : partialX T (uniqAssoc_dFm T H φ₁ φ₂) z =
      partialX T (FmAlong T H φ₂) z - partialX T (FmAlong T H φ₁) z :=
    uniqAssoc_partialX_sub hT hm2 hm1 hzc
  have r3 : partialX T (uniqAssoc_dPhi φ₁ φ₂) z = partialX T φ₂ z - partialX T φ₁ z :=
    uniqAssoc_partialX_sub hT hp2 hp1 hzc
  rw [r1, r2, r3]
  linarith

/-- The integrand of the monotonicity identity (line 640), before the integration by parts:
`-(F_j² - F_j¹)(φ²_t - φ¹_t) + (F_m² - F_m¹)(φ²_x - φ¹_x)`. At each point of `Ω̄` it equals
`(F_j² - F_j¹)(j² - j¹) + (F_m² - F_m¹)(m² - m¹)` with `j = -φ_t`, `m = φ_x`. -/
def uniqAssoc_monoIntegrand (T : ℝ) (H : ℝ → ℝ → ℝ) (φ₁ φ₂ : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  -(uniqAssoc_dFj T H φ₁ φ₂ z * partialT T (uniqAssoc_dPhi φ₁ φ₂) z)
    + uniqAssoc_dFm T H φ₁ φ₂ z * partialX T (uniqAssoc_dPhi φ₁ φ₂) z

/-- Pointwise form of `uniqAssoc_monoIntegrand` on `Ω̄`, in terms of `j = -φ_t` and `m = φ_x`. -/
theorem uniqAssoc_monoIntegrand_eq {T : ℝ} (hT : 0 < T) {H : ℝ → ℝ → ℝ} {φ₁ φ₂ : SpaceTime → ℝ}
    (hp1 : ContDiffOn ℝ 1 φ₁ (closedRect T)) (hp2 : ContDiffOn ℝ 1 φ₂ (closedRect T))
    {z : SpaceTime} (hz : z ∈ closedRect T) :
    uniqAssoc_monoIntegrand T H φ₁ φ₂ z =
      (Fj H z.2 (-(partialT T φ₂ z)) (partialX T φ₂ z)
          - Fj H z.2 (-(partialT T φ₁ z)) (partialX T φ₁ z))
        * (-(partialT T φ₂ z) - -(partialT T φ₁ z))
      + (Fm H z.2 (-(partialT T φ₂ z)) (partialX T φ₂ z)
          - Fm H z.2 (-(partialT T φ₁ z)) (partialX T φ₁ z))
        * (partialX T φ₂ z - partialX T φ₁ z) := by
  have r1 : partialT T (uniqAssoc_dPhi φ₁ φ₂) z = partialT T φ₂ z - partialT T φ₁ z :=
    uniqAssoc_partialT_sub hT hp2 hp1 hz
  have r2 : partialX T (uniqAssoc_dPhi φ₁ φ₂) z = partialX T φ₂ z - partialX T φ₁ z :=
    uniqAssoc_partialX_sub hT hp2 hp1 hz
  unfold uniqAssoc_monoIntegrand uniqAssoc_dFj uniqAssoc_dFm
  rw [r1, r2]
  simp only [FjAlong, FmAlong]
  ring

/-! ## 4. The integral identity -/

/-- Step (2) of the proof of Theorem 1.2 (lines 631-640): multiplying the difference of the two
equations by `w = φ² - φ¹` and integrating by parts on `Ω` (the term `∫ w_x w` vanishes), the
integral of `uniqAssoc_monoIntegrand` over `Ω` is `0`. -/
theorem uniqAssoc_integral_monoIntegrand_eq_zero {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ₁ φ₂ : SpaceTime → ℝ}
    (h₁ : IsClassicalPotential T H m₀ mT φ₁) (h₂ : IsClassicalPotential T H m₀ mT φ₂) :
    ∫ z in openRect T, uniqAssoc_monoIntegrand T H φ₁ φ₂ z = 0 := by
  have hj1 := uniqAssoc_contDiffOn_FjAlong hT hH h₁.contDiffOn h₁.partialX_pos
  have hj2 := uniqAssoc_contDiffOn_FjAlong hT hH h₂.contDiffOn h₂.partialX_pos
  have hm1 := uniqAssoc_contDiffOn_FmAlong hT hH h₁.contDiffOn h₁.partialX_pos
  have hm2 := uniqAssoc_contDiffOn_FmAlong hT hH h₂.contDiffOn h₂.partialX_pos
  have hp1 : ContDiffOn ℝ 1 φ₁ (closedRect T) := h₁.contDiffOn.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 1 φ₂ (closedRect T) := h₂.contDiffOn.of_le (by norm_num)
  have hGj : ContDiffOn ℝ 1 (uniqAssoc_dFj T H φ₁ φ₂) (closedRect T) := hj2.sub hj1
  have hGm : ContDiffOn ℝ 1 (uniqAssoc_dFm T H φ₁ φ₂) (closedRect T) := hm2.sub hm1
  have hw : ContDiffOn ℝ 1 (uniqAssoc_dPhi φ₁ φ₂) (closedRect T) := hp2.sub hp1
  have hwb : ∀ z ∈ frontier (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1), uniqAssoc_dPhi φ₁ φ₂ z = 0 := by
    intro z hz
    rw [rect_frontier_eq] at hz
    have hz' : z ∈ boundaryRect T := hz
    simp only [uniqAssoc_dPhi, h₂.boundary z hz', h₁.boundary z hz', sub_self]
  obtain ⟨iA, iA', eA⟩ := rect_ibp_zero_boundary_fst hT zero_lt_one hGj hw hwb
  obtain ⟨iB, iB', eB⟩ := rect_ibp_zero_boundary_snd hT zero_lt_one hGm hw hwb
  obtain ⟨iC, eC⟩ := rect_ibp_self_snd hT zero_lt_one hw hwb
  have iA : IntegrableOn (fun z => partialT T (uniqAssoc_dFj T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z)
      (openRect T) := iA
  have iA' : IntegrableOn (fun z => uniqAssoc_dFj T H φ₁ φ₂ z * partialT T (uniqAssoc_dPhi φ₁ φ₂) z)
      (openRect T) := iA'
  have iB : IntegrableOn (fun z => partialX T (uniqAssoc_dFm T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z)
      (openRect T) := iB
  have iB' : IntegrableOn (fun z => uniqAssoc_dFm T H φ₁ φ₂ z * partialX T (uniqAssoc_dPhi φ₁ φ₂) z)
      (openRect T) := iB'
  have iC : IntegrableOn (fun z => partialX T (uniqAssoc_dPhi φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z)
      (openRect T) := iC
  have eA : (∫ z in openRect T, partialT T (uniqAssoc_dFj T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z) =
      -∫ z in openRect T, uniqAssoc_dFj T H φ₁ φ₂ z * partialT T (uniqAssoc_dPhi φ₁ φ₂) z := eA
  have eB : (∫ z in openRect T, partialX T (uniqAssoc_dFm T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z) =
      -∫ z in openRect T, uniqAssoc_dFm T H φ₁ φ₂ z * partialX T (uniqAssoc_dPhi φ₁ φ₂) z := eB
  have eC : (∫ z in openRect T,
      partialX T (uniqAssoc_dPhi φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z) = 0 := eC
  have hmeas : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hpt : ∀ z ∈ openRect T,
      partialT T (uniqAssoc_dFj T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z
        - partialX T (uniqAssoc_dFm T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z
        - partialX T (uniqAssoc_dPhi φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z = 0 := by
    intro z hz
    have := uniqAssoc_difference_equation hT hH h₁ h₂ hz
    rw [← sub_mul, ← sub_mul, this, zero_mul]
  have hsum : (∫ z in openRect T,
      (partialT T (uniqAssoc_dFj T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z
        - partialX T (uniqAssoc_dFm T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z
        - partialX T (uniqAssoc_dPhi φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z)) = 0 := by
    rw [setIntegral_congr_fun hmeas hpt]
    simp
  have iAB : IntegrableOn (fun z => partialT T (uniqAssoc_dFj T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z
      - partialX T (uniqAssoc_dFm T H φ₁ φ₂) z * uniqAssoc_dPhi φ₁ φ₂ z) (openRect T) := iA.sub iB
  have iA'n : IntegrableOn
      (fun z => -(uniqAssoc_dFj T H φ₁ φ₂ z * partialT T (uniqAssoc_dPhi φ₁ φ₂) z))
      (openRect T) := iA'.neg
  rw [integral_sub iAB iC, integral_sub iA iB] at hsum
  have hmono : (∫ z in openRect T, uniqAssoc_monoIntegrand T H φ₁ φ₂ z) =
      -(∫ z in openRect T, uniqAssoc_dFj T H φ₁ φ₂ z * partialT T (uniqAssoc_dPhi φ₁ φ₂) z)
        + ∫ z in openRect T, uniqAssoc_dFm T H φ₁ φ₂ z * partialX T (uniqAssoc_dPhi φ₁ φ₂) z := by
    unfold uniqAssoc_monoIntegrand
    rw [integral_add iA'n iB', integral_neg]
  rw [hmono]
  linarith

/-! ## 5. Nonnegativity, vanishing, and the conclusion -/

/-- Steps (3)-(4) of the proof of Theorem 1.2 (lines 640-650): the integrand
`uniqAssoc_monoIntegrand`
continuous and nonnegative on `Ω̄` (monotonicity of the perspective function), and has zero
integral, so it vanishes on `Ω̄`. -/
theorem uniqAssoc_monoIntegrand_eq_zero {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ₁ φ₂ : SpaceTime → ℝ}
    (h₁ : IsClassicalPotential T H m₀ mT φ₁) (h₂ : IsClassicalPotential T H m₀ mT φ₂) :
    ∀ z ∈ closedRect T, uniqAssoc_monoIntegrand T H φ₁ φ₂ z = 0 := by
  have hj1 := uniqAssoc_contDiffOn_FjAlong hT hH h₁.contDiffOn h₁.partialX_pos
  have hj2 := uniqAssoc_contDiffOn_FjAlong hT hH h₂.contDiffOn h₂.partialX_pos
  have hm1 := uniqAssoc_contDiffOn_FmAlong hT hH h₁.contDiffOn h₁.partialX_pos
  have hm2 := uniqAssoc_contDiffOn_FmAlong hT hH h₂.contDiffOn h₂.partialX_pos
  have hp1 : ContDiffOn ℝ 1 φ₁ (closedRect T) := h₁.contDiffOn.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 1 φ₂ (closedRect T) := h₂.contDiffOn.of_le (by norm_num)
  have hw : ContDiffOn ℝ 1 (uniqAssoc_dPhi φ₁ φ₂) (closedRect T) := hp2.sub hp1
  obtain ⟨hwt, hwx⟩ := rect_continuousOn_partials hT zero_lt_one hw
  have hcont : ContinuousOn (uniqAssoc_monoIntegrand T H φ₁ φ₂) (closedRect T) := by
    unfold uniqAssoc_monoIntegrand uniqAssoc_dFj uniqAssoc_dFm
    exact ((hj2.continuousOn.sub hj1.continuousOn).mul hwt).neg.add
      ((hm2.continuousOn.sub hm1.continuousOn).mul hwx)
  have hnonneg : ∀ z ∈ closedRect T, 0 ≤ uniqAssoc_monoIntegrand T H φ₁ φ₂ z := by
    intro z hz
    rw [uniqAssoc_monoIntegrand_eq hT hp1 hp2 hz]
    exact perspective_monotone_nonneg_paper hH (hz.2 : z.2 ∈ Icc (0 : ℝ) 1)
      (h₂.partialX_pos z hz) (h₁.partialX_pos z hz)
  exact rect_eq_zero_of_integral_eq_zero hT zero_lt_one hcont hnonneg
    (uniqAssoc_integral_monoIntegrand_eq_zero hT hH h₁ h₂)

/-- **Theorem 1.2** (`uniq. assoc. prob.`, line 358; proof in lines 631-659). Under Assumptions 1
and 2, two classical solutions of the associated problem with `φ_x > 0` agree on the closed
rectangle. -/
theorem Theorems.uniqueness_associated (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (φ₁ φ₂ : SpaceTime → ℝ)
    (h₁ : IsClassicalPotential T H m₀ mT φ₁) (h₂ : IsClassicalPotential T H m₀ mT φ₂) :
    EqOn φ₁ φ₂ (closedRect T) := by
  have hj1 := uniqAssoc_contDiffOn_FjAlong hT hH h₁.contDiffOn h₁.partialX_pos
  have hj2 := uniqAssoc_contDiffOn_FjAlong hT hH h₂.contDiffOn h₂.partialX_pos
  have hm1 := uniqAssoc_contDiffOn_FmAlong hT hH h₁.contDiffOn h₁.partialX_pos
  have hm2 := uniqAssoc_contDiffOn_FmAlong hT hH h₂.contDiffOn h₂.partialX_pos
  have hp1 : ContDiffOn ℝ 1 φ₁ (closedRect T) := h₁.contDiffOn.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 1 φ₂ (closedRect T) := h₂.contDiffOn.of_le (by norm_num)
  have hw : ContDiffOn ℝ 1 (uniqAssoc_dPhi φ₁ φ₂) (closedRect T) := hp2.sub hp1
  have hzero := uniqAssoc_monoIntegrand_eq_zero hT hH h₁ h₂
  -- `v¹ = v²` on `Ω̄`, by strict convexity
  have hv : ∀ z ∈ closedRect T,
      -(partialT T φ₂ z) / partialX T φ₂ z = -(partialT T φ₁ z) / partialX T φ₁ z := by
    intro z hz
    have h0 := hzero z hz
    rw [uniqAssoc_monoIntegrand_eq hT hp1 hp2 hz] at h0
    exact (perspective_monotone_eq_zero_iff_paper hH (hz.2 : z.2 ∈ Icc (0 : ℝ) 1)
      (h₂.partialX_pos z hz) (h₁.partialX_pos z hz)).mp h0
  -- `F_j¹ = F_j²` and `F_m¹ = F_m²` on `Ω̄`
  have hFj : EqOn (uniqAssoc_dFj T H φ₁ φ₂) (fun _ => 0) (closedRect T) := by
    intro z hz
    simp only [uniqAssoc_dFj, FjAlong, Fj, hv z hz, sub_self]
  have hFm : EqOn (uniqAssoc_dFm T H φ₁ φ₂) (fun _ => 0) (closedRect T) := by
    intro z hz
    simp only [uniqAssoc_dFm, FmAlong, Fm, hv z hz, sub_self]
  -- the equation then gives `φ¹_x = φ²_x` on `Ω`
  have hwx : ∀ z ∈ openRect T,
      fderivWithin ℝ (uniqAssoc_dPhi φ₁ φ₂) (closedRect T) z (0, 1) = 0 := by
    intro z hz
    have h0 := uniqAssoc_difference_equation hT hH h₁ h₂ hz
    have hzc := uniqAssoc_openRect_subset_closedRect T hz
    have e1 : partialT T (uniqAssoc_dFj T H φ₁ φ₂) z = 0 := by
      unfold partialT
      rw [fderivWithin_congr hFj (hFj hzc), fderivWithin_const_apply]
      rfl
    have e2 : partialX T (uniqAssoc_dFm T H φ₁ φ₂) z = 0 := by
      unfold partialX
      rw [fderivWithin_congr hFm (hFm hzc), fderivWithin_const_apply]
      rfl
    rw [e1, e2] at h0
    exact (by linarith : partialX T (uniqAssoc_dPhi φ₁ φ₂) z = 0)
  -- hence `φ¹_t = φ²_t` on `Ω`
  have hwt : ∀ z ∈ openRect T,
      fderivWithin ℝ (uniqAssoc_dPhi φ₁ φ₂) (closedRect T) z (1, 0) = 0 := by
    intro z hz
    have hzc := uniqAssoc_openRect_subset_closedRect T hz
    have hx : partialX T (uniqAssoc_dPhi φ₁ φ₂) z = 0 := hwx z hz
    have r2 : partialX T (uniqAssoc_dPhi φ₁ φ₂) z = partialX T φ₂ z - partialX T φ₁ z :=
      uniqAssoc_partialX_sub hT hp2 hp1 hzc
    have hx' : partialX T φ₂ z = partialX T φ₁ z := by linarith
    have hvz := hv z hzc
    rw [hx'] at hvz
    have hne : partialX T φ₁ z ≠ 0 := (h₁.partialX_pos z hzc).ne'
    have h3 : partialT T φ₂ z = partialT T φ₁ z := by
      have := (div_left_inj' hne).mp hvz
      linarith
    have r1 : partialT T (uniqAssoc_dPhi φ₁ φ₂) z = partialT T φ₂ z - partialT T φ₁ z :=
      uniqAssoc_partialT_sub hT hp2 hp1 hzc
    exact (by linarith : partialT T (uniqAssoc_dPhi φ₁ φ₂) z = 0)
  -- `w` is constant and vanishes on the boundary
  intro z hz
  have hconst := rect_is_const_of_partials_eq_zero hT zero_lt_one hw hwt hwx hz
    (show ((0 : ℝ), (0 : ℝ)) ∈ closedRect T from ⟨⟨le_rfl, hT.le⟩, ⟨le_rfl, zero_le_one⟩⟩)
  have hb : ((0 : ℝ), (0 : ℝ)) ∈ boundaryRect T :=
    ⟨⟨⟨le_rfl, hT.le⟩, ⟨le_rfl, zero_le_one⟩⟩, fun hopen => lt_irrefl _ hopen.1.1⟩
  have h0 : uniqAssoc_dPhi φ₁ φ₂ ((0 : ℝ), (0 : ℝ)) = 0 := by
    simp only [uniqAssoc_dPhi, h₂.boundary _ hb, h₁.boundary _ hb, sub_self]
  have : uniqAssoc_dPhi φ₁ φ₂ z = 0 := hconst.trans h0
  have := sub_eq_zero.mp this
  exact this.symm

end RankingMFPChallenge
end
