/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexExtensionBound
import AnalysisBase.Sobolev.OpenWeakCalculus

/-!
# The Sobolev extension operator of a convex `C²` domain

Let `Ω` be a nonempty bounded convex `C²` domain in a finite-dimensional real inner product space
`E`, with a collar `h : C2Collar Ω δ U`, `0 < ε ≤ δ`, `Ω_ε = {-ε < d}`, and `R = collarReflection Ω`.
For a smooth cutoff `χ` equal to `1` on `closure Ω` with compact support in `Ω_ε`,

* `extOp Ω χ u = χ · extBar Ω u` (`u` in `Ω`, `u ∘ R` outside, times `χ`, extended by `0`) and
* `extOpG Ω χ u g = χ · extBarG Ω g + extBar Ω u · Dχ`.

The main results:

* `hasWeakDerivOn_univ_of_zero_outside`: a weak derivative on an open set `T` of a pair vanishing
  outside a compact `K ⊆ T` is a weak derivative on the whole space.
* `memW1pOn_extOp`: for `(u, g) ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`,
  `(extOp Ω χ u, extOpG Ω χ u g) ∈ W^{1,p}(E)`, with explicit `L^p` bounds.
* `exists_sobolevExtension`: **the extension operator.** There is a smooth `χ` with compact
  support such that for every `1 ≤ p < ∞` there is a constant `C < ∞` (independent of `u`) with
  `extOp Ω χ u = u` and `extOpG Ω χ u g = g` on `Ω`, `extOp Ω χ u` and `extOpG Ω χ u g` vanishing
  outside the fixed compact set `tsupport χ`, and
  `‖E u‖_{L^p(E)} + ‖E g‖_{L^p(E)} ≤ C (‖u‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)})`.
* `extOp_add`, `extOp_smul`, `extOpG_add`, `extOpG_smul`: the operator is linear.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

/-! ### From an open set to the whole space -/

section Univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {T : Set E} {F : E → ℝ} {G : E → E →L[ℝ] ℝ}

/-- **A weak derivative on an open set which vanishes outside a compact subset is a weak
derivative on the whole space.** -/
theorem hasWeakDerivOn_univ_of_zero_outside (hT : IsOpen T) (h : HasWeakDerivOn μ T F G)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ T) (hF : ∀ x, x ∉ K → F x = 0)
    (hG : ∀ x, x ∉ K → G x = 0) : HasWeakDerivOn μ univ F G := by
  have hFi : Integrable F μ := by
    refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).1
      (h.1.integrableOn_compact_subset hKT hK)
    intro x hx
    by_contra hxK
    exact hx (hF x hxK)
  have hGi : Integrable G μ := by
    refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).1
      (h.2.1.integrableOn_compact_subset hKT hK)
    intro x hx
    by_contra hxK
    exact hx (hG x hxK)
  refine ⟨hFi.locallyIntegrable.locallyIntegrableOn _, hGi.locallyIntegrable.locallyIntegrableOn _,
    fun φ hφ v => ?_⟩
  obtain ⟨δ, χ, hδ, hχ, hχc, hχs, hχ1, -, -⟩ := exists_cutoff hT hK hKT
  have hψ : IsTestOn T (fun x => χ x * φ x) :=
    ⟨hχ.mul hφ.1, hφ.2.1.mul_left, (tsupport_mul_subset_left).trans hχs⟩
  have hmain := h.2.2 _ hψ v
  have hnhds : ∀ x ∈ K, (fun y => χ y * φ y) =ᶠ[𝓝 x] φ := by
    intro x hx
    have hxth : x ∈ thickening δ K := self_subset_thickening hδ K hx
    filter_upwards [isOpen_thickening.mem_nhds hxth] with y hy
    rw [hχ1 y hy y (by simp [hδ.le]), one_mul]
  have hd : ∀ x ∈ K, fderiv ℝ (fun y => χ y * φ y) x = fderiv ℝ φ x := fun x hx =>
    (hnhds x hx).fderiv_eq
  have e1 : ∫ x in T, F x * fderiv ℝ (fun y => χ y * φ y) x v ∂μ =
      ∫ x, F x * fderiv ℝ φ x v ∂μ := by
    have hz : ∀ x, x ∉ T → F x * fderiv ℝ φ x v = 0 := fun x hx => by
      have : x ∉ K := fun hxK => hx (hKT hxK)
      simp [hF x this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) hz]
    refine setIntegral_congr_fun hT.measurableSet fun x _ => ?_
    by_cases hx : x ∈ K
    · simp only [hd x hx]
    · simp [hF x hx]
  have e2 : ∫ x in T, G x v * (χ x * φ x) ∂μ = ∫ x, G x v * φ x ∂μ := by
    have hz : ∀ x, x ∉ T → G x v * φ x = 0 := fun x hx => by
      have : x ∉ K := fun hxK => hx (hKT hxK)
      simp [hG x this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) hz]
    refine setIntegral_congr_fun hT.measurableSet fun x _ => ?_
    by_cases hx : x ∈ K
    · rw [(hnhds x hx).eq_of_nhds]
    · simp [hG x hx]
  rw [e1, e2] at hmain
  simpa using hmain

/-- If `f` vanishes outside a measurable `T`, its `L^p(μ)` norm is its `L^p(T)` norm. -/
theorem eLpNorm_eq_restrict_of_zero_outside {β : Type*} [NormedAddCommGroup β] {f : E → β}
    (hT : MeasurableSet T) (hf : ∀ x, x ∉ T → f x = 0) (hm : AEStronglyMeasurable f (μ.restrict T))
    (p : ℝ≥0∞) : eLpNorm f p μ = eLpNorm f p (μ.restrict T) := by
  have hsub : f.support ⊆ T := fun x hx => by
    by_contra hxT
    exact hx (hf x hxT)
  have hmu : AEStronglyMeasurable f μ := by
    have : T.indicator f = f := indicator_eq_self.2 hsub
    rw [← this]
    exact (aestronglyMeasurable_indicator_iff hT).2 hm
  exact (eLpNorm_restrict_eq_of_support_subset hmu hsub).symm

end Univ

/-! ### The extension operator -/

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- **The extension operator** `u ↦ χ · extBar Ω u`: glue `u` to `u ∘ R` across the frontier and
cut off with `χ`. -/
def extOp (Ω : Set E) (χ u : E → ℝ) : E → ℝ := fun x => χ x * extBar Ω u x

/-- **The derivative of the extension** `χ · extBarG Ω g + extBar Ω u · Dχ`. -/
def extOpG (Ω : Set E) (χ u : E → ℝ) (g : E → E →L[ℝ] ℝ) : E → E →L[ℝ] ℝ :=
  fun x => χ x • extBarG Ω g x + extBar Ω u x • fderiv ℝ χ x

theorem extOp_add (Ω : Set E) (χ u w : E → ℝ) :
    extOp Ω χ (u + w) = extOp Ω χ u + extOp Ω χ w := by
  funext x
  simp [extOp, extBar_add, mul_add]

theorem extOp_smul (Ω : Set E) (χ : E → ℝ) (c : ℝ) (u : E → ℝ) :
    extOp Ω χ (c • u) = c • extOp Ω χ u := by
  funext x
  simp only [extOp, extBar_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem extOpG_add (Ω : Set E) (χ u w : E → ℝ) (g k : E → E →L[ℝ] ℝ) :
    extOpG Ω χ (u + w) (g + k) = extOpG Ω χ u g + extOpG Ω χ w k := by
  funext x
  simp only [extOpG, extBarG_add, extBar_add, Pi.add_apply, smul_add, add_smul]
  abel

theorem extOpG_smul (Ω : Set E) (χ : E → ℝ) (c : ℝ) (u : E → ℝ) (g : E → E →L[ℝ] ℝ) :
    extOpG Ω χ (c • u) (c • g) = c • extOpG Ω χ u g := by
  funext x
  simp only [extOpG, extBarG_smul, extBar_smul, Pi.smul_apply, smul_add]
  rw [smul_comm (χ x) c, smul_assoc]

/-- `x ∉ tsupport χ` forces `χ x = 0` and `Dχ x = 0`. -/
theorem fderiv_eq_zero_of_notMem_tsupport {χ : E → ℝ} {x : E} (hx : x ∉ tsupport χ) :
    fderiv ℝ χ x = 0 := by
  by_contra hne
  exact hx (support_fderiv_subset ℝ hne)

/-- **The extension of a `W^{1,p}(Ω)` function is a `W^{1,p}(E)` function.** Let `Ω` be a bounded
convex `C²` domain with collar `h : C2Collar Ω δ U`, `0 < ε ≤ δ`, `‖D(∇d)‖ ≤ M` on the collar,
and `χ` smooth with compact support in `Ω_ε`, `|χ| ≤ C₁`, `‖Dχ‖ ≤ C₂`. For `1 ≤ p < ∞` and
`(u, g) ∈ W^{1,p}(Ω)`, the pair `(extOp Ω χ u, extOpG Ω χ u g)` is in `W^{1,p}(E)` and
`‖extOp Ω χ u‖_p ≤ C₁ c_U ‖u‖_{L^p(Ω)}`,
`‖extOpG Ω χ u g‖_p ≤ C₁ c_G ‖g‖_{L^p(Ω)} + C₂ c_U ‖u‖_{L^p(Ω)}`, with the constants
`c_U = extConstU ε M (dim E) p` and `c_G = extConstG ε M (dim E) p`. -/
theorem memW1pOn_extOp (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) (hb : Bornology.IsBounded Ω)
    {ε M : ℝ} (hε0 : 0 < ε) (hε : ε ≤ δ)
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ {x | -ε < signedDist Ω x}) {C₁ C₂ : ℝ} (hC₁ : ∀ x, |χ x| ≤ C₁)
    (hC₂ : ∀ x, ‖fderiv ℝ χ x‖ ≤ C₂) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {u : E → ℝ}
    {g : E → E →L[ℝ] ℝ} (hu : MemW1pOn μ Ω p u g) :
    MemW1pOn μ univ p (extOp Ω χ u) (extOpG Ω χ u g) ∧
    eLpNorm (extOp Ω χ u) p μ ≤
      ENNReal.ofReal C₁ * (extConstU ε M (Module.finrank ℝ E) p * eLpNorm u p (μ.restrict Ω)) ∧
    eLpNorm (extOpG Ω χ u g) p μ ≤
      ENNReal.ofReal C₁ * (extConstG ε M (Module.finrank ℝ E) p * eLpNorm g p (μ.restrict Ω)) +
        ENNReal.ofReal C₂ *
          (extConstU ε M (Module.finrank ℝ E) p * eLpNorm u p (μ.restrict Ω)) := by
  have hdc : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  have hopen : IsOpen {x | -ε < signedDist Ω x} := isOpen_lt continuous_const hdc
  obtain ⟨hglue, hU', hG'⟩ := memW1pOn_extBar (μ := μ) h hconv hb hε0 hε hM hp hpt hu
  have hUm := (eLpNorm_extBar_le (μ := μ) h hconv hε0 hε hM hp hu.1.aestronglyMeasurable).1
  have hGm := (eLpNorm_extBarG_le (μ := μ) h hconv hε0 hε hM hp hu.2.1.aestronglyMeasurable).1
  have hχm : AEStronglyMeasurable χ (μ.restrict {x | -ε < signedDist Ω x}) :=
    hχ.continuous.aestronglyMeasurable
  have hdχm : AEStronglyMeasurable (fun x => fderiv ℝ χ x)
      (μ.restrict {x | -ε < signedDist Ω x}) :=
    ((hχ.continuous_fderiv (by simp)).aestronglyMeasurable)
  -- the weak derivative
  have hweak : HasWeakDerivOn μ univ (extOp Ω χ u) (extOpG Ω χ u g) := by
    have hmul := hglue.2.2.mul_contDiffOn hopen (hχ.contDiffOn.of_le (by simp))
    refine hasWeakDerivOn_univ_of_zero_outside hopen hmul hχc hχs ?_ ?_
    · intro x hx
      change χ x * extBar Ω u x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    · intro x hx
      change χ x • extBarG Ω g x + extBar Ω u x • fderiv ℝ χ x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, fderiv_eq_zero_of_notMem_tsupport hx]
      simp
  have hzF : ∀ x, x ∉ {x | -ε < signedDist Ω x} → extOp Ω χ u x = 0 := fun x hx => by
    simp [extOp, image_eq_zero_of_notMem_tsupport (fun h' => hx (hχs h'))]
  have hzG : ∀ x, x ∉ {x | -ε < signedDist Ω x} → extOpG Ω χ u g x = 0 := fun x hx => by
    have hx' : x ∉ tsupport χ := fun h' => hx (hχs h')
    simp [extOpG, image_eq_zero_of_notMem_tsupport hx', fderiv_eq_zero_of_notMem_tsupport hx']
  -- the bound for `extOp`
  have hFm : AEStronglyMeasurable (extOp Ω χ u) (μ.restrict {x | -ε < signedDist Ω x}) :=
    hχm.mul hUm
  have hFb : eLpNorm (extOp Ω χ u) p μ ≤
      ENNReal.ofReal C₁ * (extConstU ε M (Module.finrank ℝ E) p * eLpNorm u p (μ.restrict Ω)) := by
    rw [eLpNorm_eq_restrict_of_zero_outside hopen.measurableSet hzF hFm]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hFm (c := C₁) (g := extBar Ω u)
      (ae_of_all _ fun x => ?_) p).trans (mul_le_mul' le_rfl hU')
    rw [extOp, norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hC₁ x) (norm_nonneg _)
  -- the bound for `extOpG`
  have hA : AEStronglyMeasurable (fun x => χ x • extBarG Ω g x)
      (μ.restrict {x | -ε < signedDist Ω x}) := hχm.smul hGm
  have hB : AEStronglyMeasurable (fun x => extBar Ω u x • fderiv ℝ χ x)
      (μ.restrict {x | -ε < signedDist Ω x}) := hUm.smul hdχm
  have hGmeas : AEStronglyMeasurable (extOpG Ω χ u g) (μ.restrict {x | -ε < signedDist Ω x}) :=
    hA.add hB
  have hGb : eLpNorm (extOpG Ω χ u g) p μ ≤
      ENNReal.ofReal C₁ * (extConstG ε M (Module.finrank ℝ E) p * eLpNorm g p (μ.restrict Ω)) +
        ENNReal.ofReal C₂ *
          (extConstU ε M (Module.finrank ℝ E) p * eLpNorm u p (μ.restrict Ω)) := by
    rw [eLpNorm_eq_restrict_of_zero_outside hopen.measurableSet hzG hGmeas]
    have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hA (c := C₁) (g := extBarG Ω g)
      (ae_of_all _ fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (by simpa using hC₁ x) (norm_nonneg _)) p
    have h2 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hB (c := C₂) (g := extBar Ω u)
      (ae_of_all _ fun x => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC₂ x) (norm_nonneg _)) p
    have h3 := eLpNorm_add_le (f := fun x => χ x • extBarG Ω g x)
      (g := fun x => extBar Ω u x • fderiv ℝ χ x) (p := p)
      (μ := μ.restrict {x | -ε < signedDist Ω x}) hp
    refine h3.trans (add_le_add (h1.trans (mul_le_mul' le_rfl hG')) (h2.trans
      (mul_le_mul' le_rfl hU')))
  refine ⟨⟨?_, ?_, hweak⟩, hFb, hGb⟩
  · rw [Measure.restrict_univ]
    exact lt_of_le_of_lt hFb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (extConstU_lt_top _ _ _ _) hu.1.eLpNorm_lt_top))
  · rw [Measure.restrict_univ]
    exact lt_of_le_of_lt hGb (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (extConstG_lt_top _ _ _ _) hu.2.1.eLpNorm_lt_top),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (extConstU_lt_top _ _ _ _) hu.1.eLpNorm_lt_top)⟩)

/-- **The Sobolev extension operator of a bounded convex `C²` domain.**
Let `Ω` be a bounded convex `C²` domain with a collar `h : C2Collar Ω δ U`, `0 < ε ≤ δ`, and
`‖D(∇d)‖ ≤ M` on the collar. There is a smooth function `χ` with compact support, equal to `1` on
`closure Ω` and supported in `Ω_ε = {-ε < d}`, such that for every `1 ≤ p < ∞` there is a constant
`C < ∞` with the following property, for all `(u, g) ∈ W^{1,p}(Ω)`:
the pair `(extOp Ω χ u, extOpG Ω χ u g)` lies in `W^{1,p}(E)`, equals `(u, g)` on `Ω`, vanishes
outside the fixed compact set `tsupport χ`, and
`‖extOp Ω χ u‖_{L^p(E)} + ‖extOpG Ω χ u g‖_{L^p(E)} ≤ C (‖u‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)})`. -/
theorem exists_sobolevExtension (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {ε M : ℝ} (hε0 : 0 < ε) (hε : ε ≤ δ)
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {x | -ε < signedDist Ω x} ∧ (∀ x ∈ closure Ω, χ x = 1) ∧
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u : E → ℝ} {g : E → E →L[ℝ] ℝ},
        MemW1pOn μ Ω p u g →
          MemW1pOn μ univ p (extOp Ω χ u) (extOpG Ω χ u g) ∧
          (∀ x ∈ Ω, extOp Ω χ u x = u x) ∧ (∀ x ∈ Ω, extOpG Ω χ u g x = g x) ∧
          (∀ x, x ∉ tsupport χ → extOp Ω χ u x = 0 ∧ extOpG Ω χ u g x = 0) ∧
          eLpNorm (extOp Ω χ u) p μ + eLpNorm (extOpG Ω χ u g) p μ ≤
            C * (eLpNorm u p (μ.restrict Ω) + eLpNorm g p (μ.restrict Ω)) := by
  have hdc : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  have hopen : IsOpen {x | -ε < signedDist Ω x} := isOpen_lt continuous_const hdc
  have hcl : closure Ω ⊆ {x | -ε < signedDist Ω x} := fun x hx => by
    have : ¬ signedDist Ω x < 0 := fun hneg =>
      ((signedDist_neg_iff h.isOpen_domain h.frontier_nonempty).1 hneg) hx
    change -ε < signedDist Ω x
    linarith [not_lt.1 this]
  obtain ⟨δ', χ, hδ', hχ, hχc, hχs, hχ1, -, -⟩ := exists_cutoff hopen hb.isCompact_closure hcl
  have hχ1' : ∀ x ∈ closure Ω, χ x = 1 := fun x hx =>
    hχ1 x (self_subset_thickening hδ' _ hx) x (by simp [hδ'.le])
  obtain ⟨C₁, hC₁⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨C₂, hC₂⟩ := (hχc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  refine ⟨χ, hχ, hχc, hχs, hχ1', fun {p} hp hpt => ?_⟩
  set cU := extConstU ε M (Module.finrank ℝ E) p with hcU
  set cG := extConstG ε M (Module.finrank ℝ E) p with hcG
  refine ⟨ENNReal.ofReal C₁ * cU + ENNReal.ofReal C₂ * cU + ENNReal.ofReal C₁ * cG,
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (extConstU_lt_top _ _ _ _),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (extConstU_lt_top _ _ _ _)⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (extConstG_lt_top _ _ _ _)⟩, fun {u g} hu => ?_⟩
  obtain ⟨hW, hFb, hGb⟩ := memW1pOn_extOp (μ := μ) h hconv hb hε0 hε hM hχ hχc hχs
    (C₁ := C₁) (C₂ := C₂) (fun x => by simpa using hC₁ x) (fun x => hC₂ x) hp hpt hu
  refine ⟨hW, fun x hx => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · rw [extOp, extBar_of_mem hx, hχ1' x (subset_closure hx), one_mul]
  · have hev : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [h.isOpen_domain.mem_nhds hx] with y hy
      exact hχ1' y (subset_closure hy)
    rw [extOpG, extBarG_of_mem hx, hχ1' x (subset_closure hx), hev.fderiv_eq]
    simp
  · simp [extOp, image_eq_zero_of_notMem_tsupport hx]
  · simp [extOpG, image_eq_zero_of_notMem_tsupport hx, fderiv_eq_zero_of_notMem_tsupport hx]
  · set a := eLpNorm u p (μ.restrict Ω)
    set b := eLpNorm g p (μ.restrict Ω)
    calc eLpNorm (extOp Ω χ u) p μ + eLpNorm (extOpG Ω χ u g) p μ
        ≤ ENNReal.ofReal C₁ * (cU * a) +
          (ENNReal.ofReal C₁ * (cG * b) + ENNReal.ofReal C₂ * (cU * a)) := add_le_add hFb hGb
      _ = (ENNReal.ofReal C₁ * cU + ENNReal.ofReal C₂ * cU) * a +
          (ENNReal.ofReal C₁ * cG) * b := by ring
      _ ≤ (ENNReal.ofReal C₁ * cU + ENNReal.ofReal C₂ * cU + ENNReal.ofReal C₁ * cG) * a +
          (ENNReal.ofReal C₁ * cU + ENNReal.ofReal C₂ * cU + ENNReal.ofReal C₁ * cG) * b :=
        add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
      _ = _ := (mul_add _ _ _).symm

end Extension

end

end AnalysisBase.Sobolev.OpenWeak
