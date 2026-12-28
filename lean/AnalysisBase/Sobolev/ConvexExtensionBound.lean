/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexExtensionGlue
import AnalysisBase.Sobolev.ConvexDensity

/-!
# Gluing across the boundary of a convex `C²` domain: `W^{1,p}` functions

Let `Ω` be a bounded convex `C²` domain with collar `h : C2Collar Ω δ U`, `0 < ε ≤ δ`, and
`‖D(∇d)‖ ≤ M` on the collar. Put `K = 1 + 2 ε M`, `n = dim E`, and `Ω_ε = {-ε < d}`.

* `eLpNorm_extBar_le`, `eLpNorm_extBarG_le`: for `1 ≤ p` and strongly measurable `f`, `g` on `Ω`,
  `‖extBar Ω f‖_{L^p(Ω_ε)} ≤ (1 + K^{n/p}) ‖f‖_{L^p(Ω)}` and
  `‖extBarG Ω g‖_{L^p(Ω_ε)} ≤ (1 + K · K^{n/p}) ‖g‖_{L^p(Ω)}`. The outer strip is mapped onto the
  inner strip by `R`, a `C¹` diffeomorphism with `‖DR‖ ≤ K` and `|det DR| ≥ K⁻ⁿ`.
* `memW1pOn_extBar`: **the gluing theorem.** If `(u, g) ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, then
  `(extBar Ω u, extBarG Ω g) ∈ W^{1,p}(Ω_ε)`, with the two bounds above. The proof approximates
  `(u, g)` by restrictions of smooth compactly supported functions
  (`exists_contDiff_approx_of_convex`), for which the weak derivative across the frontier is
  `hasWeakDerivOn_extBar_of_contDiff`, and passes to the limit with the closedness of the weak
  gradient graph and the two norm bounds.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

/-! ### An abstract splitting estimate -/

section Splitting

variable {α β : Type*} [MeasurableSpace α] [NormedAddCommGroup β] {μ : Measure α}

open Classical in
/-- **Splitting of an `L^p` norm along two disjoint pieces.** Let `Ω` and `S` be disjoint
measurable subsets of a measurable set `T` which cover `T` up to a null set. A function equal to
`F` on `Ω` and to `G` elsewhere has `L^p(T)` norm at most `‖F‖_{L^p(Ω)} + ‖G‖_{L^p(S)}`. -/
theorem eLpNorm_ite_le {Ω S T : Set α} (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hΩT : Ω ⊆ T) (hST : S ⊆ T) (hd : Disjoint Ω S)
    (hcover : ∀ᵐ x ∂μ, x ∈ T → x ∈ Ω ∨ x ∈ S) {F G : α → β}
    (hF : AEStronglyMeasurable F (μ.restrict Ω)) (hG : AEStronglyMeasurable G (μ.restrict S))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    AEStronglyMeasurable (fun x => if x ∈ Ω then F x else G x) (μ.restrict T) ∧
    eLpNorm (fun x => if x ∈ Ω then F x else G x) p (μ.restrict T) ≤
      eLpNorm F p (μ.restrict Ω) + eLpNorm G p (μ.restrict S) := by
  have e1 : (μ.restrict T).restrict Ω = μ.restrict Ω := by
    rw [Measure.restrict_restrict hΩ, inter_eq_left.2 hΩT]
  have e2 : (μ.restrict T).restrict S = μ.restrict S := by
    rw [Measure.restrict_restrict hS, inter_eq_left.2 hST]
  have hF' : AEStronglyMeasurable F ((μ.restrict T).restrict Ω) := by rwa [e1]
  have hG' : AEStronglyMeasurable G ((μ.restrict T).restrict S) := by rwa [e2]
  have hI1 : AEStronglyMeasurable (Ω.indicator F) (μ.restrict T) :=
    (aestronglyMeasurable_indicator_iff hΩ).2 hF'
  have hI2 : AEStronglyMeasurable (S.indicator G) (μ.restrict T) :=
    (aestronglyMeasurable_indicator_iff hS).2 hG'
  have hae : (fun x => if x ∈ Ω then F x else G x) =ᵐ[μ.restrict T]
      (Ω.indicator F + S.indicator G) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hT]
    filter_upwards [hcover] with x hx hxT
    by_cases hxΩ : x ∈ Ω
    · have : x ∉ S := fun hxS => Set.disjoint_left.1 hd hxΩ hxS
      simp [hxΩ, this]
    · have hxS : x ∈ S := (hx hxT).resolve_left hxΩ
      simp [hxΩ, hxS]
  refine ⟨(hI1.add hI2).congr hae.symm, ?_⟩
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, e1]
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, e2]

end Splitting

/-! ### The `L^p` norm of `(g ∘ Ψ) · DΨ` -/

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ψ : E → E} {U V : Set E}

/-- **`L^p` bound for the pull-back of a covector field.** For a `C¹` diffeomorphism `Ψ : U → V`
with `‖DΨ‖ ≤ M` and `|det DΨ| ≥ c > 0` on `U`:
`‖(g ∘ Ψ) · DΨ‖_{L^p(U)} ≤ M c^{-1/p} ‖g‖_{L^p(V)}`. -/
theorem C1DiffeoOn.eLpNorm_comp_clm_le (h : C1DiffeoOn Ψ U V) {M c : ℝ≥0} (hc : 0 < c)
    (hM : ∀ x ∈ U, ‖fderiv ℝ Ψ x‖ ≤ M) (hdet : ∀ x ∈ U, (c : ℝ) ≤ |(fderiv ℝ Ψ x).det|)
    {g : E → E →L[ℝ] ℝ} (hg : AEStronglyMeasurable g (μ.restrict V)) (p : ℝ≥0∞) :
    AEStronglyMeasurable (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) (μ.restrict U) ∧
    eLpNorm (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) p (μ.restrict U) ≤
      M * ((c : ℝ≥0∞)⁻¹ ^ (1 / p).toReal * eLpNorm g p (μ.restrict V)) := by
  have hgm : AEStronglyMeasurable (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) (μ.restrict U) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).aestronglyMeasurable_comp₂
      (h.aestronglyMeasurable_comp hc hdet hg)
      (h.continuousOn_fderiv.aestronglyMeasurable h.isOpen_source.measurableSet)
  refine ⟨hgm, ?_⟩
  have hb : eLpNorm (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) p (μ.restrict U) ≤
      M * eLpNorm (fun x => g (Ψ x)) p (μ.restrict U) := by
    have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hgm (c := (M : ℝ)) (g := fun x => g (Ψ x))
      ((ae_restrict_iff' h.isOpen_source.measurableSet).2 (ae_of_all _ fun x hx => by
        calc ‖(g (Ψ x)).comp (fderiv ℝ Ψ x)‖ ≤ ‖g (Ψ x)‖ * ‖fderiv ℝ Ψ x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M * ‖g (Ψ x)‖ := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))) p
    rwa [ENNReal.ofReal_coe_nnreal] at this
  exact hb.trans (mul_le_mul' le_rfl (h.eLpNorm_comp_le hc hdet hg p))

end Pullback

/-! ### Constants -/

/-- The constant `(K^n)^{1/p}` of the change of variables, `K = 1 + 2 ε M`, `n = dim E`. -/
def extConst (ε M : ℝ) (n : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 + 2 * ε * M) ^ n) ^ (1 / p).toReal

/-- The `L^p` constant of the glued function: `1 + K^{n/p}`. -/
def extConstU (ε M : ℝ) (n : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ := 1 + extConst ε M n p

/-- The `L^p` constant of the glued derivative: `1 + K · K^{n/p}`. -/
def extConstG (ε M : ℝ) (n : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (1 + 2 * ε * M) * extConst ε M n p

theorem extConst_lt_top (ε M : ℝ) (n : ℕ) (p : ℝ≥0∞) : extConst ε M n p < ⊤ :=
  (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).lt_top

theorem extConstU_lt_top (ε M : ℝ) (n : ℕ) (p : ℝ≥0∞) : extConstU ε M n p < ⊤ :=
  ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, extConst_lt_top ε M n p⟩

theorem extConstG_lt_top (ε M : ℝ) (n : ℕ) (p : ℝ≥0∞) : extConstG ε M n p < ⊤ :=
  ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (extConst_lt_top ε M n p)⟩

/-! ### The strip estimates -/

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- The constants of the change of variables `R` on the strip `{|d| < ε}`: `|det DR| ≥ c`,
`‖DR‖ ≤ K` and `c⁻¹ = K^n`, with `K = 1 + 2 ε M`. -/
theorem strip_data (h : C2Collar Ω δ U) {ε M : ℝ} (hε0 : 0 < ε) (hε : ε ≤ δ)
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M) :
    ∃ c : ℝ≥0, 0 < c ∧
      (∀ x, |signedDist Ω x| < ε → (c : ℝ) ≤ |(fderiv ℝ (collarReflection Ω) x).det|) ∧
      (∀ x, |signedDist Ω x| < ε →
        ‖fderiv ℝ (collarReflection Ω) x‖ ≤ ((1 + 2 * ε * M).toNNReal : ℝ≥0)) ∧
      (c : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 + 2 * ε * M) ^ Module.finrank ℝ E := by
  have hM0 := hessian_bound_nonneg h hM
  have hK0 : 0 < 1 + 2 * ε * M := by nlinarith [mul_nonneg hε0.le hM0]
  have hKp : 0 < (1 + 2 * ε * M).toNNReal := Real.toNNReal_pos.2 hK0
  refine ⟨((1 + 2 * ε * M).toNNReal)⁻¹ ^ Module.finrank ℝ E, pow_pos (inv_pos.2 hKp) _,
    fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := h.le_abs_det_fderiv_collarReflection hM hε hx
    rw [NNReal.coe_pow, NNReal.coe_inv, Real.coe_toNNReal _ hK0.le]
    exact this
  · have := h.norm_fderiv_collarReflection_le hM (hx.le.trans hε)
    refine this.trans ?_
    rw [Real.coe_toNNReal _ hK0.le]
    nlinarith [mul_le_mul_of_nonneg_right hx.le hM0]
  · rw [ENNReal.coe_pow, ENNReal.coe_inv hKp.ne', ← ENNReal.inv_pow, inv_inv]
    rfl

/-- **`L^p` bound for the glued function.** For `1 ≤ p` and `f` strongly measurable on `Ω`,
`‖extBar Ω f‖_{L^p(Ω_ε)} ≤ (1 + K^{n/p}) ‖f‖_{L^p(Ω)}`, `K = 1 + 2 ε M`. -/
theorem eLpNorm_extBar_le (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) {ε M : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ δ)
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {β : Type*} [NormedAddCommGroup β] {f : E → β}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    AEStronglyMeasurable (extBar Ω f) (μ.restrict {x | -ε < signedDist Ω x}) ∧
    eLpNorm (extBar Ω f) p (μ.restrict {x | -ε < signedDist Ω x}) ≤
      extConstU ε M (Module.finrank ℝ E) p * eLpNorm f p (μ.restrict Ω) := by
  obtain ⟨c, hc, hdet, -, hcinv⟩ := strip_data h hε0 hε hM
  have hdc : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  have hdiff := h.c1DiffeoOn_outer_inner hε
  have hVΩ : {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε} ⊆ Ω := fun x hx =>
    (collar_mem_iff_pos h).2 hx.1
  have hfV : AEStronglyMeasurable f (μ.restrict {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε}) :=
    hf.mono_measure (Measure.restrict_mono_set _ hVΩ)
  have hdet' : ∀ x ∈ {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0},
      (c : ℝ) ≤ |(fderiv ℝ (collarReflection Ω) x).det| := fun x hx =>
    hdet x (by rw [abs_lt]; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hGm := hdiff.aestronglyMeasurable_comp hc hdet' hfV
  obtain ⟨hm, hb⟩ := eLpNorm_ite_le (μ := μ) (p := p) (F := f)
    (G := fun x => f (collarReflection Ω x))
    h.isOpen_domain.measurableSet hdiff.isOpen_source.measurableSet
    (isOpen_lt continuous_const hdc).measurableSet
    (fun x hx => by
      have := (collar_mem_iff_pos h).1 hx
      change -ε < signedDist Ω x
      linarith)
    (fun x hx => hx.1)
    (Set.disjoint_left.2 fun x hxΩ hxS => by
      have := (collar_mem_iff_pos h).1 hxΩ
      linarith [hxS.2])
    (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (measure_signedDist_eq_zero (μ := μ) h hconv)] with x hx0 hxε
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl hxΩ
      · exact Or.inr ⟨hxε, lt_of_le_of_ne
          (not_lt.1 fun hh => hxΩ ((collar_mem_iff_pos h).2 hh)) hx0⟩)
    hf hGm hp
  refine ⟨hm, hb.trans ?_⟩
  have h2 := hdiff.eLpNorm_comp_le hc hdet' hfV p
  have h3 : eLpNorm f p (μ.restrict {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε}) ≤
      eLpNorm f p (μ.restrict Ω) := eLpNorm_mono_measure f (Measure.restrict_mono_set _ hVΩ)
  rw [hcinv] at h2
  calc eLpNorm f p (μ.restrict Ω) + eLpNorm (fun x => f (collarReflection Ω x)) p
        (μ.restrict {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0})
      ≤ 1 * eLpNorm f p (μ.restrict Ω) + extConst ε M (Module.finrank ℝ E) p *
        eLpNorm f p (μ.restrict Ω) := by
        rw [one_mul]
        exact add_le_add le_rfl (h2.trans (mul_le_mul' le_rfl h3))
    _ = extConstU ε M (Module.finrank ℝ E) p * eLpNorm f p (μ.restrict Ω) := by
        rw [extConstU, add_mul]

/-- **`L^p` bound for the glued derivative.** For `1 ≤ p` and `g` strongly measurable on `Ω`,
`‖extBarG Ω g‖_{L^p(Ω_ε)} ≤ (1 + K K^{n/p}) ‖g‖_{L^p(Ω)}`, `K = 1 + 2 ε M`. -/
theorem eLpNorm_extBarG_le (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) {ε M : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ δ)
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : E → E →L[ℝ] ℝ} (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    AEStronglyMeasurable (extBarG Ω g) (μ.restrict {x | -ε < signedDist Ω x}) ∧
    eLpNorm (extBarG Ω g) p (μ.restrict {x | -ε < signedDist Ω x}) ≤
      extConstG ε M (Module.finrank ℝ E) p * eLpNorm g p (μ.restrict Ω) := by
  obtain ⟨c, hc, hdet, hMn, hcinv⟩ := strip_data h hε0 hε hM
  have hdc : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  have hdiff := h.c1DiffeoOn_outer_inner hε
  have hVΩ : {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε} ⊆ Ω := fun x hx =>
    (collar_mem_iff_pos h).2 hx.1
  have hgV : AEStronglyMeasurable g (μ.restrict {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε}) :=
    hg.mono_measure (Measure.restrict_mono_set _ hVΩ)
  have hlt : ∀ x ∈ {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0}, |signedDist Ω x| < ε :=
    fun x hx => by rw [abs_lt]; exact ⟨hx.1, by linarith [hx.2]⟩
  have hdet' : ∀ x ∈ {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0},
      (c : ℝ) ≤ |(fderiv ℝ (collarReflection Ω) x).det| := fun x hx => hdet x (hlt x hx)
  have hMn' : ∀ x ∈ {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0},
      ‖fderiv ℝ (collarReflection Ω) x‖ ≤ ((1 + 2 * ε * M).toNNReal : ℝ≥0) :=
    fun x hx => hMn x (hlt x hx)
  obtain ⟨hGm, hGb⟩ := hdiff.eLpNorm_comp_clm_le hc hMn' hdet' hgV p
  obtain ⟨hm, hb⟩ := eLpNorm_ite_le (μ := μ) (p := p) (F := g)
    (G := fun x => (g (collarReflection Ω x)).comp (fderiv ℝ (collarReflection Ω) x))
    h.isOpen_domain.measurableSet hdiff.isOpen_source.measurableSet
    (isOpen_lt continuous_const hdc).measurableSet
    (fun x hx => by
      have := (collar_mem_iff_pos h).1 hx
      change -ε < signedDist Ω x
      linarith)
    (fun x hx => hx.1)
    (Set.disjoint_left.2 fun x hxΩ hxS => by
      have := (collar_mem_iff_pos h).1 hxΩ
      linarith [hxS.2])
    (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (measure_signedDist_eq_zero (μ := μ) h hconv)] with x hx0 hxε
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl hxΩ
      · exact Or.inr ⟨hxε, lt_of_le_of_ne
          (not_lt.1 fun hh => hxΩ ((collar_mem_iff_pos h).2 hh)) hx0⟩)
    hg hGm hp
  refine ⟨hm, hb.trans ?_⟩
  have h3 : eLpNorm g p (μ.restrict {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε}) ≤
      eLpNorm g p (μ.restrict Ω) := eLpNorm_mono_measure g (Measure.restrict_mono_set _ hVΩ)
  rw [hcinv] at hGb
  have e : ((((1 + 2 * ε * M).toNNReal : ℝ≥0)) : ℝ≥0∞) = ENNReal.ofReal (1 + 2 * ε * M) := rfl
  rw [e] at hGb
  calc eLpNorm g p (μ.restrict Ω) + eLpNorm
        (fun x => (g (collarReflection Ω x)).comp (fderiv ℝ (collarReflection Ω) x)) p
        (μ.restrict {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0})
      ≤ 1 * eLpNorm g p (μ.restrict Ω) + ENNReal.ofReal (1 + 2 * ε * M) *
        extConst ε M (Module.finrank ℝ E) p * eLpNorm g p (μ.restrict Ω) := by
        rw [one_mul]
        refine add_le_add le_rfl ?_
        rw [mul_assoc]
        exact hGb.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl h3))
    _ = extConstG ε M (Module.finrank ℝ E) p * eLpNorm g p (μ.restrict Ω) := by
        rw [extConstG, add_mul]

theorem extBar_sub (Ω : Set E) (u w : E → ℝ) :
    extBar Ω (fun x => u x - w x) = fun x => extBar Ω u x - extBar Ω w x := by
  funext x
  by_cases hx : x ∈ Ω <;> simp [extBar, hx]

theorem extBarG_sub (Ω : Set E) (g k : E → E →L[ℝ] ℝ) :
    extBarG Ω (fun x => g x - k x) = fun x => extBarG Ω g x - extBarG Ω k x := by
  funext x
  by_cases hx : x ∈ Ω <;> simp [extBarG, hx]

/-- **Gluing across the boundary (the extension to the outer strip).** Let `Ω` be a bounded convex
`C²` domain with collar `h : C2Collar Ω δ U`, `0 < ε ≤ δ`, `‖D(∇d)‖ ≤ M` on the collar,
`1 ≤ p < ∞`, and `(u, g) ∈ W^{1,p}(Ω)`. Then the function `extBar Ω u` (equal to `u` in `Ω` and to
`u ∘ R` outside) and the field `extBarG Ω g` (equal to `g` in `Ω` and to `(g ∘ R) · DR` outside)
form a `W^{1,p}` pair on `Ω_ε = {-ε < d}`, with
`‖extBar Ω u‖_{L^p(Ω_ε)} ≤ (1 + K^{n/p}) ‖u‖_{L^p(Ω)}` and
`‖extBarG Ω g‖_{L^p(Ω_ε)} ≤ (1 + K · K^{n/p}) ‖g‖_{L^p(Ω)}`, where `K = 1 + 2 ε M` and
`n = dim E` (the constants are `extConstU` and `extConstG`). -/
theorem memW1pOn_extBar (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {ε M : ℝ} (hε0 : 0 < ε) (hε : ε ≤ δ)
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {u : E → ℝ} {g : E → E →L[ℝ] ℝ}
    (hu : MemW1pOn μ Ω p u g) :
    MemW1pOn μ {x | -ε < signedDist Ω x} p (extBar Ω u) (extBarG Ω g) ∧
    eLpNorm (extBar Ω u) p (μ.restrict {x | -ε < signedDist Ω x}) ≤
      extConstU ε M (Module.finrank ℝ E) p * eLpNorm u p (μ.restrict Ω) ∧
    eLpNorm (extBarG Ω g) p (μ.restrict {x | -ε < signedDist Ω x}) ≤
      extConstG ε M (Module.finrank ℝ E) p * eLpNorm g p (μ.restrict Ω) := by
  have hdc : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  have hopen : IsOpen {x | -ε < signedDist Ω x} := isOpen_lt continuous_const hdc
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_contDiff_approx_of_convex hconv h.isOpen_domain hb hp
    hpt hu
  have hU' := eLpNorm_extBar_le (μ := μ) h hconv hε0 hε hM hp hu.1.aestronglyMeasurable
  have hG' := eLpNorm_extBarG_le (μ := μ) h hconv hε0 hε hM hp hu.2.1.aestronglyMeasurable
  have memU : MemLp (extBar Ω u) p (μ.restrict {x | -ε < signedDist Ω x}) :=
    lt_of_le_of_lt hU'.2
      (ENNReal.mul_lt_top (extConstU_lt_top _ _ _ _) hu.1.eLpNorm_lt_top)
  have memG : MemLp (extBarG Ω g) p (μ.restrict {x | -ε < signedDist Ω x}) :=
    lt_of_le_of_lt hG'.2
      (ENNReal.mul_lt_top (extConstG_lt_top _ _ _ _) hu.2.1.eLpNorm_lt_top)
  refine ⟨⟨memU, memG, ?_⟩, hU'.2, hG'.2⟩
  have hdiffU : ∀ n, AEStronglyMeasurable (fun x => w n x - u x) (μ.restrict Ω) := fun n =>
    ((hw1 n).continuous.aestronglyMeasurable).sub hu.1.aestronglyMeasurable
  have hdiffG : ∀ n, AEStronglyMeasurable (fun x => fderiv ℝ (w n) x - g x) (μ.restrict Ω) :=
    fun n => (((hw1 n).continuous_fderiv (by simp)).aestronglyMeasurable).sub
      hu.2.1.aestronglyMeasurable
  refine HasWeakDerivOn.of_tendsto_eLpNorm hopen hp (l := atTop)
    (un := fun n => extBar Ω (w n)) (gn := fun n => extBarG Ω fun x => fderiv ℝ (w n) x)
    (fun n => hasWeakDerivOn_extBar_of_contDiff h hconv hε0 hε hM ((hw1 n).of_le (by simp))
      (hw2 n))
    (locallyIntegrableOn_of_memLp memU hp) (locallyIntegrableOn_of_memLp memG hp) ?_ ?_
  · have hlim := ENNReal.Tendsto.const_mul (a := extConstU ε M (Module.finrank ℝ E) p) hw3
      (Or.inr (extConstU_lt_top _ _ _ _).ne)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => bot_le) fun k => ?_
    have := (eLpNorm_extBar_le (μ := μ) h hconv hε0 hε hM hp (hdiffU k)).2
    rw [extBar_sub] at this
    exact this
  · have hlim := ENNReal.Tendsto.const_mul (a := extConstG ε M (Module.finrank ℝ E) p) hw4
      (Or.inr (extConstG_lt_top _ _ _ _).ne)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => bot_le) fun k => ?_
    have := (eLpNorm_extBarG_le (μ := μ) h hconv hε0 hε hM hp (hdiffG k)).2
    rw [extBarG_sub] at this
    exact this

end Bounds

end

end AnalysisBase.Sobolev.OpenWeak
