/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# The Itô isometry (Øksendal, Lemma 3.1.5)

For a real Brownian motion `B` for a filtration `ℱ` (Øksendal, *Stochastic Differential
Equations*, Section 3.1), the integral of an elementary process has the `L²(P)` norm of the process
in `L²(dt ⊗ P)` (Lemma 3.1.5). The proof polarizes: for two generators `e 1_{[a, b)}` and
`f 1_{[c, d)}` with `a ≤ c`,
`E[e (B_b - B_a) f (B_d - B_c)] = E[e f] λ([a, b) ∩ [c, d))`, since the increments after `c` are
independent of `ℱ c`. The isometry then makes the extension of Definition 3.1.6 agree with the
elementary integral and be an isometry on the closure of the elementary processes.

## Main results

* `AnalysisBase.Stochastic.ElementaryGen.toLp_ae_eq`,
  `AnalysisBase.Stochastic.ElementaryGen.integral_ae_eq`: the class of a generator is its process
  and its integral is `e (B_b - B_a)` (Øksendal (3.1.10)).
* `AnalysisBase.Stochastic.norm_elementaryIntegral`: the Itô isometry for elementary processes
  (Øksendal, Lemma 3.1.5).
* `AnalysisBase.Stochastic.integral_sq_elementary`: the same, in Øksendal's form (3.1.11).
* `AnalysisBase.Stochastic.itoIntegralCLM_elementaryEmbedding`,
  `AnalysisBase.Stochastic.itoIntegral_elementary`: the Itô integral of Definition 3.1.6 extends
  the elementary integral.
* `AnalysisBase.Stochastic.norm_itoIntegralCLM`: the Itô isometry on the closure of the elementary
  processes (Øksendal, Definition 3.1.6 and Corollary 3.1.7).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace AnalysisBase.Stochastic

/-! ### Lebesgue measure on the time interval -/

/-- The inclusion `ℝ≥0 → ℝ` is a measurable embedding. -/
lemma measurableEmbedding_coe_nnreal' : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ici

/-- The measure `timeVolume S T` of an interval `[x, y)` inside `[S, T]` is its length (`0` if
`y ≤ x`). -/
lemma timeVolume_Ico {S T x y : ℝ≥0} (hx : S ≤ x) (hy : y ≤ T) :
    timeVolume S T (Set.Ico x y) = ENNReal.ofReal ((y : ℝ) - x) := by
  rw [timeVolume, Measure.restrict_apply measurableSet_Ico,
    measurableEmbedding_coe_nnreal'.comap_apply]
  have himage : ((↑) : ℝ≥0 → ℝ) '' (Set.Ico x y ∩ Set.Icc S T) = Set.Ico (x : ℝ) y := by
    ext r
    constructor
    · rintro ⟨s, ⟨hs, -⟩, rfl⟩
      exact ⟨NNReal.coe_le_coe.2 hs.1, NNReal.coe_lt_coe.2 hs.2⟩
    · rintro ⟨h1, h2⟩
      have hr : 0 ≤ r := x.2.trans h1
      have hxr : x ≤ ⟨r, hr⟩ := NNReal.coe_le_coe.1 h1
      have hry : (⟨r, hr⟩ : ℝ≥0) < y := NNReal.coe_lt_coe.1 h2
      exact ⟨⟨r, hr⟩, ⟨⟨hxr, hry⟩, hx.trans hxr, hry.le.trans hy⟩, rfl⟩
  rw [himage, Real.volume_Ico]

/-- Lebesgue measure on `[S, T]` is finite. -/
instance isFiniteMeasure_timeVolume (S T : ℝ≥0) : IsFiniteMeasure (timeVolume S T) := by
  rw [timeVolume, isFiniteMeasure_restrict, measurableEmbedding_coe_nnreal'.comap_apply]
  refine (lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top (a := (S : ℝ)) (b := T))).ne
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨NNReal.coe_le_coe.2 hr.1, NNReal.coe_le_coe.2 hr.2⟩

/-- The overlap of `[a, b)` and `[c, d)` inside `[S, T]`, for `a ≤ c ≤ d`, has length
`min (max b c) d - c`. -/
private lemma timeVolume_real_Ico_inter_Ico {S T a b c d : ℝ≥0} (ha : S ≤ a) (hb : b ≤ T)
    (hac : a ≤ c) (hcd : c ≤ d) :
    (timeVolume S T).real (Set.Ico a b ∩ Set.Ico c d) = ((min (max b c) d : ℝ≥0) : ℝ) - c := by
  rw [Set.Ico_inter_Ico, measureReal_def,
    timeVolume_Ico (le_sup_of_le_left ha) (inf_le_of_left_le hb), ENNReal.toReal_ofReal',
    sup_eq_right.2 hac]
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc, min_eq_left hcd, sub_self, max_eq_right]
    have : b ⊓ d ≤ c := inf_le_of_left_le hbc
    exact sub_nonpos.2 (by exact_mod_cast this)
  · rw [max_eq_left hcb, max_eq_left]
    have : c ≤ b ⊓ d := le_inf hcb hcd
    exact sub_nonneg.2 (by exact_mod_cast this)

/-! ### Generators -/

section Generators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0}

/-- The coefficient of a generator is measurable. -/
lemma ElementaryGen.measurable_e' (g : ElementaryGen ℱ S T) : Measurable g.e :=
  g.measurable_e.mono (ℱ.le g.a) le_rfl

/-- The process of a generator is jointly measurable. -/
lemma ElementaryGen.measurable_process (g : ElementaryGen ℱ S T) :
    Measurable (Function.uncurry g.process) :=
  ((measurable_one.indicator measurableSet_Ico).comp measurable_fst).mul
    (g.measurable_e'.comp measurable_snd)

/-- The process of a generator is bounded by a bound of its coefficient. -/
lemma ElementaryGen.abs_process_le (g : ElementaryGen ℱ S T) {C : ℝ}
    (hC : ∀ ω, |g.e ω| ≤ C) (t : ℝ≥0) (ω : Ω) : |g.process t ω| ≤ C := by
  simp only [ElementaryGen.process, Set.indicator_apply, Pi.one_apply]
  split_ifs
  · simpa using hC ω
  · simpa using (abs_nonneg _).trans (hC ω)

/-- The process of a generator is square integrable for a finite `P`. -/
lemma ElementaryGen.memLp_process (g : ElementaryGen ℱ S T) (P : Measure Ω)
    [IsFiniteMeasure P] : MemLp (Function.uncurry g.process) 2 ((timeVolume S T).prod P) := by
  obtain ⟨C, hC⟩ := g.bounded_e
  exact MemLp.of_bound g.measurable_process.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact g.abs_process_le hC x.1 x.2)

end Generators

/-- The class in `L²(dt ⊗ P)` of a generator is its process `e(ω) 1_{[a, b)}(t)`, for a finite
`P`. -/
theorem ElementaryGen.toLp_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S T : ℝ≥0} (g : ElementaryGen ℱ S T) (P : Measure Ω) [IsFiniteMeasure P] :
    g.toLp P =ᵐ[(timeVolume S T).prod P] Function.uncurry g.process := by
  have h := g.memLp_process P
  rw [ElementaryGen.toLp, dite_eq_left h]
  exact h.coeFn_toLp

/-! ### Increments of the Brownian motion -/

section Increments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- An increment of the Brownian motion is measurable. -/
lemma IsFilteredPreBrownianReal.measurable_inc (hB : IsFilteredPreBrownianReal B ℱ P)
    (s t : ℝ≥0) : Measurable fun ω ↦ B t ω - B s ω :=
  ((hB.adapted t).mono (ℱ.le t) le_rfl).sub ((hB.adapted s).mono (ℱ.le s) le_rfl)

/-- An increment of the Brownian motion is square integrable. -/
lemma IsFilteredPreBrownianReal.memLp_inc (hB : IsFilteredPreBrownianReal B ℱ P)
    (s t : ℝ≥0) : MemLp (fun ω ↦ B t ω - B s ω) 2 P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.sub
    (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

/-- An `ℱ u`-measurable random variable is independent of the increment `B v - B u`, `u ≤ v`. -/
lemma IsFilteredPreBrownianReal.indepFun_inc (hB : IsFilteredPreBrownianReal B ℱ P)
    {u v : ℝ≥0} (huv : u ≤ v) {Z : Ω → ℝ} (hZ : Measurable[ℱ u] Z) :
    Z ⟂ᵢ[P] fun ω ↦ B v ω - B u ω :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (hB.indep_sub u v huv).symm hZ.comap_le)

/-- The mean square increment of the Brownian motion over `[s, t]` is `t - s` (Øksendal,
(2.2.10), `n = 1`). -/
lemma IsFilteredPreBrownianReal.integral_inc_sq (hB : IsFilteredPreBrownianReal B ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) : ∫ ω, (B t ω - B s ω) ^ 2 ∂P = (t : ℝ) - s := by
  have hlaw : HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P :=
    hB.hasLaw_sub t s
  have h0 : P[fun ω ↦ B t ω - B s ω] = 0 := by
    rw [hlaw.integral_eq, integral_id_gaussianReal]
  have hdist : ((nndist (t : ℝ) (s : ℝ) : ℝ≥0) : ℝ) = (t : ℝ) - s := by
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
  rw [← variance_of_integral_eq_zero hlaw.aemeasurable h0, hlaw.variance_eq,
    variance_id_gaussianReal, hdist]

/-- `E[Z (B_v - B_u)] = 0` for `u ≤ v` and an `ℱ u`-measurable `Z`. -/
lemma IsFilteredPreBrownianReal.integral_mul_inc (hB : IsFilteredPreBrownianReal B ℱ P)
    {u v : ℝ≥0} (huv : u ≤ v) {Z : Ω → ℝ} (hZ : Measurable[ℱ u] Z) :
    ∫ ω, Z ω * (B v ω - B u ω) ∂P = 0 := by
  rw [(hB.indepFun_inc huv hZ).integral_fun_mul_eq_mul_integral
    (hZ.mono (ℱ.le u) le_rfl).aestronglyMeasurable (hB.measurable_inc u v).aestronglyMeasurable,
    integral_sub (hB.integrable_eval v) (hB.integrable_eval u), hB.integral_eval,
    hB.integral_eval, sub_zero, mul_zero]

/-- `E[Z (B_v - B_u)²] = E[Z] (v - u)` for `u ≤ v` and an `ℱ u`-measurable `Z`. -/
lemma IsFilteredPreBrownianReal.integral_mul_inc_sq (hB : IsFilteredPreBrownianReal B ℱ P)
    {u v : ℝ≥0} (huv : u ≤ v) {Z : Ω → ℝ} (hZ : Measurable[ℱ u] Z) :
    ∫ ω, Z ω * (B v ω - B u ω) ^ 2 ∂P = (∫ ω, Z ω ∂P) * ((v : ℝ) - u) := by
  have hind : Z ⟂ᵢ[P] fun ω ↦ (B v ω - B u ω) ^ 2 :=
    (hB.indepFun_inc huv hZ).comp measurable_id (measurable_id.pow_const 2)
  rw [hind.integral_fun_mul_eq_mul_integral (hZ.mono (ℱ.le u) le_rfl).aestronglyMeasurable
    ((hB.measurable_inc u v).pow_const 2).aestronglyMeasurable, hB.integral_inc_sq huv]

/-- A bounded random variable times two increments of the Brownian motion is integrable. -/
private lemma IsFilteredPreBrownianReal.integrable_mul_inc_mul_inc
    (hB : IsFilteredPreBrownianReal B ℱ P) {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P) {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) (r s t u : ℝ≥0) :
    Integrable (fun ω ↦ Z ω * ((B s ω - B r ω) * (B u ω - B t ω))) P :=
  ((hB.memLp_inc r s).integrable_mul (hB.memLp_inc t u)).bdd_mul hZ
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

/-- `E[Z (B_x - B_c)(B_y - B_c)] = E[Z] (x - c)` for `c ≤ x ≤ y` and a bounded `ℱ c`-measurable
`Z`. -/
private lemma IsFilteredPreBrownianReal.integral_mul_inc_mul_inc_of_le
    (hB : IsFilteredPreBrownianReal B ℱ P) {c x y : ℝ≥0} (hcx : c ≤ x) (hxy : x ≤ y)
    {Z : Ω → ℝ} (hZ : Measurable[ℱ c] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * ((B x ω - B c ω) * (B y ω - B c ω)) ∂P = (∫ ω, Z ω ∂P) * ((x : ℝ) - c) := by
  have hZm : AEStronglyMeasurable Z P := (hZ.mono (ℱ.le c) le_rfl).aestronglyMeasurable
  have hZx : Measurable[ℱ x] fun ω ↦ Z ω * (B x ω - B c ω) :=
    (hZ.mono (ℱ.mono hcx) le_rfl).mul ((hB.adapted x).sub ((hB.adapted c).mono (ℱ.mono hcx) le_rfl))
  calc ∫ ω, Z ω * ((B x ω - B c ω) * (B y ω - B c ω)) ∂P
      = ∫ ω, (Z ω * ((B x ω - B c ω) * (B y ω - B x ω)) +
          Z ω * ((B x ω - B c ω) * (B x ω - B c ω))) ∂P := by
        congr 1; funext ω; ring
    _ = ∫ ω, Z ω * ((B x ω - B c ω) * (B y ω - B x ω)) ∂P +
          ∫ ω, Z ω * ((B x ω - B c ω) * (B x ω - B c ω)) ∂P :=
        integral_add (hB.integrable_mul_inc_mul_inc hZm hC c x x y)
          (hB.integrable_mul_inc_mul_inc hZm hC c x c x)
    _ = 0 + (∫ ω, Z ω ∂P) * ((x : ℝ) - c) := by
        congr 1
        · rw [← hB.integral_mul_inc hxy hZx]
          congr 1; funext ω; ring
        · rw [← hB.integral_mul_inc_sq hcx hZ]
          congr 1; funext ω; ring
    _ = (∫ ω, Z ω ∂P) * ((x : ℝ) - c) := zero_add _

/-- `E[Z (B_x - B_c)(B_y - B_c)] = E[Z] (min x y - c)` for `c ≤ x`, `c ≤ y` and a bounded
`ℱ c`-measurable `Z`: the conditional covariance of the increments after `c`. -/
private lemma IsFilteredPreBrownianReal.integral_mul_inc_mul_inc_same
    (hB : IsFilteredPreBrownianReal B ℱ P) {c x y : ℝ≥0} (hcx : c ≤ x) (hcy : c ≤ y)
    {Z : Ω → ℝ} (hZ : Measurable[ℱ c] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * ((B x ω - B c ω) * (B y ω - B c ω)) ∂P =
      (∫ ω, Z ω ∂P) * (((min x y : ℝ≥0) : ℝ) - c) := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    exact hB.integral_mul_inc_mul_inc_of_le hcx hxy hZ hC
  · rw [min_eq_right hyx, ← hB.integral_mul_inc_mul_inc_of_le hcy hyx hZ hC]
    congr 1; funext ω; ring

/-- `E[Z (B_b - B_a)(B_d - B_c)] = E[Z] (min (max b c) d - c)` for `a ≤ c ≤ d` and a bounded
`ℱ c`-measurable `Z`. -/
private lemma IsFilteredPreBrownianReal.integral_mul_inc_mul_inc
    (hB : IsFilteredPreBrownianReal B ℱ P) {a b c d : ℝ≥0} (hac : a ≤ c) (hcd : c ≤ d)
    {Z : Ω → ℝ} (hZ : Measurable[ℱ c] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * ((B b ω - B a ω) * (B d ω - B c ω)) ∂P =
      (∫ ω, Z ω ∂P) * (((min (max b c) d : ℝ≥0) : ℝ) - c) := by
  have hZm : AEStronglyMeasurable Z P := (hZ.mono (ℱ.le c) le_rfl).aestronglyMeasurable
  rcases le_total b c with hbc | hcb
  · -- The increment over `[a, b]` is known at time `c`.
    rw [max_eq_right hbc, min_eq_left hcd, sub_self, mul_zero]
    have hZc : Measurable[ℱ c] fun ω ↦ Z ω * (B b ω - B a ω) :=
      hZ.mul (((hB.adapted b).mono (ℱ.mono hbc) le_rfl).sub
        ((hB.adapted a).mono (ℱ.mono hac) le_rfl))
    rw [← hB.integral_mul_inc hcd hZc]
    congr 1; funext ω; ring
  · -- Split the increment over `[a, b]` at `c`.
    rw [max_eq_left hcb]
    have hZc : Measurable[ℱ c] fun ω ↦ Z ω * (B c ω - B a ω) :=
      hZ.mul ((hB.adapted c).sub ((hB.adapted a).mono (ℱ.mono hac) le_rfl))
    calc ∫ ω, Z ω * ((B b ω - B a ω) * (B d ω - B c ω)) ∂P
        = ∫ ω, (Z ω * ((B c ω - B a ω) * (B d ω - B c ω)) +
            Z ω * ((B b ω - B c ω) * (B d ω - B c ω))) ∂P := by
          congr 1; funext ω; ring
      _ = ∫ ω, Z ω * ((B c ω - B a ω) * (B d ω - B c ω)) ∂P +
            ∫ ω, Z ω * ((B b ω - B c ω) * (B d ω - B c ω)) ∂P :=
          integral_add (hB.integrable_mul_inc_mul_inc hZm hC a c c d)
            (hB.integrable_mul_inc_mul_inc hZm hC c b c d)
      _ = 0 + (∫ ω, Z ω ∂P) * (((min b d : ℝ≥0) : ℝ) - c) := by
          congr 1
          · rw [← hB.integral_mul_inc hcd hZc]
            congr 1; funext ω; ring
          · exact hB.integral_mul_inc_mul_inc_same hcb hcd hZ hC
      _ = (∫ ω, Z ω ∂P) * (((min b d : ℝ≥0) : ℝ) - c) := zero_add _

/-- The integrand `e (B_b - B_a)` of a generator is square integrable. -/
lemma ElementaryGen.memLp_integrand (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (g : ElementaryGen ℱ S T) : MemLp (fun ω ↦ g.e ω * (B g.b ω - B g.a ω)) 2 P := by
  obtain ⟨C, hC⟩ := g.bounded_e
  have he : MemLp g.e ⊤ P := memLp_top_of_bound g.measurable_e'.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
  exact he.mul (hB.memLp_inc g.a g.b)

end Increments

/-- The integral of a generator is `e (B_b - B_a)` (Øksendal (3.1.10)), for a Brownian motion for
`ℱ`. -/
theorem ElementaryGen.integral_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (g : ElementaryGen ℱ S T) :
    g.integral B P =ᵐ[P] fun ω ↦ g.e ω * (B g.b ω - B g.a ω) := by
  have h := g.memLp_integrand hB
  rw [ElementaryGen.integral, dite_eq_left h]
  exact h.coeFn_toLp

/-! ### Inner products of generators -/

section Inner

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {S T : ℝ≥0}

/-- The inner product in `L²(dt ⊗ P)` of the classes of two generators. -/
private lemma ElementaryGen.inner_toLp (g h : ElementaryGen ℱ S T) [IsFiniteMeasure P] :
    ⟪g.toLp P, h.toLp P⟫ =
      (timeVolume S T).real (Set.Ico g.a g.b ∩ Set.Ico h.a h.b) * ∫ ω, g.e ω * h.e ω ∂P := by
  rw [L2.inner_def]
  have hfun : ∀ᵐ z ∂((timeVolume S T).prod P), ⟪g.toLp P z, h.toLp P z⟫ =
      (Set.Ico g.a g.b ∩ Set.Ico h.a h.b).indicator 1 z.1 * (g.e z.2 * h.e z.2) := by
    filter_upwards [g.toLp_ae_eq P, h.toLp_ae_eq P] with z hg hh
    rw [hg, hh, Set.inter_indicator_one]
    simp only [Function.uncurry, ElementaryGen.process, RCLike.inner_apply, conj_trivial,
      Pi.mul_apply]
    ring
  rw [integral_congr_ae hfun,
    integral_prod_mul (f := (Set.Ico g.a g.b ∩ Set.Ico h.a h.b).indicator 1)
      (g := fun ω ↦ g.e ω * h.e ω),
    integral_indicator_one (measurableSet_Ico.inter measurableSet_Ico)]

/-- The inner product in `L²(P)` of the integrals of two generators. -/
private lemma ElementaryGen.inner_integral (hB : IsFilteredPreBrownianReal B ℱ P)
    (g h : ElementaryGen ℱ S T) :
    ⟪g.integral B P, h.integral B P⟫ =
      ∫ ω, g.e ω * h.e ω * ((B g.b ω - B g.a ω) * (B h.b ω - B h.a ω)) ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.integral_ae_eq hB, h.integral_ae_eq hB] with ω hg hh
  rw [hg, hh]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The polarized Itô isometry for two generators with `g.a ≤ h.a`. -/
private lemma ElementaryGen.inner_integral_eq_of_le (hB : IsFilteredPreBrownianReal B ℱ P)
    (g h : ElementaryGen ℱ S T) (hgh : g.a ≤ h.a) :
    ⟪g.integral B P, h.integral B P⟫ = ⟪g.toLp P, h.toLp P⟫ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Cg, hCg⟩ := g.bounded_e
  obtain ⟨Ch, hCh⟩ := h.bounded_e
  have hZ : Measurable[ℱ h.a] fun ω ↦ g.e ω * h.e ω :=
    (g.measurable_e.mono (ℱ.mono hgh) le_rfl).mul h.measurable_e
  have hC : ∀ ω, |g.e ω * h.e ω| ≤ Cg * Ch := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hCg ω) (hCh ω) (abs_nonneg _) ((abs_nonneg _).trans (hCg ω))
  rw [g.inner_integral hB h, g.inner_toLp h,
    timeVolume_real_Ico_inter_Ico g.le_a g.b_le hgh h.a_le_b,
    hB.integral_mul_inc_mul_inc hgh h.a_le_b hZ hC, mul_comm]

/-- The polarized Itô isometry for two generators: the inner product of their integrals in `L²(P)`
is the inner product of their classes in `L²(dt ⊗ P)`. -/
private lemma ElementaryGen.inner_integral_eq (hB : IsFilteredPreBrownianReal B ℱ P)
    (g h : ElementaryGen ℱ S T) :
    ⟪g.integral B P, h.integral B P⟫ = ⟪g.toLp P, h.toLp P⟫ := by
  rcases le_total g.a h.a with hgh | hhg
  · exact g.inner_integral_eq_of_le hB h hgh
  · rw [real_inner_comm, h.inner_integral_eq_of_le hB g hhg, real_inner_comm]

end Inner

/-- **The Itô isometry for elementary processes** (Øksendal, Lemma 3.1.5): the `L²(P)` norm of the
integral of an elementary process is the `L²(dt ⊗ P)` norm of the process. -/
theorem norm_elementaryIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (φ : ElementaryGen ℱ S T →₀ ℝ) :
    ‖elementaryIntegral B ℱ P S T φ‖ = ‖elementaryEmbedding ℱ P S T φ‖ := by
  have hinner : ⟪elementaryIntegral B ℱ P S T φ, elementaryIntegral B ℱ P S T φ⟫ =
      ⟪elementaryEmbedding ℱ P S T φ, elementaryEmbedding ℱ P S T φ⟫ := by
    simp only [elementaryIntegral, elementaryEmbedding, Finsupp.linearCombination_apply,
      Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      ElementaryGen.inner_integral_eq hB]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hinner

/-! ### Elementary processes as functions -/

section Functions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {S T : ℝ≥0}

/-- The integral of an elementary process is a.e. the explicit sum (3.1.10). -/
lemma elementaryIntegral_ae_eq (hB : IsFilteredPreBrownianReal B ℱ P)
    (φ : ElementaryGen ℱ S T →₀ ℝ) :
    elementaryIntegral B ℱ P S T φ =ᵐ[P]
      fun ω ↦ φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω)) := by
  rw [elementaryIntegral, Finsupp.linearCombination_apply, Finsupp.sum]
  have h2 : ∀ᵐ ω ∂P, ∀ g ∈ φ.support,
      (φ g • g.integral B P) ω = φ g * (g.e ω * (B g.b ω - B g.a ω)) := by
    rw [Filter.eventually_all_finset]
    intro g _
    filter_upwards [Lp.coeFn_smul (φ g) (g.integral B P), g.integral_ae_eq hB] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum φ.support (fun g ↦ φ g • g.integral B P), h2]
    with ω h1 h2
  rw [h1, Finsupp.sum]
  exact Finset.sum_congr rfl h2

/-- The class of an elementary process is a.e. the explicit process, for a finite `P`. -/
lemma elementaryEmbedding_ae_eq [IsFiniteMeasure P] (φ : ElementaryGen ℱ S T →₀ ℝ) :
    elementaryEmbedding ℱ P S T φ =ᵐ[(timeVolume S T).prod P]
      Function.uncurry fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω := by
  rw [elementaryEmbedding, Finsupp.linearCombination_apply, Finsupp.sum]
  have h2 : ∀ᵐ z ∂((timeVolume S T).prod P), ∀ g ∈ φ.support,
      (φ g • g.toLp P) z = φ g * g.process z.1 z.2 := by
    rw [Filter.eventually_all_finset]
    intro g _
    filter_upwards [Lp.coeFn_smul (φ g) (g.toLp P), g.toLp_ae_eq P] with z h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  filter_upwards [Lp.coeFn_fun_finsetSum φ.support (fun g ↦ φ g • g.toLp P), h2]
    with z h1 h2
  rw [h1]
  exact Finset.sum_congr rfl h2

end Functions

/-- **The Itô isometry for elementary processes**, in Øksendal's form (3.1.11): for the elementary
process `φ = ∑ c_g e_g 1_{[a_g, b_g)}`,
`E[(∑ c_g e_g (B_{b_g} - B_{a_g}))²] = E[∫_S^T φ(t)² dt]`. -/
theorem integral_sq_elementary {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (φ : ElementaryGen ℱ S T →₀ ℝ) :
    ∫ ω, (φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω))) ^ 2 ∂P =
      ∫ ω, ∫ t, (φ.sum fun g c ↦ c * g.process t ω) ^ 2 ∂(timeVolume S T) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hL : ‖elementaryIntegral B ℱ P S T φ‖ ^ 2 =
      ∫ ω, (φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω))) ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [elementaryIntegral_ae_eq hB φ] with ω hω
    rw [hω]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hae := elementaryEmbedding_ae_eq (P := P) φ
  have hR : ‖elementaryEmbedding ℱ P S T φ‖ ^ 2 =
      ∫ z, (Function.uncurry (fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω) z) ^ 2
        ∂((timeVolume S T).prod P) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hint : Integrable
      (fun z ↦ (Function.uncurry (fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω) z) ^ 2)
      ((timeVolume S T).prod P) :=
    ((Lp.memLp (elementaryEmbedding ℱ P S T φ)).ae_eq hae).integrable_sq
  rw [← hL, norm_elementaryIntegral hB φ, hR, integral_prod_symm _ hint]
  rfl

/-! ### The extension of Definition 3.1.6 -/

/-- The elementary processes are dense in their closure. -/
lemma denseRange_elementaryEmbedding_codRestrict {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S T : ℝ≥0) :
    DenseRange ((elementaryEmbedding ℱ P S T).codRestrict (elementaryClosure ℱ P S T)
      fun x ↦ Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)) := by
  refine (Topology.IsEmbedding.subtypeVal.isInducing.dense_iff).2 fun x ↦ ?_
  have hx : (x : Lp ℝ 2 ((timeVolume S T).prod P)) ∈
      closure (Set.range (elementaryEmbedding ℱ P S T)) := by
    have hx2 : (x : Lp ℝ 2 ((timeVolume S T).prod P)) ∈
        (LinearMap.range (elementaryEmbedding ℱ P S T)).topologicalClosure := x.2
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at hx2
  rw [← Set.range_comp]
  exact hx

/-- The Itô integral of Definition 3.1.6 extends the elementary integral: at the class of an
elementary process it is the integral (3.1.10). -/
theorem itoIntegralCLM_elementaryEmbedding {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (φ : ElementaryGen ℱ S T →₀ ℝ) :
    itoIntegralCLM B ℱ P S T ⟨elementaryEmbedding ℱ P S T φ,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ φ)⟩ =
      elementaryIntegral B ℱ P S T φ :=
  LinearMap.extendOfNorm_eq (denseRange_elementaryEmbedding_codRestrict ℱ P S T)
    ⟨1, fun x ↦ by rw [one_mul]; exact (norm_elementaryIntegral hB x).le⟩ φ

/-- **The Itô isometry on the closure of the elementary processes** (Øksendal, Definition 3.1.6;
Corollary 3.1.7 for the classes in that closure): the `L²(P)` norm of the integral of a class is its
`L²(dt ⊗ P)` norm. -/
theorem norm_itoIntegralCLM {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (F : elementaryClosure ℱ P S T) :
    ‖itoIntegralCLM B ℱ P S T F‖ = ‖(F : Lp ℝ 2 ((timeVolume S T).prod P))‖ := by
  refine (denseRange_elementaryEmbedding_codRestrict ℱ P S T).induction_on F
    (isClosed_eq (itoIntegralCLM B ℱ P S T).continuous.norm continuous_subtype_val.norm)
    fun φ ↦ ?_
  exact (congrArg norm (itoIntegralCLM_elementaryEmbedding hB φ)).trans
    (norm_elementaryIntegral hB φ)

/-- The Itô integral of an elementary process, as a process (Øksendal (3.1.10) and
Definition 3.1.6): `∫_S^T φ dB = ∑ c_g e_g (B_{b_g} - B_{a_g})` almost surely, for
`φ = ∑ c_g e_g 1_{[a_g, b_g)}`. -/
theorem itoIntegral_elementary {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (φ : ElementaryGen ℱ S T →₀ ℝ) :
    itoIntegral B ℱ P S T (fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω) =ᵐ[P]
      fun ω ↦ φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hae := elementaryEmbedding_ae_eq (P := P) φ
  have hmem : MemLp (Function.uncurry fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω) 2
      ((timeVolume S T).prod P) :=
    (Lp.memLp (elementaryEmbedding ℱ P S T φ)).ae_eq hae
  have heq : hmem.toLp _ = elementaryEmbedding ℱ P S T φ :=
    Lp.ext (hmem.coeFn_toLp.trans hae.symm)
  have hcl : hmem.toLp _ ∈ elementaryClosure ℱ P S T :=
    heq ▸ Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ φ)
  rw [itoIntegral, dite_eq_left hmem, dite_eq_left hcl]
  have hsub : (⟨hmem.toLp _, hcl⟩ : elementaryClosure ℱ P S T) =
      ⟨elementaryEmbedding ℱ P S T φ,
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ φ)⟩ :=
    Subtype.ext heq
  rw [hsub, itoIntegralCLM_elementaryEmbedding hB φ]
  exact elementaryIntegral_ae_eq hB φ

end AnalysisBase.Stochastic
