/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Domains.PeriodicConvolution
import AnalysisBase.Domains.TorusSmoothing
import AnalysisBase.Lp.MinkowskiIntegral

/-!
# One-sided (half) mollification on the periodic cylinder

For a function `f` on the cylinder `ℝ × 𝕋ᵈ` we work with its Euclidean periodic lift
`periodicLift f (t, x) = f (t, [x])` on `ℝ × ℝᵈ`. The half mollifier with a kernel `k` on
`ℝ × ℝᵈ` is `halfMollify k f z = ∫ f̃(z + v) k(v) dv`. With the kernel of Gomes–Üçer
(`main.tex` 1239), supported in `[0,τ] × closedBall 0 ξ`, this is
`∫_t^∞ ∫ f(t',x') K_{ξ,τ}(t',x';t,x) dx' dt'` (equation `eq:upsilon-mollified`).

* `periodicLift`, `halfMollify`;
* `locallyIntegrable_periodicLift`: the lift of a function integrable on every bounded time strip
  is locally integrable;
* `contDiff_halfMollify`, `halfMollifyTest`: the half mollification is smooth and periodic, hence a
  `C1PeriodicTest`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The Euclidean periodic lift of a function on the cylinder. -/
def periodicLift (f : ℝ × UnitAddTorus (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (p.1, torusQuotient d p.2)

theorem periodicLift_add_shift (f : ℝ × UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    periodicLift f (t, x + shift n) = periodicLift f (t, x) := by
  unfold periodicLift
  simp only
  congr 2
  exact quotient_integer x n

theorem measurable_periodicLift {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (periodicLift f) :=
  hf.comp (measurable_fst.prodMk ((torusQuotient_continuous d).measurable.comp measurable_snd))

/-- The lift of a function integrable on one time strip is integrable on that strip times the
`n`-th lattice translate of the cell. -/
theorem integrableOn_periodicLift_translate {f : ℝ × UnitAddTorus (Fin d) → ℝ} {I : Set ℝ}
    (hf : Integrable f ((volume.restrict I).prod (torusMeasure d))) (n : Fin d → ℤ) :
    Integrable (periodicLift f)
      ((volume.restrict I).prod (volume.restrict (translate n))) := by
  have h1 : MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, torusQuotient d p.2))
      ((volume.restrict I).prod (volume.restrict (cell d)))
      ((volume.restrict I).prod (torusMeasure d)) :=
    (MeasurePreserving.id (volume.restrict I)).prod (torusQuotient_measurePreserving d)
  have h2 : Integrable (periodicLift f)
      ((volume.restrict I).prod (volume.restrict (cell d))) :=
    h1.integrable_comp_of_integrable hf
  have h3 : MeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, p.2 + shift n))
      ((volume.restrict I).prod (volume.restrict (cell d)))
      ((volume.restrict I).prod (volume.restrict (translate n))) :=
    (MeasurePreserving.id (volume.restrict I)).prod (translate_measurePreserving n)
  have h4 : MeasurableEmbedding
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, p.2 + shift n)) :=
    MeasurableEmbedding.id.prodMap (Homeomorph.addRight (shift n)).measurableEmbedding
  rw [← h3.integrable_comp_emb h4]
  refine h2.congr (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply]
  exact (periodicLift_add_shift f p.1 p.2 n).symm

/-- The lift of a function integrable on every bounded time strip is locally integrable. -/
theorem locallyIntegrable_periodicLift {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : ∀ R : ℝ, Integrable f ((volume.restrict (Icc (-R) R)).prod (torusMeasure d))) :
    LocallyIntegrable (periodicLift f) volume := by
  intro p
  refine ⟨Icc (p.1 - 1) (p.1 + 1) ×ˢ Metric.closedBall p.2 1, ?_, ?_⟩
  · exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Metric.closedBall_mem_nhds _
      one_pos)
  set M : ℤ := ⌈‖p.2‖⌉ + 3 with hM
  set S : Set (Fin d → ℤ) := Set.pi univ (fun _ => Icc (-M) M) with hS
  have hSfin : S.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  set R : ℝ := |p.1| + 1 with hR
  have hsub : Icc (p.1 - 1) (p.1 + 1) ×ˢ Metric.closedBall p.2 1 ⊆
      ⋃ n ∈ S, Icc (-R) R ×ˢ PeriodicYoung.translate n := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hx' : x ∈ ⋃ n, translate n := by rw [iUnion_translate]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
    refine mem_biUnion (x := n) ?_ ⟨?_, hn⟩
    · intro i _
      have hxi : |x i| ≤ ‖p.2‖ + 1 := by
        have h1 : |x i| ≤ ‖x‖ := by
          simpa using PiLp.norm_apply_le x i
        have h2 : ‖x‖ ≤ ‖p.2‖ + 1 := by
          have := mem_closedBall_iff_norm.1 hx
          calc ‖x‖ = ‖(x - p.2) + p.2‖ := by congr 1; abel
            _ ≤ ‖x - p.2‖ + ‖p.2‖ := norm_add_le _ _
            _ ≤ 1 + ‖p.2‖ := by linarith
            _ = _ := by ring
        linarith
      obtain ⟨hn1, hn2⟩ := (mem_translate_iff n x).1 hn i
      have hc := Int.le_ceil ‖p.2‖
      have hM' : (M : ℝ) = ⌈‖p.2‖⌉ + 3 := by rw [hM]; push_cast; ring
      rw [abs_le] at hxi
      constructor
      · have : (-(M : ℝ)) ≤ n i := by linarith [hxi.1]
        exact_mod_cast this
      · have : (n i : ℝ) ≤ M := by linarith [hxi.2]
        exact_mod_cast this
    · rw [mem_Icc, hR]
      obtain ⟨h1, h2⟩ := ht
      constructor <;> cases abs_cases p.1 <;> linarith
  have hint : IntegrableOn (periodicLift f)
      (⋃ n ∈ S, Icc (-R) R ×ˢ PeriodicYoung.translate n) volume := by
    refine (integrableOn_finite_biUnion hSfin).2 fun n _ => ?_
    have := integrableOn_periodicLift_translate (hf R) n
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact this
  exact hint.mono_set hsub

instance volume_prod_isAddLeftInvariant :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

instance volume_prod_isAddHaarMeasure :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The half mollification of `f` with the kernel `k`: `z ↦ ∫ f̃(z + v) k(v) dv`, where `f̃` is the
periodic lift. With `k = halfKernel ..` (support in `[0,τ] × closedBall 0 ξ`) this is
`∫_t^∞ ∫ f(t',x') K_{ξ,τ}(t',x';t,x) dx' dt'`. -/
def halfMollify (k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ v, periodicLift f (z + v) * k v

theorem halfMollify_eq_convolution (k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) :
    halfMollify k f =
      periodicLift f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun v => k (-v)) := by
  funext z
  simp only [halfMollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_add_left_eq_self (μ := volume) (fun t => periodicLift f t * k (-(z - t))) z]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [show -(z - (z + v)) = v by abel]

/-- The half mollification with a smooth compactly supported kernel is smooth. -/
theorem contDiff_halfMollify {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : LocallyIntegrable (periodicLift f) volume) : ContDiff ℝ ∞ (halfMollify k f) := by
  rw [halfMollify_eq_convolution]
  exact (hkc.comp_homeomorph (Homeomorph.neg _)).contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hf (hk.comp contDiff_neg)

/-- The half mollification is periodic in the space variable. -/
theorem halfMollify_periodic (k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) (t : ℝ) :
    IsPeriodic (fun x => halfMollify k f (t, x)) := by
  intro n x
  simp only [halfMollify]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  have : ((t, x + WithLp.toLp 2 (fun i => (n i : ℝ))) + v : ℝ × EuclideanSpace ℝ (Fin d)) =
      (t + v.1, (x + v.2) + shift n) := by
    ext <;> simp [shift]; abel
  rw [this, periodicLift_add_shift]
  rfl

/-- The half mollification as a periodic `C¹` test function. -/
def halfMollifyTest {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : LocallyIntegrable (periodicLift f) volume) : C1PeriodicTest d where
  toFun := halfMollify k f
  contDiff := (contDiff_halfMollify hk hkc hf).of_le (by exact_mod_cast le_top)
  periodic := halfMollify_periodic k f

/-! ### The kernel of the paper -/

/-- The half kernel `K_{ξ,τ}(t',x';t,x) = τ⁻¹ ζ̂((t'-t)/τ) ξ⁻ᵈ ζ̄((x'-x)/ξ)`, as a function of the
displacement `v = (t'-t, x'-x)` (`main.tex` 1239). -/
def halfKernel (ζt : ℝ → ℝ) (ζx : EuclideanSpace ℝ (Fin d) → ℝ) (τ ξ : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (τ⁻¹ * ζt (v.1 / τ)) * ((ξ ^ d)⁻¹ * ζx (ξ⁻¹ • v.2))

section kernel

variable {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ : ℝ}

theorem halfKernel_nonneg (hζt : ∀ s, 0 ≤ ζt s) (hζx : ∀ y, 0 ≤ ζx y) (hτ : 0 < τ) (hξ : 0 < ξ)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ halfKernel ζt ζx τ ξ v :=
  mul_nonneg (mul_nonneg (inv_nonneg.2 hτ.le) (hζt _))
    (mul_nonneg (inv_nonneg.2 (pow_nonneg hξ.le _)) (hζx _))

theorem contDiff_halfKernel (hζt : ContDiff ℝ ∞ ζt) (hζx : ContDiff ℝ ∞ ζx) :
    ContDiff ℝ ∞ (halfKernel ζt ζx τ ξ) := by
  unfold halfKernel
  exact (contDiff_const.mul (hζt.comp (contDiff_fst.div_const τ))).mul
    (contDiff_const.mul (hζx.comp (contDiff_snd.const_smul ξ⁻¹)))

/-- The half kernel vanishes outside `[0,τ] × closedBall 0 ξ`, for a `ζ̂` supported in `(0,1)` and
a `ζ̄` supported in the unit ball. -/
theorem halfKernel_eq_zero (hζt : Function.support ζt ⊆ Ioo 0 1)
    (hζx : Function.support ζx ⊆ Metric.closedBall 0 1) (hτ : 0 < τ) (hξ : 0 < ξ)
    {v : ℝ × EuclideanSpace ℝ (Fin d)} (hv : halfKernel ζt ζx τ ξ v ≠ 0) :
    v.1 ∈ Icc 0 τ ∧ ‖v.2‖ ≤ ξ := by
  unfold halfKernel at hv
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hv
  have h1' : ζt (v.1 / τ) ≠ 0 := right_ne_zero_of_mul h1
  have h2' : ζx (ξ⁻¹ • v.2) ≠ 0 := right_ne_zero_of_mul h2
  obtain ⟨ha, hb⟩ := hζt h1'
  have hn := mem_closedBall_zero_iff.1 (hζx h2')
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((div_pos_iff_of_pos_right hτ).1 ha).le
  · exact ((div_lt_one hτ).1 hb).le
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hξ.le] at hn
    rwa [inv_mul_le_iff₀ hξ, mul_one] at hn

theorem hasCompactSupport_halfKernel (hζt : Function.support ζt ⊆ Ioo 0 1)
    (hζx : Function.support ζx ⊆ Metric.closedBall 0 1) (hτ : 0 < τ) (hξ : 0 < ξ) :
    HasCompactSupport (halfKernel ζt ζx τ ξ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Icc 0 τ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ξ)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) fun v hv => ?_
  obtain ⟨h1, h2⟩ := halfKernel_eq_zero hζt hζx hτ hξ hv
  exact ⟨h1, mem_closedBall_zero_iff.2 h2⟩

/-- The half kernel is supported in the ball of radius `τ + ξ`. -/
theorem norm_le_of_halfKernel_ne_zero (hζt : Function.support ζt ⊆ Ioo 0 1)
    (hζx : Function.support ζx ⊆ Metric.closedBall 0 1) (hτ : 0 < τ) (hξ : 0 < ξ)
    {v : ℝ × EuclideanSpace ℝ (Fin d)} (hv : halfKernel ζt ζx τ ξ v ≠ 0) : ‖v‖ ≤ τ + ξ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := halfKernel_eq_zero hζt hζx hτ hξ hv
  rw [Prod.norm_def, Real.norm_of_nonneg h1]
  exact max_le (by linarith) (by linarith)

theorem integral_halfKernel (hζt : ∫ s, ζt s = 1) (hζx : ∫ y, ζx y = 1) (hτ : 0 < τ)
    (hξ : 0 < ξ) : ∫ v, halfKernel ζt ζx τ ξ v = 1 := by
  unfold halfKernel
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun s : ℝ => τ⁻¹ * ζt (s / τ)) (fun y : EuclideanSpace ℝ (Fin d) => (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • y))]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_div,
    Measure.integral_comp_inv_smul, hζt, hζx, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul, mul_one]
  rw [abs_of_pos hτ, abs_of_pos (pow_pos hξ _), inv_mul_cancel₀ hτ.ne',
    inv_mul_cancel₀ (pow_pos hξ _).ne', mul_one]

end kernel

/-! ### `L^p` convergence of one-sided mollifiers on `ℝ × ℝᵈ` -/

section Lp

/-- The half mollification is dominated, in `eLpNorm`, by the kernel-weighted translation
differences (Minkowski's integral inequality). For a measurable `g`, a nonnegative measurable
`k` of integral `1`, with every `v ↦ g (z + v) k v` integrable. -/
theorem eLpNorm_mollify_sub_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hk : Measurable k) (hk0 : ∀ v, 0 ≤ k v)
    (hk1 : ∫ v, k v = 1) (hint : ∀ z, Integrable (fun v => g (z + v) * k v)) :
    eLpNorm (fun z => (∫ v, g (z + v) * k v) - g z) p volume ≤
      ∫⁻ v, ENNReal.ofReal (k v) * eLpNorm (fun z => g (z + v) - g z) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp1
  have hprpos : 0 < p.toReal := zero_lt_one.trans_le hpr
  have hkint : Integrable k volume := integrable_of_integral_eq_one hk1
  have hpt1 : ∀ z, ‖(∫ v, g (z + v) * k v) - g z‖ₑ ≤
      ∫⁻ v, ENNReal.ofReal (k v) * ‖g (z + v) - g z‖ₑ := by
    intro z
    have h1 : (∫ v, g (z + v) * k v) - g z = ∫ v, (g (z + v) - g z) * k v := by
      simp only [sub_mul]
      rw [integral_sub (hint z) (hkint.const_mul _), integral_const_mul, hk1, mul_one]
    rw [h1]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun v => ?_)
    rw [enorm_mul, Real.enorm_of_nonneg (hk0 v), mul_comm]
  set G₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z v => ENNReal.ofReal (k v) * ‖g (z + v) - g z‖ₑ with hG₀
  have hG₀m : Measurable (Function.uncurry G₀) :=
    ((ENNReal.measurable_ofReal.comp hk).comp measurable_snd).mul
      ((hg.comp (measurable_fst.add measurable_snd)).sub (hg.comp measurable_fst)).enorm
  have hMink := AnalysisBase.Lp.lintegral_Lp_lintegral_le
    (μ := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))) hpr hG₀m
  have hinner : ∀ v, (∫⁻ z, (G₀ z v) ^ p.toReal ∂volume) ^ (1 / p.toReal) =
      ENNReal.ofReal (k v) * eLpNorm (fun z => g (z + v) - g z) p volume := by
    intro v
    have hm : Measurable (fun z => g (z + v) - g z) :=
      (hg.comp (measurable_id.add_const v)).sub hg
    have h_int : ∫⁻ z, (G₀ z v) ^ p.toReal ∂volume =
        ENNReal.ofReal (k v) ^ p.toReal * ∫⁻ z, ‖g (z + v) - g z‖ₑ ^ p.toReal ∂volume := by
      calc ∫⁻ z, (G₀ z v) ^ p.toReal ∂volume
          = ∫⁻ z, ENNReal.ofReal (k v) ^ p.toReal * ‖g (z + v) - g z‖ₑ ^ p.toReal ∂volume :=
            lintegral_congr fun z => ENNReal.mul_rpow_of_nonneg _ _ hprpos.le
        _ = _ := lintegral_const_mul _ (hm.enorm.pow_const _)
    rw [h_int, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hprpos.le),
      ← ENNReal.rpow_mul, mul_one_div, div_self hprpos.ne', ENNReal.rpow_one,
      ← eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hm.aestronglyMeasurable]
  have hmeasM : AEStronglyMeasurable (fun z => (∫ v, g (z + v) * k v) - g z) volume := by
    have h1 : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) => g (q.1 + q.2) * k q.2) :=
      (((hg.comp (measurable_fst.add measurable_snd)).mul
        (hk.comp measurable_snd))).stronglyMeasurable
    exact ((h1.integral_prod_right' (ν := volume)).sub hg.stronglyMeasurable).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hmeasM]
  calc (∫⁻ z, ‖(∫ v, g (z + v) * k v) - g z‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (∫⁻ z, (∫⁻ v, G₀ z v ∂volume) ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun z => ?_) (one_div_nonneg.mpr hprpos.le)
        exact ENNReal.rpow_le_rpow (hpt1 z) hprpos.le
    _ ≤ ∫⁻ v, (∫⁻ z, (G₀ z v) ^ p.toReal ∂volume) ^ (1 / p.toReal) ∂volume := hMink
    _ = _ := lintegral_congr hinner

/-- Integrability of `v ↦ g (z + v) k v` for a locally integrable `g` and a continuous compactly
supported kernel. -/
theorem integrable_translate_mul {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LocallyIntegrable g volume) {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Continuous k) (hkc : HasCompactSupport k) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v => g (z + v) * k v) volume := by
  have h1 : LocallyIntegrable (fun v => g (z + v)) volume := by
    intro v
    obtain ⟨s, hs, hsi⟩ := hg (z + v)
    refine ⟨(fun w => z + w) ⁻¹' s,
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds hs, ?_⟩
    exact ((measurePreserving_add_left volume z).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft z).measurableEmbedding).2 hsi
  simpa using h1.integrable_smul_right_of_hasCompactSupport hk hkc

/-- Continuity of translation in `L^p(ℝ × ℝᵈ)` at `0`. -/
theorem tendsto_eLpNorm_translate_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g p volume) :
    Tendsto (fun v : ℝ × EuclideanSpace ℝ (Fin d) =>
      eLpNorm (fun z => g (z + v) - g z) p volume) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  let F : (ℝ × EuclideanSpace ℝ (Fin d)) → C(ℝ × EuclideanSpace ℝ (Fin d),
      ℝ × EuclideanSpace ℝ (Fin d)) := fun v => ⟨fun z => z + v, continuous_id.add continuous_const⟩
  have hF : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry F (continuous_snd.add continuous_fst)
  have hmp : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), MeasurePreserving (F v) volume volume :=
    fun v => measurePreserving_add_right volume v
  have hcont := (continuous_const (y := hg.toLp g)).compMeasurePreservingLp hF hmp hpt
  have h0 : Lp.compMeasurePreserving (F 0) (hmp 0) (hg.toLp g) = hg.toLp g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hg.toLp g) (hmp 0)] with z hz
    simpa [F] using hz
  have h2 := ((hcont.sub (continuous_const (y := hg.toLp g))).enorm).tendsto 0
  simp only [Pi.sub_apply, h0, sub_self, enorm_zero] at h2
  refine h2.congr fun v => ?_
  rw [Lp.enorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (F v) (hmp v) (hg.toLp g)) (hg.toLp g),
    Lp.coeFn_compMeasurePreserving (hg.toLp g) (hmp v), hg.coeFn_toLp,
    (hmp v).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp] with z h1 h2' h3 h4
  rw [h1, Pi.sub_apply, h2', Function.comp_apply, h3]
  simp only [F, ContinuousMap.coe_mk, Function.comp_apply] at h4 ⊢
  rw [h4]

/-- **Convergence in `L^p` of one-sided approximate identities on `ℝ × ℝᵈ`.** If `g ∈ L^p`,
`1 ≤ p < ∞`, and `kᵢ` are continuous, compactly supported, nonnegative kernels of integral `1`
supported in `closedBall 0 (rᵢ)` with `rᵢ → 0`, then `∫ g(z+v) kᵢ(v) dv → g` in `L^p`. No symmetry
of the kernels is needed, so the half kernels `K_{ξₙ,τₙ}` of the paper (supported in
`[0,τₙ] × closedBall 0 ξₙ`, `ξₙ, τₙ → 0`) are included. -/
theorem tendsto_eLpNorm_mollify_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hgm : Measurable g) (hg : MemLp g p volume)
    {ι : Type*} {l : Filter ι} {k : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk0 : ∀ i v, 0 ≤ k i v) (hkc : ∀ i, Continuous (k i)) (hkcs : ∀ i, HasCompactSupport (k i))
    (hk1 : ∀ i, ∫ v, k i v = 1) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hsupp : ∀ i v, k i v ≠ 0 → ‖v‖ ≤ r i) :
    Tendsto (fun i => eLpNorm (fun z => (∫ v, g (z + v) * k i v) - g z) p volume) l (𝓝 0) := by
  have hT := tendsto_eLpNorm_translate_sub hp1 hpt hg
  rw [ENNReal.tendsto_nhds_zero] at hT ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff.1 (hT ε hε)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with i hi
  refine (eLpNorm_mollify_sub_le hp1 hpt hgm (hkc i).measurable (hk0 i) (hk1 i)
    (integrable_translate_mul (hg.locallyIntegrable hp1) (hkc i) (hkcs i))).trans ?_
  calc ∫⁻ v, ENNReal.ofReal (k i v) * eLpNorm (fun z => g (z + v) - g z) p volume
      ≤ ∫⁻ v, ENNReal.ofReal (k i v) * ε := by
        refine lintegral_mono fun v => ?_
        by_cases hv : k i v = 0
        · simp [hv]
        · gcongr
          exact hδε (by
            rw [dist_zero_right]
            exact lt_of_le_of_lt (hsupp i v hv) hi)
    _ = ε := by
        rw [lintegral_mul_const (f := fun v => ENNReal.ofReal (k i v)) ε
            (ENNReal.measurable_ofReal.comp (hkc i).measurable),
          ← ofReal_integral_eq_lintegral_ofReal ((integrable_of_integral_eq_one (hk1 i)))
            (Eventually.of_forall (hk0 i)), hk1 i, ENNReal.ofReal_one, one_mul]

end Lp

end

end AnalysisBase.BoundedVariation
