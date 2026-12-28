/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusKernel

/-!
# Rellich compactness on the normalized torus

Bounded first-order Sobolev sets have relatively compact images in native Haar Lp
for every finite exponent at least one. The proof first establishes a quantitative
translation estimate by smooth approximation, then proves the periodic translation
compactness criterion using convolution and Arzelà–Ascoli.

For exponents strictly greater than one, a common subsequence has strongly convergent
values and weakly convergent coordinate gradients. At the endpoint one, bounded
gradients need not have a weakly convergent subsequence; only value compactness is claimed.

The proposed statements and source references are in `docs/proposals/TORUS-RELLICH.md`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal Convolution ContDiff BoundedContinuousFunction
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

private theorem smooth_translation_eLpNorm {d : ℕ} (φ : SmoothPeriodic d)
    (h : EuclideanSpace ℝ (Fin d)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (fun x => φ.toTorus (x + torusQuotient d h) - φ.toTorus x)
      p (torusMeasure d) ≤
        (d : ℝ≥0∞) * ‖h‖ₑ *
          ∑ i : Fin d, eLpNorm (φ.derivToTorus i) p (torusMeasure d) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let S := ∑ i : Fin d, eLpNorm (φ.derivToTorus i) p (torusMeasure d)
  have hgrad (i : Fin d) :
      (∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ p.toReal ∂torusMeasure d) =
        (eLpNorm (φ.derivToTorus i) p (torusMeasure d)) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      (φ.derivToTorus_memLp_top i).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hsum : (∑ i : Fin d,
      (eLpNorm (φ.derivToTorus i) p (torusMeasure d)) ^ p.toReal) ≤
        (d : ℝ≥0∞) * S ^ p.toReal := by
    calc
      _ ≤ ∑ _i : Fin d, S ^ p.toReal := Finset.sum_le_sum fun i hi =>
        ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ => zero_le) hi) hq0.le
      _ = _ := by simp [nsmul_eq_mul]
  have hdim : (d : ℝ≥0∞) ^ (p.toReal - 1) * d = (d : ℝ≥0∞) ^ p.toReal := by
    conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one]
    simp
  have hbound := smooth_translation_power φ h hq
  simp_rw [hgrad] at hbound
  have hbound' : (∫⁻ x,
      ‖φ.toTorus (x + torusQuotient d h) - φ.toTorus x‖ₑ ^ p.toReal
        ∂torusMeasure d) ≤ ((d : ℝ≥0∞) * ‖h‖ₑ * S) ^ p.toReal := by
    refine hbound.trans ((mul_le_mul_right hsum _).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    calc
      _ = ‖h‖ₑ ^ p.toReal * ((d : ℝ≥0∞) ^ (p.toReal - 1) * d) * S ^ p.toReal := by ring
      _ = _ := by rw [hdim]; ring
  have hb := ENNReal.rpow_le_rpow hbound' (one_div_nonneg.mpr hq0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hb
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
  · exact hb
  · exact (((TorusDensity.continuous_toTorus φ).comp
      (continuous_id.add continuous_const)).sub
        (TorusDensity.continuous_toTorus φ)).aestronglyMeasurable

/-- Sobolev functions have an explicit Lp modulus under Euclidean torus translations. -/
theorem norm_torusTranslate_value_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) (h : EuclideanSpace ℝ (Fin d)) :
    ‖Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
        (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
        (Torus.value u) - Torus.value u‖ ≤
      (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  change ‖torusTranslate (torusQuotient d h) (Torus.value u) - Torus.value u‖ ≤ _
  refine (TorusDensity.denseRange_ofSmooth d p hp).induction_on
    (p := fun v => ‖torusTranslate (torusQuotient d h) (Torus.value v) - Torus.value v‖ ≤
      (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i v‖) u ?_ ?_
  · exact isClosed_le
      (((torusTranslate_isometry (torusQuotient d h)).continuous.comp
        Torus.value.continuous).sub Torus.value.continuous).norm
      (continuous_const.mul
        (continuous_finsetSum _ fun i _ => (Torus.gradient i).continuous.norm))
  · intro φ
    have hc : (torusTranslate (torusQuotient d h) (Torus.value (Torus.ofSmooth p φ)) -
        Torus.value (Torus.ofSmooth p φ)) =ᵐ[torusMeasure d]
        fun x => φ.toTorus (x + torusQuotient d h) - φ.toTorus x := by
      have hv := Torus.value_ofSmooth p φ
      have hv' := (measurePreserving_add_right (torusMeasure d)
        (torusQuotient d h)).quasiMeasurePreserving.ae hv
      filter_upwards [Lp.coeFn_sub
          (torusTranslate (torusQuotient d h) (Torus.value (Torus.ofSmooth p φ)))
          (Torus.value (Torus.ofSmooth p φ)),
        Lp.coeFn_compMeasurePreserving (Torus.value (Torus.ofSmooth p φ))
          (measurePreserving_add_right (torusMeasure d) (torusQuotient d h)), hv, hv']
        with x hx ht hxφ hxtφ
      rw [hx]
      simp only [Pi.sub_apply]
      rw [show torusTranslate (torusQuotient d h) (Torus.value (Torus.ofSmooth p φ)) =
        Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
          (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
          (Torus.value (Torus.ofSmooth p φ)) from rfl, ht]
      exact congrArg₂ (· - ·) hxtφ hxφ
    have hb := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
        (ENNReal.sum_ne_top.mpr fun i _ =>
          ((φ.derivToTorus_memLp_top i).mono_exponent (show p ≤ ⊤ from le_top)).eLpNorm_ne_top))
      (smooth_translation_eLpNorm φ h Fact.out hp)
    rw [Lp.norm_def, eLpNorm_congr_ae hc]
    have hg (i : Fin d) : ‖Torus.gradient i (Torus.ofSmooth p φ)‖ =
        (eLpNorm (φ.derivToTorus i) p (torusMeasure d)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (Torus.gradient_ofSmooth p φ i)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ =>
        ((φ.derivToTorus_memLp_top i).mono_exponent (show p ≤ ⊤ from le_top)).eLpNorm_ne_top)] at hb
    simpa only [hg, toReal_enorm] using hb


private theorem integral_norm_le_lp_norm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp ℝ p (torusMeasure d)) :
    (∫ x, ‖u x‖ ∂torusMeasure d) ≤ ‖u‖ := by
  have hu := (Lp.memLp u).integrable (Fact.out : 1 ≤ p)
  have h := ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := torusMeasure d) (f := u)
      (Fact.out : 1 ≤ p))
  rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable u),
    ← ofReal_integral_norm_eq_lintegral_enorm hu,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at h
  exact h

private def convolutionMap {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (κ : C(UnitAddTorus (Fin d), ℝ)) (u : Lp ℝ p (torusMeasure d)) :
    UnitAddTorus (Fin d) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨(u : _ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] κ,
      (HasCompactSupport.of_compactSpace κ).continuous_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ)
        ((Lp.memLp u).integrable (Fact.out : 1 ≤ p)).locallyIntegrable κ.continuous⟩

private theorem convolutionMap_bound {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (κ : C(UnitAddTorus (Fin d), ℝ)) (u : Lp ℝ p (torusMeasure d))
    (x : UnitAddTorus (Fin d)) :
    ‖convolutionMap κ u x‖ ≤ ‖κ‖ * ‖u‖ := by
  have hi := ((Lp.memLp u).integrable (Fact.out : 1 ≤ p)).norm
  calc
    _ ≤ ∫ y, ‖κ‖ * ‖u y‖ ∂torusMeasure d :=
      norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun y => by
        change ‖u y * κ (x - y)‖ ≤ _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (κ.norm_coe_le_norm _) (norm_nonneg _)).trans_eq
          (mul_comm _ _))
    _ = ‖κ‖ * ∫ y, ‖u y‖ ∂torusMeasure d := integral_const_mul _ _
    _ ≤ ‖κ‖ * ‖u‖ := mul_le_mul_of_nonneg_left (integral_norm_le_lp_norm u) (norm_nonneg _)

private theorem convolutionMap_sub_bound {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (κ : C(UnitAddTorus (Fin d), ℝ)) (u : Lp ℝ p (torusMeasure d))
    (x z : UnitAddTorus (Fin d)) {ε : ℝ}
    (hε : ∀ y, ‖κ (x - y) - κ (z - y)‖ ≤ ε) :
    ‖convolutionMap κ u x - convolutionMap κ u z‖ ≤ ε * ‖u‖ := by
  have hu := (Lp.memLp u).integrable (Fact.out : 1 ≤ p)
  have hi (a : UnitAddTorus (Fin d)) : Integrable (fun y => u y * κ (a - y))
      (torusMeasure d) := by
    simpa only [IntegrableOn, Measure.restrict_univ, Function.comp_def, Pi.sub_apply, id_eq] using
      (hu.integrableOn.mul_continuousOn
        (κ.continuous.comp (continuous_const.sub continuous_id)).continuousOn isCompact_univ)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  change ‖(∫ y, u y * κ (x - y) ∂torusMeasure d) -
    ∫ y, u y * κ (z - y) ∂torusMeasure d‖ ≤ _
  rw [← integral_sub (hi x) (hi z)]
  calc
    _ ≤ ∫ y, ε * ‖u y‖ ∂torusMeasure d :=
      norm_integral_le_of_norm_le (hu.norm.const_mul _) (Eventually.of_forall fun y => by
        rw [← mul_sub, norm_mul]
        exact (mul_le_mul_of_nonneg_left (hε y) (norm_nonneg _)).trans_eq (mul_comm _ _))
    _ = ε * ∫ y, ‖u y‖ ∂torusMeasure d := integral_const_mul _ _
    _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_left (integral_norm_le_lp_norm u) hε0

private theorem convolutionMap_totallyBounded {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (κ : C(UnitAddTorus (Fin d), ℝ)) {s : Set (Lp ℝ p (torusMeasure d))}
    (hs : Bornology.IsBounded s) : TotallyBounded (convolutionMap κ '' s) := by
  obtain ⟨R, hR0, hR⟩ := hs.exists_pos_norm_le
  have heq : Equicontinuous
      (fun f : convolutionMap κ '' s => (f.1 : UnitAddTorus (Fin d) → ℝ)) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous κ.continuous)
      (ε / (R + 1)) (by positivity)
    refine ⟨δ, hδ, fun x z hxz f => ?_⟩
    obtain ⟨u, hu, he⟩ := f.2
    rw [← he]
    rw [dist_eq_norm]
    have hb := convolutionMap_sub_bound κ u x z (ε := ε / (R + 1)) (fun y => by
      apply le_of_lt
      rw [← dist_eq_norm]
      exact hmod (by simpa only [dist_sub_right] using hxz))
    refine hb.trans_lt ?_
    calc
      _ ≤ ε / (R + 1) * R := mul_le_mul_of_nonneg_left (hR u hu) (by positivity)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hc := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℝ) (‖κ‖ * R)) (isCompact_closedBall _ _)
    (convolutionMap κ '' s) (fun f x hf => by
      obtain ⟨u, hu, rfl⟩ := hf
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (convolutionMap_bound κ u x).trans
        (mul_le_mul_of_nonneg_left (hR u hu) (norm_nonneg _))) heq
  exact hc.totallyBounded.subset subset_closure

private instance torusNegInvariant (d : ℕ) : (torusMeasure d).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin d => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun _ => Measure.measurePreserving_neg AddCircle.haarAddCircle)).map_eq

private theorem convolutionMap_toLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (κ : C(UnitAddTorus (Fin d), ℝ))
    (u : Lp ℝ p (torusMeasure d)) :
    BoundedContinuousFunction.toLp p (torusMeasure d) ℝ (convolutionMap κ u) =
      torusAverage κ u := by
  apply Lp.ext
  have h := TorusDensity.torusAverage_ae_eq_convolution hp κ.continuous u
  apply (BoundedContinuousFunction.coeFn_toLp p (torusMeasure d) ℝ _).trans
  filter_upwards [h] with x hx
  rw [hx, convolution_lsmul_swap]
  change (∫ y, u y * κ (x - y) ∂torusMeasure d) =
    ∫ y, κ (x - y) • u y ∂torusMeasure d
  simp only [smul_eq_mul, mul_comm]

private theorem torusAverage_totallyBounded {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (κ : C(UnitAddTorus (Fin d), ℝ))
    {s : Set (Lp ℝ p (torusMeasure d))} (hs : Bornology.IsBounded s) :
    TotallyBounded (torusAverage κ '' s) := by
  have h := (convolutionMap_totallyBounded κ hs).image
    (BoundedContinuousFunction.toLp p (torusMeasure d) ℝ).uniformContinuous
  simpa only [Set.image_image, Function.comp_def, convolutionMap_toLp hp] using h

private theorem norm_torusAverage_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (κ : C(UnitAddTorus (Fin d), ℝ))
    (hκ : ∀ a, 0 ≤ κ a) (hκi : ∫ a, κ a ∂torusMeasure d = 1)
    (u : Lp ℝ p (torusMeasure d)) {ε : ℝ}
    (hu : ∀ a, κ a ≠ 0 → ‖torusTranslate (-a) u - u‖ ≤ ε) :
    ‖torusAverage κ u - u‖ ≤ ε := by
  have hi : Integrable κ (torusMeasure d) :=
    κ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : torusAverage κ u - u =
      ∫ a, κ a • (torusTranslate (-a) u - u) ∂torusMeasure d := by
    simp_rw [smul_sub]
    rw [integral_sub (integrable_torusAverage hp κ.continuous u) (hi.smul_const u),
      integral_smul_const, hκi, one_smul]
    rfl
  rw [heq]
  calc
    _ ≤ ∫ a, κ a * ε ∂torusMeasure d :=
      norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall fun a => by
        by_cases ha : κ a = 0
        · simp [ha]
        · rw [norm_smul, Real.norm_of_nonneg (hκ a)]
          exact mul_le_mul_of_nonneg_left (hu a ha) (hκ a))
    _ = ε := by rw [integral_mul_const, hκi, one_mul]

private theorem torus_totallyBounded_of_uniform_translation {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {s : Set (Lp ℝ p (torusMeasure d))}
    (hs : Bornology.IsBounded s)
    (ht : ∀ ε > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : UnitAddTorus (Fin d)),
      ∀ u ∈ s, ‖torusTranslate a u - u‖ < ε) : TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have ht' : {a : UnitAddTorus (Fin d) | ∀ u ∈ s,
      ‖torusTranslate (-a) u - u‖ < ε / 2} ∈ 𝓝 0 := by
    have hn : Tendsto (fun a : UnitAddTorus (Fin d) => -a) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.tendsto (0 : UnitAddTorus (Fin d)))
    exact hn.eventually (ht (ε / 2) (by positivity))
  obtain ⟨κ, hc, hn, hi, hk⟩ := exists_torus_kernel ht'
  let K : C(UnitAddTorus (Fin d), ℝ) := ⟨κ, hc⟩
  have htb := torusAverage_totallyBounded hp K hs
  obtain ⟨t, htfin, hcover⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (by positivity)
  refine ⟨t, htfin, fun u hu => ?_⟩
  obtain ⟨z, hzt, hz⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem (torusAverage K) hu))
  apply mem_iUnion₂.mpr
  refine ⟨z, hzt, ?_⟩
  have happrox : ‖torusAverage K u - u‖ ≤ ε / 2 :=
    norm_torusAverage_sub_le hp K hn hi u (fun a ha => (hk a ha u hu).le)
  have hd : dist u (torusAverage K u) ≤ ε / 2 := by
    rwa [dist_eq_norm, norm_sub_rev]
  exact (dist_triangle u (torusAverage K u) z).trans_lt (by
    have hh : dist (torusAverage K u) z < ε / 2 := hz
    linarith)

private theorem uniform_torus_translation_of_euclidean_estimate
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : Set (Torus.W1p d p)} (hs : Bornology.IsBounded s)
    (htrans : ∀ (u : Torus.W1p d p) (h : EuclideanSpace ℝ (Fin d)),
      ‖torusTranslate (torusQuotient d h) (Torus.value u) - Torus.value u‖ ≤
        (d : ℝ) * ‖h‖ * ∑ i, ‖Torus.gradient i u‖) :
    ∀ ε > 0, ∀ᶠ a in 𝓝 (0 : UnitAddTorus (Fin d)),
      ∀ u ∈ s, ‖torusTranslate a (Torus.value u) - Torus.value u‖ < ε := by
  obtain ⟨R, hRpos, hR⟩ := hs.exists_pos_norm_le
  have hsum (u : Torus.W1p d p) (hu : u ∈ s) :
      ∑ i, ‖Torus.gradient i u‖ ≤ (d : ℝ) * R := by
    calc
      ∑ i, ‖Torus.gradient i u‖ ≤ ∑ _i : Fin d, R :=
        Finset.sum_le_sum fun i _ => (Torus.norm_gradient_le u i).trans (hR u hu)
      _ = (d : ℝ) * R := by simp
  have hzero : torusQuotient d (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
    ext i
    change ((0 : ℝ) : UnitAddCircle) = 0
    rfl
  have hq : Filter.map (torusQuotient d) (𝓝 (0 : EuclideanSpace ℝ (Fin d))) =
      𝓝 (0 : UnitAddTorus (Fin d)) := by
    rw [← hzero]
    exact
      (TorusDensity.torusQuotient_isOpenQuotientMap d).map_nhds_eq
        (0 : EuclideanSpace ℝ (Fin d))
  intro ε hε
  rw [← hq, Filter.eventually_map]
  have hlim : Tendsto (fun h : EuclideanSpace ℝ (Fin d) =>
      (d : ℝ) * ‖h‖ * ((d : ℝ) * R)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun h : EuclideanSpace ℝ (Fin d) =>
        (d : ℝ) * ‖h‖ * ((d : ℝ) * R)) := by fun_prop
    simpa only [norm_zero, mul_zero, zero_mul] using hc.tendsto
      (0 : EuclideanSpace ℝ (Fin d))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with h hh
  intro u hu
  exact (htrans u h).trans_lt ((mul_le_mul_of_nonneg_left (hsum u hu)
    (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg h))).trans_lt hh)

private theorem value_subsequence_of_compact {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → Torus.W1p d p}
    (hc : IsCompact (closure (Torus.value '' Set.range u))) :
    ∃ (f : Lp ℝ p (torusMeasure d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Torus.value (u (φ n))) atTop (𝓝 f) := by
  obtain ⟨f, -, φ, hφ, hf⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem Torus.value (mem_range_self n)))
  exact ⟨f, φ, hφ, hf⟩



/-- A bounded torus Sobolev sequence has a subsequence with weakly convergent values and gradients
for every reflexive exponent. -/
private theorem torus_exists_subseq_weak_value_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → Torus.W1p d p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : Torus.W1p d p) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ F : StrongDual ℝ (Lp ℝ p (torusMeasure d)),
        Tendsto (fun n => F (Torus.value (u (φ n)))) atTop (𝓝 (F (Torus.value v)))) ∧
      (∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
        Tendsto (fun n => F (Torus.gradient i (u (φ n)))) atTop
          (𝓝 (F (Torus.gradient i v)))) := by
  obtain ⟨v, φ, hφ, hlim⟩ := Torus.exists_subseq_weakly_tendsto hp hp_top hu
  exact ⟨v, φ, hφ, fun F => hlim (F.comp Torus.value),
    fun i F => hlim (F.comp (Torus.gradient i))⟩

/-- Strong convergence of values and weak convergence of all derivatives preserve torus Sobolev
membership. This closure property does not require a reflexive exponent. -/
theorem torus_exists_of_strong_weak_limit {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → Torus.W1p d p} {f : Lp ℝ p (torusMeasure d)}
    {g : Fin d → Lp ℝ p (torusMeasure d)}
    (hf : Tendsto (fun n => Torus.value (u n)) atTop (𝓝 f))
    (hg : ∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
      Tendsto (fun n => F (Torus.gradient i (u n))) atTop (𝓝 (F (g i)))) :
    ∃ v : Torus.W1p d p, Torus.value v = f ∧ ∀ i, Torus.gradient i v = g i := by
  have hfg : ∀ i, HasWeakDeriv i f (g i) :=
    Torus.hasWeakDeriv_of_weak_limit (u := fun n => (u n).val) (v := (f, g))
      (fun n i => Torus.hasWeakDeriv (u n) i)
      (fun F => (F.continuous.tendsto f).comp hf) hg
  exact ⟨⟨(f, g), (Torus.mem_weakGradientGraph_iff _).mpr hfg⟩, rfl, fun _ => rfl⟩

private theorem strong_weak_subsequence_of_compact {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → Torus.W1p d p}
    (hu : Bornology.IsBounded (Set.range u))
    (hc : IsCompact (closure (Torus.value '' Set.range u))) :
    ∃ (v : Torus.W1p d p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Torus.value (u (φ n))) atTop (𝓝 (Torus.value v)) ∧
      (∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
        Tendsto (fun n => F (Torus.gradient i (u (φ n)))) atTop
          (𝓝 (F (Torus.gradient i v)))) := by
  obtain ⟨v, φ, hφ, hv, hg⟩ := torus_exists_subseq_weak_value_gradient hp hp_top hu
  obtain ⟨f, -, ψ, hψ, hf⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem Torus.value (mem_range_self (φ n))))
  have hfv : f = Torus.value v := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro F
    exact tendsto_nhds_unique (F.continuous.tendsto f |>.comp hf)
      ((hv F).comp hψ.tendsto_atTop)
  refine ⟨v, φ ∘ ψ, hφ.comp hψ, ?_, ?_⟩
  · simpa [Function.comp_def, hfv] using hf
  · intro i F
    exact (hg i F).comp hψ.tendsto_atTop


/-- Bounded sets in the torus Sobolev space have relatively compact images in Lp,
including the nonreflexive endpoint p = 1. -/
theorem torus_rellich_compact {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {s : Set (Torus.W1p d p)} (hs : Bornology.IsBounded s) :
    IsCompact (closure (Torus.value '' s)) := by
  have ht := uniform_torus_translation_of_euclidean_estimate hs
    (fun u h => norm_torusTranslate_value_sub_le hp u h)
  have hb := (Torus.value (d := d) (p := p)).lipschitzWith.isBounded_image hs
  have htb := torus_totallyBounded_of_uniform_translation hp hb (fun ε hε => by
    filter_upwards [ht ε hε] with a ha
    rintro f ⟨u, hu, rfl⟩
    exact ha u hu)
  exact htb.closure.isCompact_of_isClosed isClosed_closure

/-- A bounded torus Sobolev sequence has a subsequence converging strongly in Lp.
At p = 1 the limit is only asserted to lie in Lp. -/
theorem torus_rellich_subsequence {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {u : ℕ → Torus.W1p d p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (f : Lp ℝ p (torusMeasure d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Torus.value (u (φ n))) atTop (𝓝 f) := by
  exact value_subsequence_of_compact (torus_rellich_compact hp hu)

/-- At reflexive exponents a bounded torus Sobolev sequence has a Sobolev limit,
with strong Lp convergence of values and weak Lp convergence of every gradient coordinate. -/
theorem torus_rellich_subsequence_weak_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → Torus.W1p d p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : Torus.W1p d p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Torus.value (u (φ n))) atTop (𝓝 (Torus.value v)) ∧
      (∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
        Tendsto (fun n => F (Torus.gradient i (u (φ n)))) atTop
          (𝓝 (F (Torus.gradient i v)))) := by
  exact strong_weak_subsequence_of_compact hp hp_top hu (torus_rellich_compact hp_top hu)

end

end AnalysisBase.Sobolev
