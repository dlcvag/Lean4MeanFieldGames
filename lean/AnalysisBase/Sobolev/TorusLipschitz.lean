/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusDensity

/-!
# Lipschitz representatives and compactness at the torus Sobolev endpoint

Smooth convolution is performed in `W¹,¹`, where translation is norm continuous.
The essential bounds of the original `W¹,∞` function and its weak derivatives give
uniform pointwise bounds for these smooth approximations.
Arzelà–Ascoli supplies a continuous representative with a Lipschitz Euclidean lift.
It yields the endpoint translation estimate and compactness of bounded Sobolev sets in `L∞`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal ContDiff Convolution BoundedContinuousFunction
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

namespace TorusLipschitz

/-- The same weak-gradient graph, viewed at exponent one. -/
def toW11 {d : ℕ} (u : Torus.W1p d ⊤) : Torus.W1p d 1 :=
  Torus.ofWeakGradient (Torus.value u) (fun i => Torus.gradient i u)
    ((Lp.memLp (Torus.value u)).mono_exponent le_top)
    (fun i => (Lp.memLp (Torus.gradient i u)).mono_exponent le_top)
    (Torus.hasWeakDeriv u)

/-- Lowering the exponent preserves the value almost everywhere. -/
theorem value_toW11 {d : ℕ} (u : Torus.W1p d ⊤) :
    Torus.value (toW11 u) =ᵐ[torusMeasure d] Torus.value u :=
  MemLp.coeFn_toLp ((Lp.memLp (Torus.value u)).mono_exponent (show 1 ≤ ⊤ from le_top))

/-- Lowering the exponent preserves every coordinate weak derivative almost everywhere. -/
theorem gradient_toW11 {d : ℕ} (u : Torus.W1p d ⊤) (i : Fin d) :
    Torus.gradient i (toW11 u) =ᵐ[torusMeasure d] Torus.gradient i u :=
  MemLp.coeFn_toLp
    ((Lp.memLp (Torus.gradient i u)).mono_exponent (show 1 ≤ ⊤ from le_top))

private instance torusMeasure_isNegInvariant (d : ℕ) :
    (torusMeasure d).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin d => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun _ => Measure.measurePreserving_neg AddCircle.haarAddCircle)).map_eq

/-- Normalized positive convolution preserves an almost-everywhere constant bound. -/
theorem norm_smoothConvolution_le {d : ℕ} (u : Lp ℝ 1 (torusMeasure d))
    {M : ℝ} (hu : ∀ᵐ x ∂torusMeasure d, ‖u x‖ ≤ M) (n : ℕ)
    (x : UnitAddTorus (Fin d)) :
    ‖(TorusDensity.smoothConvolution
        (TorusDensity.torusSmoothKernel d n) u).toTorus x‖ ≤ M := by
  let κ := TorusDensity.torusSmoothKernel d n
  obtain ⟨hκ_nonneg, hκ_int⟩ := TorusDensity.torusSmoothKernel_properties d n
  have heq : (TorusDensity.smoothConvolution κ u).toTorus x =
      ∫ a, κ.toTorus a * u (x - a) ∂torusMeasure d := by
    change (κ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d]
      (u : _ → ℝ)) (torusQuotient d (torusSection d x)) = _
    rw [show torusQuotient d (torusSection d x) = x from
      (cellEquiv d).symm_apply_apply x]
    rfl
  rw [heq]
  have hmp : MeasurePreserving (fun a : UnitAddTorus (Fin d) => x - a)
      (torusMeasure d) (torusMeasure d) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left (torusMeasure d) x).comp
        (Measure.measurePreserving_neg (torusMeasure d))
  have hκ_integrable : Integrable (fun a => κ.toTorus a * M) (torusMeasure d) :=
    ((TorusDensity.continuous_toTorus κ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const M
  have hbound : ‖∫ a, κ.toTorus a * u (x - a) ∂torusMeasure d‖ ≤
      ∫ a, κ.toTorus a * M ∂torusMeasure d := by
    refine norm_integral_le_of_norm_le hκ_integrable ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae hu] with a ha
    rw [norm_mul, Real.norm_of_nonneg (hκ_nonneg a)]
    exact mul_le_mul_of_nonneg_left ha (hκ_nonneg a)
  rw [integral_mul_const, hκ_int, one_mul] at hbound
  exact hbound

/-- A native `L∞` class is bounded almost everywhere by its norm. -/
theorem ae_norm_le {d : ℕ} (u : Lp ℝ ⊤ (torusMeasure d)) :
    ∀ᵐ x ∂torusMeasure d, ‖u x‖ ≤ ‖u‖ := by
  simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp u)

/-- The smooth approximation of an endpoint Sobolev function, constructed in `L¹`. -/
def smoothApprox {d : ℕ} (u : Torus.W1p d ⊤) (n : ℕ) : SmoothPeriodic d :=
  TorusDensity.smoothConvolution (TorusDensity.torusSmoothKernel d n)
    (Torus.value (toW11 u))

/-- Every smooth approximation retains the original essential bound. -/
theorem norm_smoothApprox_le {d : ℕ} (u : Torus.W1p d ⊤) (n : ℕ)
    (x : UnitAddTorus (Fin d)) :
    ‖(smoothApprox u n).toTorus x‖ ≤ ‖Torus.value u‖ := by
  apply norm_smoothConvolution_le
  filter_upwards [value_toW11 u, ae_norm_le (Torus.value u)] with x hx hbound
  rwa [hx]

/-- A smooth periodic coordinate derivative descends continuously to the torus. -/
theorem continuous_derivToTorus {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
    Continuous (φ.derivToTorus i) := by
  apply (TorusDensity.torusQuotient_isOpenQuotientMap d).continuous_comp_iff.mp
  simpa only [Function.comp_def, φ.derivToTorus_lift] using φ.continuous_partialDeriv i

/-- The classical derivative of the smooth approximation is convolution of the weak derivative. -/
theorem derivToTorus_smoothApprox {d : ℕ} (u : Torus.W1p d ⊤) (n : ℕ) (i : Fin d) :
    (smoothApprox u n).derivToTorus i =
      (TorusDensity.smoothConvolution (TorusDensity.torusSmoothKernel d n)
        (Torus.gradient i (toW11 u))).toTorus := by
  apply MeasureTheory.Measure.eq_of_ae_eq (μ := torusMeasure d) _
    (continuous_derivToTorus _ _) (TorusDensity.continuous_toTorus _)
  have hg := Torus.gradient_ofSmooth 1 (smoothApprox u n) i
  rw [show Torus.gradient i (Torus.ofSmooth 1 (smoothApprox u n)) =
      torusAverage (TorusDensity.torusSmoothKernel d n).toTorus
        (Torus.gradient i (toW11 u)) from
    TorusDensity.gradient_ofSmooth_smoothConvolution ENNReal.one_ne_top _ _ i] at hg
  exact hg.symm.trans (TorusDensity.torusAverage_ae_eq_smoothConvolution
    ENNReal.one_ne_top _ _)

/-- Coordinate derivatives of the approximations retain the weak derivative bounds. -/
theorem norm_partialDeriv_smoothApprox_le {d : ℕ} (u : Torus.W1p d ⊤) (n : ℕ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖partialDeriv i (smoothApprox u n) x‖ ≤ ‖Torus.gradient i u‖ := by
  rw [← (smoothApprox u n).derivToTorus_lift i x, derivToTorus_smoothApprox]
  apply norm_smoothConvolution_le
  filter_upwards [gradient_toW11 u i, ae_norm_le (Torus.gradient i u)] with x hx hbound
  rwa [hx]

/-- The sum of coordinate derivative bounds controls the Euclidean derivative. -/
theorem norm_fderiv_smoothApprox_le {d : ℕ} (u : Torus.W1p d ⊤) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (smoothApprox u n) x‖ ≤ ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro h
  have he : h = ∑ i : Fin d, h i • EuclideanSpace.single i 1 := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h).symm
  calc
    _ = ‖∑ i : Fin d, h i • partialDeriv i (smoothApprox u n) x‖ := by
      conv_lhs => rw [he]
      simp only [map_sum, map_smul, partialDeriv]
    _ ≤ ∑ i : Fin d, ‖h i • partialDeriv i (smoothApprox u n) x‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖h‖ * ‖Torus.gradient i u‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le h i)
        (norm_partialDeriv_smoothApprox_le u n i x) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- A uniform Euclidean Lipschitz bound for all endpoint smooth approximations. -/
theorem lipschitzWith_smoothApprox {d : ℕ} (u : Torus.W1p d ⊤) (n : ℕ) :
    LipschitzWith (∑ i : Fin d, ‖Torus.gradient i u‖₊) (smoothApprox u n) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((smoothApprox u n).smooth.differentiable (by simp))
  intro x
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_sum, coe_nnnorm] using norm_fderiv_smoothApprox_le u n x

/-- The approximation still converges to the original value in `L¹`. -/
theorem smoothApprox_tendsto_L1 {d : ℕ} (u : Torus.W1p d ⊤) :
    Tendsto (fun n : ℕ => Torus.value (Torus.ofSmooth 1 (smoothApprox u n))) atTop
      (𝓝 (Torus.value (toW11 u))) := by
  simpa only [smoothApprox, TorusDensity.value_ofSmooth_smoothConvolution
    ENNReal.one_ne_top] using
    TorusDensity.torusSmoothAverage_tendsto ENNReal.one_ne_top (Torus.value (toW11 u))

/-- Uniform Lipschitz control of Euclidean lifts gives equicontinuity on the quotient. -/
theorem equicontinuous_of_lipschitz_lift {d : ℕ} {ι : Type*}
    (F : ι → UnitAddTorus (Fin d) → ℝ) (K : ℝ≥0)
    (hF : ∀ i, LipschitzWith K (fun x => F i (torusQuotient d x))) :
    Equicontinuous F := by
  apply equicontinuous_iff_continuous.mpr
  apply (TorusDensity.torusQuotient_isOpenQuotientMap d).continuous_comp_iff.mp
  exact equicontinuous_iff_continuous.mp
    (LipschitzWith.uniformEquicontinuous
      (fun i x => F i (torusQuotient d x)) K hF).equicontinuous

/-- Bounded continuous functions with uniformly Lipschitz Euclidean lifts form a compact set. -/
theorem isCompact_lipschitz_family (d : ℕ) (R : ℝ) (K : ℝ≥0) :
    IsCompact {f : UnitAddTorus (Fin d) →ᵇ ℝ |
      (∀ x, ‖f x‖ ≤ R) ∧ LipschitzWith K (fun x => f (torusQuotient d x))} := by
  let A : Set (UnitAddTorus (Fin d) →ᵇ ℝ) :=
    {f | (∀ x, ‖f x‖ ≤ R) ∧ LipschitzWith K (fun x => f (torusQuotient d x))}
  have hclosed : IsClosed A := by
    change IsClosed ({f : UnitAddTorus (Fin d) →ᵇ ℝ | ∀ x, ‖f x‖ ≤ R} ∩
      {f : UnitAddTorus (Fin d) →ᵇ ℝ |
        LipschitzWith K (fun x => f (torusQuotient d x))})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
    · exact (isClosed_setOfPred_lipschitzWith K).preimage (by fun_prop)
  apply BoundedContinuousFunction.arzela_ascoli₂
    (Metric.closedBall 0 R) (isCompact_closedBall _ _) A hclosed
  · intro f x hf
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf.1 x
  · exact equicontinuous_of_lipschitz_lift
      (fun (f : A) x => f.val x) K (fun f => f.property.2)

/-- An endpoint Sobolev class has a continuous representative with a Lipschitz Euclidean lift.
The representative is obtained as a uniform subsequential limit of `L¹` mollifications. -/
theorem exists_lipschitz_representative {d : ℕ} (u : Torus.W1p d ⊤) :
    ∃ f : UnitAddTorus (Fin d) →ᵇ ℝ,
      (f : _ → ℝ) =ᵐ[torusMeasure d] Torus.value u ∧
      (∀ x, ‖f x‖ ≤ ‖Torus.value u‖) ∧
      LipschitzWith (∑ i : Fin d, ‖Torus.gradient i u‖₊)
        (fun x => f (torusQuotient d x)) := by
  let F : ℕ → UnitAddTorus (Fin d) →ᵇ ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨(smoothApprox u n).toTorus, TorusDensity.continuous_toTorus _⟩
  have hmem (n : ℕ) : F n ∈ {f : UnitAddTorus (Fin d) →ᵇ ℝ |
      (∀ x, ‖f x‖ ≤ ‖Torus.value u‖) ∧
      LipschitzWith (∑ i : Fin d, ‖Torus.gradient i u‖₊)
        (fun x => f (torusQuotient d x))} := by
    refine ⟨norm_smoothApprox_le u n, ?_⟩
    simpa only [F, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk, SmoothPeriodic.toTorus_lift] using lipschitzWith_smoothApprox u n
  obtain ⟨f, hf, φ, hφ, hlim⟩ :=
    (isCompact_lipschitz_family d ‖Torus.value u‖
      (∑ i : Fin d, ‖Torus.gradient i u‖₊)).tendsto_subseq hmem
  have heq (n : ℕ) : BoundedContinuousFunction.toLp 1 (torusMeasure d) ℝ (F n) =
      Torus.value (Torus.ofSmooth 1 (smoothApprox u n)) := by
    apply Lp.ext
    exact (BoundedContinuousFunction.coeFn_toLp 1 (torusMeasure d) ℝ (F n)).trans
      (Torus.value_ofSmooth 1 (smoothApprox u n)).symm
  have hlimit : BoundedContinuousFunction.toLp 1 (torusMeasure d) ℝ f =
      Torus.value (toW11 u) := by
    apply tendsto_nhds_unique
      (((BoundedContinuousFunction.toLp 1 (torusMeasure d) ℝ).continuous.tendsto f).comp hlim)
    simpa only [Function.comp_def, heq] using
      (smoothApprox_tendsto_L1 u).comp hφ.tendsto_atTop
  refine ⟨f, ?_, hf⟩
  have hrep := (BoundedContinuousFunction.coeFn_toLp 1 (torusMeasure d) ℝ f).symm
  rw [hlimit] at hrep
  exact hrep.trans (value_toW11 u)

/-- The endpoint translation estimate with the sharper dimension-free Euclidean constant. -/
theorem norm_translate_sub_le {d : ℕ} (u : Torus.W1p d ⊤)
    (h : EuclideanSpace ℝ (Fin d)) :
    ‖Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
        (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
        (Torus.value u) - Torus.value u‖ ≤
      ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  obtain ⟨f, hrep, _, hlip⟩ := exists_lipschitz_representative u
  have hpoint (x : UnitAddTorus (Fin d)) :
      ‖f (x + torusQuotient d h) - f x‖ ≤
        ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
    have hb := hlip.dist_le_mul (torusSection d x + h) (torusSection d x)
    have hq : torusQuotient d (torusSection d x + h) = x + torusQuotient d h := by
      change torusQuotient d (torusSection d x) + torusQuotient d h = _
      rw [show torusQuotient d (torusSection d x) = x from
        (cellEquiv d).symm_apply_apply x]
    simpa only [hq, show torusQuotient d (torusSection d x) = x from
      (cellEquiv d).symm_apply_apply x, dist_eq_norm, add_sub_cancel_left,
      NNReal.coe_sum, coe_nnnorm, mul_comm] using hb
  have hnonneg : 0 ≤ ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by positivity
  have hbound : ∀ᵐ x ∂torusMeasure d,
      ‖(Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
          (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
          (Torus.value u) - Torus.value u) x‖ ≤
        ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
    filter_upwards [Lp.coeFn_sub
      (Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
        (measurePreserving_add_right (torusMeasure d) (torusQuotient d h)) (Torus.value u))
      (Torus.value u), Lp.coeFn_compMeasurePreserving (Torus.value u)
        (measurePreserving_add_right (torusMeasure d) (torusQuotient d h)), hrep,
      (measurePreserving_add_right (torusMeasure d)
        (torusQuotient d h)).quasiMeasurePreserving.ae hrep]
      with x hsub hcomp hx hshift
    simpa only [hsub, Pi.sub_apply, hcomp, Function.comp_def, ← hx, ← hshift] using hpoint x
  simpa using Lp.norm_le_of_ae_bound hnonneg hbound

end TorusLipschitz

/-- At p = ∞, Sobolev functions on the torus satisfy the translation estimate. -/
theorem norm_torusTranslate_value_sub_le_top {d : ℕ} (u : Torus.W1p d ⊤)
    (h : EuclideanSpace ℝ (Fin d)) :
    ‖Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
        (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
        (Torus.value u) - Torus.value u‖ ≤
      (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  have hs := TorusLipschitz.norm_translate_sub_le u h
  rcases d with _ | d
  · simpa using hs
  · refine hs.trans ?_
    have hd : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
    have hnonneg : 0 ≤ ‖h‖ * ∑ i : Fin (d + 1), ‖Torus.gradient i u‖ := by positivity
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hd hnonneg

/-- At p = ∞, bounded sets in the torus Sobolev space have relatively compact images
in L∞. -/
theorem torus_rellich_compact_top {d : ℕ} {s : Set (Torus.W1p d ⊤)}
    (hs : Bornology.IsBounded s) :
    IsCompact (closure (Torus.value '' s)) := by
  obtain ⟨R, hR, hbound⟩ := hs.exists_pos_norm_lt
  let K : ℝ≥0 := (d : ℝ≥0) * ⟨R, hR.le⟩
  let A : Set (UnitAddTorus (Fin d) →ᵇ ℝ) :=
    {f | (∀ x, ‖f x‖ ≤ R) ∧ LipschitzWith K (fun x => f (torusQuotient d x))}
  have hc := (TorusLipschitz.isCompact_lipschitz_family d R K).image
    (BoundedContinuousFunction.toLp ⊤ (torusMeasure d) ℝ).continuous
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨f, hrep, hnorm, hlip⟩ := TorusLipschitz.exists_lipschitz_representative u
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x
    exact (hnorm x).trans ((Torus.norm_value_le u).trans (hbound u hu).le)
  · apply hlip.weaken
    have hb : ∑ i : Fin d, ‖Torus.gradient i u‖ ≤ (d : ℝ) * R := by
      calc
        _ ≤ ∑ _i : Fin d, R := Finset.sum_le_sum fun i _ =>
          (Torus.norm_gradient_le u i).trans (hbound u hu).le
        _ = _ := by simp
    apply NNReal.coe_le_coe.mp
    change ((∑ i : Fin d, ‖Torus.gradient i u‖₊ : ℝ≥0) : ℝ) ≤ (d : ℝ) * R
    simpa only [NNReal.coe_sum, coe_nnnorm] using hb
  · apply Lp.ext
    exact (BoundedContinuousFunction.coeFn_toLp ⊤ (torusMeasure d) ℝ f).trans hrep

/-- At p = ∞, a bounded torus Sobolev sequence has a subsequence converging in L∞. -/
theorem torus_rellich_subsequence_top {d : ℕ} {u : ℕ → Torus.W1p d ⊤}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (f : Lp ℝ ⊤ (torusMeasure d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Torus.value (u (φ n))) atTop (𝓝 f) := by
  obtain ⟨f, _, φ, hφ, hlim⟩ := (torus_rellich_compact_top hu).tendsto_subseq
    (fun n => subset_closure ⟨u n, Set.mem_range_self n, rfl⟩)
  exact ⟨f, φ, hφ, hlim⟩

end

end AnalysisBase.Sobolev
