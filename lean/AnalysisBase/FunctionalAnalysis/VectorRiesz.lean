/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Riesz representation of bounded functionals on bounded continuous vector fields

A bounded linear functional `L` on the bounded continuous fields `E →ᵇ E`, with
`E = EuclideanSpace ℝ (Fin d)`, and `‖L‖ ≤ C` is represented on compactly supported fields by
a finite vector measure `D` with values in `E`, of total variation at most `C`:
`(∫ᵛ φ ∂•D) i = L (φ • eᵢ)` for a bounded continuous `φ` with `φ • eᵢ` compactly supported.

The proof extends `L` to a positive functional on the bounded scalar functions of the product of
`E` with the closed Euclidean unit ball (the field `f` becomes the function
`(x, ω) ↦ ⟪f x, ω⟫`, and the constant `C` dominates the norm), represents it by Mathlib's
positive Riesz–Markov theorem, and takes the marginal of the vector measure with density `ω`.
The construction is adapted from the private steps formerly in
`AnalysisBase.BoundedVariation.DerivativeInterface`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.FunctionalAnalysis

noncomputable section

/-- The Euclidean space `ℝ^d`. -/
local notation "𝔼 " d:max => EuclideanSpace ℝ (Fin d)

open Filter
open scoped BoundedContinuousFunction CompactlySupported

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency.types false

/-- The closed Euclidean unit ball, including in dimension zero. -/
private abbrev Ball (d : ℕ) := ↥(Metric.closedBall (0 : 𝔼 d) 1)
/-- The ambient space paired with a bounded vector direction. -/
private abbrev LiftSpace (d : ℕ) := 𝔼 d × Ball d

/-- A vector field viewed as a scalar function of position and direction. -/
private def liftField {d : ℕ} (f : 𝔼 d →ᵇ 𝔼 d) (t : ℝ) : LiftSpace d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => inner ℝ (f z.1) (z.2 : 𝔼 d) + t)
    (by fun_prop) (‖f‖ + ‖t‖) (by
      intro z
      apply (norm_add_le _ _).trans
      apply add_le_add_left
      calc
        ‖inner ℝ (f z.1) (z.2 : 𝔼 d)‖ ≤ ‖f z.1‖ * ‖(z.2 : 𝔼 d)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖f‖ * 1 := mul_le_mul (f.norm_coe_le_norm _)
          (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property)
          (norm_nonneg _) (norm_nonneg _)
        _ = ‖f‖ := mul_one _)

/-- The linear embedding of fields and constants into scalar bounded functions. -/
private def liftLinear (d : ℕ) :
    ((𝔼 d →ᵇ 𝔼 d) × ℝ) →ₗ[ℝ] (LiftSpace d →ᵇ ℝ) where
  toFun p := liftField p.1 p.2
  map_add' p q := by ext z; simp [liftField, inner_add_left]; ring
  map_smul' c p := by ext z; simp [liftField, inner_smul_left]; ring

private theorem liftLinear_injective (d : ℕ) : Function.Injective (liftLinear d) := by
  intro p q hpq
  have ht : p.2 = q.2 := by
    have h := congrArg (fun f : LiftSpace d →ᵇ ℝ => f (0, ⟨0, by simp⟩)) hpq
    simpa [liftLinear, liftField] using h
  apply Prod.ext _ ht
  ext x i
  have he : EuclideanSpace.single i (1 : ℝ) ∈ Metric.closedBall (0 : 𝔼 d) 1 := by simp
  have h := congrArg (fun f : LiftSpace d →ᵇ ℝ => f (x, ⟨_, he⟩)) hpq
  simpa [liftLinear, liftField, ht, EuclideanSpace.inner_single_right] using h

private theorem norm_le_of_lift_nonneg {d : ℕ} {f : 𝔼 d →ᵇ 𝔼 d} {t : ℝ}
    (h : 0 ≤ liftField f t) : ‖f‖ ≤ t := by
  have ht : 0 ≤ t := by
    simpa [liftField] using h (0, ⟨0, by simp⟩)
  apply (BoundedContinuousFunction.norm_le ht).mpr
  intro x
  by_cases hf : f x = 0
  · simpa [hf] using ht
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hunit : -(‖f x‖⁻¹ • f x) ∈ Metric.closedBall (0 : 𝔼 d) 1 := by
    simp [norm_smul, norm_inv, hn]
  have hh := h (x, ⟨_, hunit⟩)
  change 0 ≤ inner ℝ (f x) (-(‖f x‖⁻¹ • f x)) + t at hh
  rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at hh
  have he : ‖f x‖⁻¹ * ‖f x‖ ^ 2 = ‖f x‖ := by field_simp
  rw [he] at hh
  linarith

private theorem positive_lift {d : ℕ} (L : (𝔼 d →ᵇ 𝔼 d) →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ∃ P : (LiftSpace d →ᵇ ℝ) →ₚ[ℝ] ℝ,
      (∀ f t, P (liftField f t) = L f + C * t) := by
  let J := liftLinear d
  let e := LinearEquiv.ofInjective J (liftLinear_injective d)
  let A : ((𝔼 d →ᵇ 𝔼 d) × ℝ) →ₗ[ℝ] ℝ :=
    L.toLinearMap.comp (LinearMap.fst ℝ _ _) +
      C • LinearMap.snd ℝ _ _
  let F : (LiftSpace d →ᵇ ℝ) →ₗ.[ℝ] ℝ :=
    ⟨J.range, A.comp e.symm.toLinearMap⟩
  let cone : PointedCone ℝ (LiftSpace d →ᵇ ℝ) :=
    { carrier := {g | 0 ≤ g}
      zero_mem' := by intro z; exact le_rfl
      add_mem' := fun ha hb z => add_nonneg (ha z) (hb z)
      smul_mem' := fun c _ hg z => mul_nonneg c.property (hg z) }
  obtain ⟨P, hP, hpos⟩ := riesz_extension cone F (by
    intro z hz
    let w := e.symm z
    have hw : J w = z := LinearEquiv.ofInjective_symm_apply _ _
    have hn : ‖w.1‖ ≤ w.2 := norm_le_of_lift_nonneg (by
      change 0 ≤ J w
      rw [hw]
      exact hz)
    change 0 ≤ L w.1 + C * w.2
    have hb := L.le_opNorm w.1
    have ha := neg_le_abs (L w.1)
    rw [← Real.norm_eq_abs] at ha
    have hb' : ‖L w.1‖ ≤ C * ‖w.1‖ :=
      hb.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hc := mul_le_mul_of_nonneg_left hn hC
    linarith) (by
      intro y
      let w : ((𝔼 d →ᵇ 𝔼 d) × ℝ) := (0, ‖y‖)
      refine ⟨e w, ?_⟩
      change 0 ≤ (e w : LiftSpace d →ᵇ ℝ) + y
      intro z
      have h := y.neg_norm_le_apply z
      change 0 ≤ (J w) z + y z
      simpa [J, liftLinear, liftField, w, add_comm] using (neg_le_iff_add_nonneg.mp h))
  refine ⟨PositiveLinearMap.mk₀ P (fun z hz => hpos z hz), ?_⟩
  intro f t
  have h := hP (e (f, t))
  change P (J (f, t)) = A (e.symm (e (f, t))) at h
  rw [e.symm_apply_apply] at h
  exact h

/-- Restrict a positive bounded-function functional to compactly supported tests. -/
private def compactPositive {d : ℕ} (P : (LiftSpace d →ᵇ ℝ) →ₚ[ℝ] ℝ) :
    C_c(LiftSpace d, ℝ) →ₚ[ℝ] ℝ where
  toFun f := P f.toBoundedContinuousFunction
  map_add' f g := by
    change P (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction) = _
    exact map_add P _ _
  map_smul' c f := by
    change P (c • f.toBoundedContinuousFunction) = _
    exact map_smul P c _
  monotone' _ _ h := P.monotone' h

private theorem finite_positive_riesz {d : ℕ}
    (P : (LiftSpace d →ᵇ ℝ) →ₚ[ℝ] ℝ) (C : ℝ)
    (hP : P (BoundedContinuousFunction.const _ 1) = C) :
    ∃ μ : Measure (LiftSpace d), μ univ ≤ ENNReal.ofReal C ∧
      ∀ f : C_c(LiftSpace d, ℝ), ∫ z, f z ∂μ = P f.toBoundedContinuousFunction := by
  let Q := compactPositive P
  let μ := RealRMK.rieszMeasure Q
  refine ⟨μ, ?_, fun f => RealRMK.integral_rieszMeasure Q f⟩
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  obtain ⟨f, hfK, hfc, _, hfb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let fc : C_c(LiftSpace d, ℝ) := ⟨f, hfc⟩
  calc
    μ K ≤ ENNReal.ofReal (Q fc) :=
      RealRMK.rieszMeasure_le_of_eq_one Q (fun z => (hfb z).1) hK hfK
    _ ≤ ENNReal.ofReal C := by
      apply ENNReal.ofReal_le_ofReal
      rw [← hP]
      exact P.monotone' (fun z => (hfb z).2)

private theorem lifted_riesz {d : ℕ} (L : (𝔼 d →ᵇ 𝔼 d) →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ∃ μ : Measure (LiftSpace d), μ univ ≤ ENNReal.ofReal C ∧
      ∀ f : 𝔼 d →ᵇ 𝔼 d, HasCompactSupport f →
        (∫ z, inner ℝ (f z.1) (z.2 : 𝔼 d) ∂μ) = L f := by
  obtain ⟨P, hP⟩ := positive_lift L hC hL
  have hP1 : P (BoundedContinuousFunction.const _ 1) = C := by
    have hzero : liftField (0 : 𝔼 d →ᵇ 𝔼 d) 1 =
        BoundedContinuousFunction.const _ 1 := by ext; simp [liftField]
    simpa [hzero] using hP 0 1
  obtain ⟨μ, hμ, hrep⟩ := finite_positive_riesz P C hP1
  refine ⟨μ, hμ, fun f hfc => ?_⟩
  have hc : HasCompactSupport (liftField f 0) := by
    apply HasCompactSupport.intro (hfc.prod (isCompact_univ : IsCompact (univ : Set (Ball d))))
    intro z hz
    have hx : z.1 ∉ tsupport f := by simpa using hz
    simp [liftField, image_eq_zero_of_notMem_tsupport hx]
  let fc : C_c(LiftSpace d, ℝ) := ⟨(liftField f 0).toContinuousMap, hc⟩
  have he := hrep fc
  have he' : fc.toBoundedContinuousFunction = liftField f 0 := by ext; rfl
  rw [he'] at he
  simpa [fc, liftField] using he.trans (hP f 0)

private theorem lifted_density {d : ℕ} (μ : Measure (LiftSpace d)) [IsFiniteMeasure μ] :
    Integrable (fun z : LiftSpace d => (z.2 : 𝔼 d)) μ ∧
      (μ.withDensityᵥ (fun z : LiftSpace d => (z.2 : 𝔼 d))).variation ≤ μ := by
  have hm : AEStronglyMeasurable (fun z : LiftSpace d => (z.2 : 𝔼 d)) μ :=
    (continuous_subtype_val.comp continuous_snd).aestronglyMeasurable
  have hb (z : LiftSpace d) : ‖(z.2 : 𝔼 d)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property
  have hi : Integrable (fun z : LiftSpace d => (z.2 : 𝔼 d)) μ :=
    (integrable_const (1 : ℝ)).mono' hm (Filter.Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  rw [Measure.variation_withDensityᵥ hi]
  calc
    μ.withDensity (fun z : LiftSpace d => ‖(z.2 : 𝔼 d)‖ₑ) ≤ μ.withDensity 1 :=
      withDensity_mono (Filter.Eventually.of_forall fun z => by
        change ‖(z.2 : 𝔼 d)‖ₑ ≤ 1
        simpa only [← ofReal_norm, ENNReal.ofReal_le_one] using hb z)
    _ = μ := by simp

/-- **Integration against a vector measure with a density.** For an integrable field `v` and a
bounded measurable scalar function `φ`, the integral of `φ` against the vector measure `v μ` is
`∫ φ v dμ`. -/
theorem integral_withDensity_vector {α : Type*} [MeasurableSpace α] {d : ℕ}
    (μ : Measure α) (v : α → 𝔼 d) (hv : Integrable v μ) (φ : α → ℝ) (hφ : Measurable φ)
    (hφb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂•(μ.withDensityᵥ v)) = ∫ x, φ x • v x ∂μ := by
  let ν := μ.withDensityᵥ v
  let : IsFiniteMeasure ν.variation := by
    refine ⟨?_⟩
    rw [Measure.variation_withDensityᵥ hv, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hv.hasFiniteIntegral
  have hsint (s : SimpleFunc α ℝ) : Integrable (fun x => s x • v x) μ := by
    obtain ⟨C, hC⟩ := s.exists_forall_norm_le
    exact hv.bdd_smul C s.aestronglyMeasurable (Eventually.of_forall hC)
  have hsimp (s : SimpleFunc α ℝ) :
      (∫ᵛ x, s x ∂•ν) = ∫ x, s x • v x ∂μ := by
    induction s using SimpleFunc.induction with
    | @const c A hA =>
      have hpiece : (SimpleFunc.piecewise A hA (SimpleFunc.const α c)
          (SimpleFunc.const α 0) : α → ℝ) = A.indicator (fun _ => c) := by
        ext x
        simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
        rfl
      rw [hpiece, VectorMeasure.integral_indicator_const _ hA]
      change c • (μ.withDensityᵥ v) A = _
      rw [withDensityᵥ_apply hv hA]
      have hind : (fun x => A.indicator (fun _ => c) x • v x) =
          A.indicator (fun x => c • v x) := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx]
      rw [hind, integral_indicator hA, integral_smul]
    | @add f g _ hf hg =>
      simp only [SimpleFunc.coe_add, Pi.add_apply, add_smul]
      rw [VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure
        g.integrable_of_isFiniteMeasure, hf, hg, integral_add (hsint f) (hsint g)]
  obtain ⟨C, hC⟩ := hφb
  let s : ℕ → SimpleFunc α ℝ := fun n => SimpleFunc.approxOn φ hφ univ 0 (mem_univ _) n
  have hbound (n : ℕ) (x : α) : ‖s n x‖ ≤ C + C :=
    (SimpleFunc.norm_approxOn_zero_le hφ (mem_univ _) x n).trans
      (add_le_add (hC x) (hC x))
  have hlim (x : α) : Tendsto (fun n => s n x) atTop (𝓝 (φ x)) :=
    SimpleFunc.tendsto_approxOn hφ (mem_univ _) (by simp)
  have hleft : Tendsto (fun n => ∫ᵛ x, s n x ∂•ν) atTop (𝓝 (∫ᵛ x, φ x ∂•ν)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C + C)
      (fun n => (s n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
  have hright : Tendsto (fun n => ∫ x, s n x • v x ∂μ) atTop
      (𝓝 (∫ x, φ x • v x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (C + C) * ‖v x‖)
      (fun n => (s n).aestronglyMeasurable.smul hv.aestronglyMeasurable)
      (hv.norm.const_mul _) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (hlim x).smul_const (v x))
    change ‖s n x • v x‖ ≤ (C + C) * ‖v x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound n x) (norm_nonneg _)
  exact tendsto_nhds_unique hleft (by simpa only [hsimp] using hright)


/-- **Vector Riesz representation.** A bounded linear functional `L` on the bounded continuous
fields of `ℝ^d` with `‖L‖ ≤ C` is represented, on compactly supported fields `φ • eᵢ`, by a
finite vector measure `D` of total variation at most `C`. -/
theorem vector_riesz_representation {d : ℕ}
    (L : (𝔼 d →ᵇ 𝔼 d) →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ∃ D : VectorMeasure (𝔼 d) (𝔼 d), D.variation univ ≤ ENNReal.ofReal C ∧
      ∀ (φ : 𝔼 d →ᵇ ℝ) (f : 𝔼 d →ᵇ 𝔼 d) (i : Fin d),
        HasCompactSupport f → (∀ x, f x = φ x • EuclideanSpace.single i 1) →
          (∫ᵛ x, φ x ∂•D) i = L f := by
  obtain ⟨μ, hμ, hrep⟩ := lifted_riesz L hC hL
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
  let v : LiftSpace d → 𝔼 d := fun z => z.2
  obtain ⟨hv, hν⟩ := lifted_density μ
  let ν := μ.withDensityᵥ v
  let : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le μ hν
  let D := ν.map Prod.fst
  refine ⟨D, ?_, ?_⟩
  · calc
      D.variation univ ≤ (ν.variation.map Prod.fst) univ :=
        VectorMeasure.variation_map_le univ
      _ = ν.variation univ := by simp [Measure.map_apply measurable_fst]
      _ ≤ μ univ := hν univ
      _ ≤ ENNReal.ofReal C := hμ
  · intro φ f i hfc hfi
    let ψ := φ.compContinuous (⟨Prod.fst, continuous_fst⟩ : C(LiftSpace d, 𝔼 d))
    have hψ : ν.Integrable (φ ∘ Prod.fst) := ψ.integrable ν.variation
    have hid : (∫ᵛ x, φ x ∂•D) = ∫ z, ψ z • v z ∂μ := by
      rw [VectorMeasure.integral_map measurable_fst
        φ.continuous.aestronglyMeasurable hψ]
      exact integral_withDensity_vector μ v hv ψ ψ.continuous.measurable
        ⟨‖ψ‖, ψ.norm_coe_le_norm⟩
    rw [hid]
    have hi : Integrable (fun z => ψ z • v z) μ :=
      hv.bdd_smul ‖ψ‖ ψ.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall ψ.norm_coe_le_norm)
    calc
      (∫ z, ψ z • v z ∂μ) i = ∫ z, (ψ z • v z) i ∂μ :=
        ((EuclideanSpace.proj i).integral_comp_comm hi).symm
      _ = ∫ z, inner ℝ (f z.1) (z.2 : 𝔼 d) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp [hfi, ψ, v, inner_smul_left, EuclideanSpace.inner_single_left]
      _ = L f := hrep f hfc

end

end AnalysisBase.FunctionalAnalysis
