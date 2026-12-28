/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # Representation of a bounded functional on bounded continuous functions by a signed measure

Let `L` be a continuous linear functional on `E d →ᵇ ℝ`, with `‖L‖ ≤ C`. Then there is a finite
signed measure `ν` on `E d`, of total variation at most `C`, with `L f = ∫ f dν` for every
bounded continuous `f` of compact support.

The proof is the scalar version of `vector_riesz_representation` in
`AnalysisBase.BoundedVariation.DerivativeInterface`, which it follows step by step: a positive
extension (M. Riesz) of the functional to bounded continuous functions on `E d × [-1, 1]`, then
Mathlib's positive Riesz–Markov theorem, then the density `z ↦ z.2` and the marginal on `E d`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported

namespace AnalysisBase.BoundedVariation

noncomputable section

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency.types false

/-- The ambient space paired with a bounded direction in `[-1, 1]`. -/
private abbrev ILift (d : ℕ) := E d × Icc (-1 : ℝ) 1

/-- A function viewed as a scalar function of position and direction. -/
private def liftFun {d : ℕ} (f : E d →ᵇ ℝ) (t : ℝ) : ILift d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => f z.1 * (z.2 : ℝ) + t)
    (by fun_prop) (‖f‖ + ‖t‖) (by
      intro z
      apply (norm_add_le _ _).trans
      apply add_le_add_left
      calc
        ‖f z.1 * (z.2 : ℝ)‖ = ‖f z.1‖ * ‖(z.2 : ℝ)‖ := norm_mul _ _
        _ ≤ ‖f‖ * 1 := mul_le_mul (f.norm_coe_le_norm _)
          (by rw [Real.norm_eq_abs, abs_le]; exact z.2.property) (norm_nonneg _)
          (norm_nonneg _)
        _ = ‖f‖ := mul_one _)

/-- The linear embedding of functions and constants into scalar bounded functions. -/
private def liftLin (d : ℕ) : ((E d →ᵇ ℝ) × ℝ) →ₗ[ℝ] (ILift d →ᵇ ℝ) where
  toFun p := liftFun p.1 p.2
  map_add' p q := by ext z; simp [liftFun]; ring
  map_smul' c p := by ext z; simp [liftFun]; ring

private theorem liftLin_injective (d : ℕ) : Function.Injective (liftLin d) := by
  intro p q hpq
  have ht : p.2 = q.2 := by
    have h := congrArg (fun f : ILift d →ᵇ ℝ => f (0, ⟨0, by simp⟩)) hpq
    simpa [liftLin, liftFun] using h
  apply Prod.ext _ ht
  ext x
  have h := congrArg (fun f : ILift d →ᵇ ℝ => f (x, ⟨1, by simp⟩)) hpq
  simpa [liftLin, liftFun, ht] using h

private theorem norm_le_of_liftFun_nonneg {d : ℕ} {f : E d →ᵇ ℝ} {t : ℝ}
    (h : 0 ≤ liftFun f t) : ‖f‖ ≤ t := by
  have ht : 0 ≤ t := by
    simpa [liftFun] using h (0, ⟨0, by simp⟩)
  apply (BoundedContinuousFunction.norm_le ht).mpr
  intro x
  rw [Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ f x * (-1) + t := h (x, ⟨-1, by simp⟩)
  have h2 : 0 ≤ f x * 1 + t := h (x, ⟨1, by simp⟩)
  constructor <;> linarith

private theorem positive_liftFun {d : ℕ} (L : (E d →ᵇ ℝ) →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ∃ P : (ILift d →ᵇ ℝ) →ₚ[ℝ] ℝ,
      (∀ f t, P (liftFun f t) = L f + C * t) := by
  let J := liftLin d
  let e := LinearEquiv.ofInjective J (liftLin_injective d)
  let A : ((E d →ᵇ ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    L.toLinearMap.comp (LinearMap.fst ℝ _ _) +
      C • LinearMap.snd ℝ _ _
  let F : (ILift d →ᵇ ℝ) →ₗ.[ℝ] ℝ :=
    ⟨J.range, A.comp e.symm.toLinearMap⟩
  let cone : PointedCone ℝ (ILift d →ᵇ ℝ) :=
    { carrier := {g | 0 ≤ g}
      zero_mem' := by intro z; exact le_rfl
      add_mem' := fun ha hb z => add_nonneg (ha z) (hb z)
      smul_mem' := fun c _ hg z => mul_nonneg c.property (hg z) }
  obtain ⟨P, hP, hpos⟩ := riesz_extension cone F (by
    intro z hz
    let w := e.symm z
    have hw : J w = z := LinearEquiv.ofInjective_symm_apply _ _
    have hn : ‖w.1‖ ≤ w.2 := norm_le_of_liftFun_nonneg (by
      change 0 ≤ J w
      rw [hw]
      exact hz)
    change 0 ≤ L w.1 + C * w.2
    have hb := L.le_opNorm w.1
    have ha := neg_le_abs (L w.1)
    rw [← Real.norm_eq_abs] at ha
    have hb' : ‖L w.1‖ ≤ C * ‖w.1‖ := hb.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hc := mul_le_mul_of_nonneg_left hn hC
    linarith) (by
      intro y
      let w : ((E d →ᵇ ℝ) × ℝ) := (0, ‖y‖)
      refine ⟨e w, ?_⟩
      change 0 ≤ (e w : ILift d →ᵇ ℝ) + y
      intro z
      have h := y.neg_norm_le_apply z
      change 0 ≤ (J w) z + y z
      simpa [J, liftLin, liftFun, w, add_comm] using (neg_le_iff_add_nonneg.mp h))
  refine ⟨PositiveLinearMap.mk₀ P (fun z hz => hpos z hz), ?_⟩
  intro f t
  have h := hP (e (f, t))
  change P (J (f, t)) = A (e.symm (e (f, t))) at h
  rw [e.symm_apply_apply] at h
  exact h

/-- Restrict a positive bounded-function functional to compactly supported tests. -/
private def compactPositiveI {d : ℕ} (P : (ILift d →ᵇ ℝ) →ₚ[ℝ] ℝ) :
    C_c(ILift d, ℝ) →ₚ[ℝ] ℝ where
  toFun f := P f.toBoundedContinuousFunction
  map_add' f g := by
    change P (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction) = _
    exact map_add P _ _
  map_smul' c f := by
    change P (c • f.toBoundedContinuousFunction) = _
    exact map_smul P c _
  monotone' _ _ h := P.monotone' h

private theorem finite_positive_riesz_I {d : ℕ}
    (P : (ILift d →ᵇ ℝ) →ₚ[ℝ] ℝ) (C : ℝ)
    (hP : P (BoundedContinuousFunction.const _ 1) = C) :
    ∃ μ : Measure (ILift d), μ univ ≤ ENNReal.ofReal C ∧
      ∀ f : C_c(ILift d, ℝ), ∫ z, f z ∂μ = P f.toBoundedContinuousFunction := by
  let Q := compactPositiveI P
  let μ := RealRMK.rieszMeasure Q
  refine ⟨μ, ?_, fun f => RealRMK.integral_rieszMeasure Q f⟩
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  obtain ⟨f, hfK, hfc, _, hfb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let fc : C_c(ILift d, ℝ) := ⟨f, hfc⟩
  calc
    μ K ≤ ENNReal.ofReal (Q fc) :=
      RealRMK.rieszMeasure_le_of_eq_one Q (fun z => (hfb z).1) hK hfK
    _ ≤ ENNReal.ofReal C := by
      apply ENNReal.ofReal_le_ofReal
      rw [← hP]
      exact P.monotone' (fun z => (hfb z).2)

private theorem lifted_riesz_I {d : ℕ} (L : (E d →ᵇ ℝ) →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ∃ μ : Measure (ILift d), μ univ ≤ ENNReal.ofReal C ∧
      ∀ f : E d →ᵇ ℝ, HasCompactSupport f →
        (∫ z, f z.1 * (z.2 : ℝ) ∂μ) = L f := by
  obtain ⟨P, hP⟩ := positive_liftFun L hC hL
  have hP1 : P (BoundedContinuousFunction.const _ 1) = C := by
    have hzero : liftFun (0 : E d →ᵇ ℝ) 1 =
        BoundedContinuousFunction.const _ 1 := by ext; simp [liftFun]
    simpa [hzero] using hP 0 1
  obtain ⟨μ, hμ, hrep⟩ := finite_positive_riesz_I P C hP1
  refine ⟨μ, hμ, fun f hfc => ?_⟩
  have hc : HasCompactSupport (liftFun f 0) := by
    apply HasCompactSupport.intro
      (hfc.prod (isCompact_univ : IsCompact (univ : Set (Icc (-1 : ℝ) 1))))
    intro z hz
    have hx : z.1 ∉ tsupport f := by simpa using hz
    simp [liftFun, image_eq_zero_of_notMem_tsupport hx]
  let fc : C_c(ILift d, ℝ) := ⟨(liftFun f 0).toContinuousMap, hc⟩
  have he := hrep fc
  have he' : fc.toBoundedContinuousFunction = liftFun f 0 := by ext; rfl
  rw [he'] at he
  simpa [fc, liftFun] using he.trans (hP f 0)

private theorem lifted_density_I {d : ℕ} (μ : Measure (ILift d)) [IsFiniteMeasure μ] :
    Integrable (fun z : ILift d => (z.2 : ℝ)) μ ∧
      (μ.withDensityᵥ (fun z : ILift d => (z.2 : ℝ))).variation ≤ μ := by
  have hm : AEStronglyMeasurable (fun z : ILift d => (z.2 : ℝ)) μ :=
    (continuous_subtype_val.comp continuous_snd).aestronglyMeasurable
  have hb (z : ILift d) : ‖(z.2 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; exact z.2.property
  have hi : Integrable (fun z : ILift d => (z.2 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).mono' hm (Filter.Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  rw [Measure.variation_withDensityᵥ hi]
  calc
    μ.withDensity (fun z : ILift d => ‖(z.2 : ℝ)‖ₑ) ≤ μ.withDensity 1 :=
      withDensity_mono (Filter.Eventually.of_forall fun z => by
        change ‖(z.2 : ℝ)‖ₑ ≤ 1
        simpa only [← ofReal_norm, ENNReal.ofReal_le_one] using hb z)
    _ = μ := by simp

private theorem integral_withDensity_real {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (v : α → ℝ) (hv : Integrable v μ)
    (hν : (μ.withDensityᵥ v).variation ≤ μ) (φ : α → ℝ) (hφ : Measurable φ)
    (hφb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂•(μ.withDensityᵥ v)) = ∫ x, φ x • v x ∂μ := by
  let ν := μ.withDensityᵥ v
  let : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ hν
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

/-- **Representation of a bounded functional by a finite signed measure.** A continuous linear
functional `L` on bounded continuous real functions on `E d`, with `‖L‖ ≤ C`, is integration on
compactly supported functions against a signed measure of total variation at most `C`. -/
theorem exists_signedMeasure_of_functional {d : ℕ}
    (L : (E d →ᵇ ℝ) →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ∃ D : SignedMeasure (E d), D.variation univ ≤ ENNReal.ofReal C ∧
      ∀ f : E d →ᵇ ℝ, HasCompactSupport f → (∫ᵛ x, f x ∂•D) = L f := by
  obtain ⟨μ, hμ, hrep⟩ := lifted_riesz_I L hC hL
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
  let v : ILift d → ℝ := fun z => z.2
  obtain ⟨hv, hν⟩ := lifted_density_I μ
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
  · intro φ hfc
    let ψ := φ.compContinuous (⟨Prod.fst, continuous_fst⟩ : C(ILift d, E d))
    have hψ : ν.Integrable (φ ∘ Prod.fst) := ψ.integrable ν.variation
    have hid : (∫ᵛ x, φ x ∂•D) = ∫ z, ψ z • v z ∂μ := by
      rw [VectorMeasure.integral_map measurable_fst
        φ.continuous.aestronglyMeasurable hψ]
      exact integral_withDensity_real μ v hv hν ψ ψ.continuous.measurable
        ⟨‖ψ‖, ψ.norm_coe_le_norm⟩
    rw [hid, ← hrep φ hfc]
    rfl

end

end AnalysisBase.BoundedVariation
