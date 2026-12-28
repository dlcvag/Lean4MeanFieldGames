/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderTimeGreen
import AnalysisBase.Sobolev.CylinderPositivity

/-!
# Endpoint defects in the weak limit of time measures

Let `uₙ` have time measures `τₙ` and averaged time traces `aₙ` at `t = 0` and `bT` at `t = T`, and
let `uₙ → v` in `L¹`. The weak-* limit of the `L¹` data `aₙ` at `t = 0` is a measure `A`, which
need not be the trace `a₀` of the limit `v`; the trace at `t = T` of `v`, `b`, need not be `bT`.
For every continuous `ρ` on the closed cylinder,

`∫ ρ dτₙ → ∫ ρ dσ + ∫ ρ(T,·)(bT - b) + ∫ ρ(0,·) a₀ - ∫ ρ(0,·) dA`

where `σ` is the time measure of `v`. For `C¹` test functions this follows from two applications of
the time Green formula `time_green`; the general case follows by uniform approximation
(`exists_c1Test_uniform_approx`) and the uniform bound on `|τₙ|(Q)`.

* `AnalysisBase.BoundedVariation.endpointDefect`: the limit functional.
* `AnalysisBase.BoundedVariation.endpoint_defect_limit`: the theorem.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Functional

variable {d : ℕ}

/-- The functional `ρ ↦ ∫ ρ dσ + ∫ ρ(T,·)(bT - b) + ∫ ρ(0,·) a₀ - ∫ ρ(0,·) dA`. -/
def endpointDefect (T : ℝ) (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (A : SignedMeasure (UnitAddTorus (Fin d))) (bT b a₀ : UnitAddTorus (Fin d) → ℝ)
    (ρ : ℝ × UnitAddTorus (Fin d) → ℝ) : ℝ :=
  (∫ᵛ z, ρ z ∂•σ) + (∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d) +
    (∫ x, ρ (0, x) * a₀ x ∂torusMeasure d) - ∫ᵛ x, ρ (0, x) ∂•A

/-- A bound on the integral of a bounded function against a finite signed measure. -/
theorem norm_signed_integral_le {α : Type*} [MeasurableSpace α] (ν : SignedMeasure α)
    {h : α → ℝ} {ε : ℝ} (hb : ∀ᵐ z ∂ν.variation, |h z| ≤ ε) :
    ‖∫ᵛ z, h z ∂•ν‖ ≤ ε * (ν.variation univ).toReal := by
  have hb' : ∀ᵐ z ∂ν.variation, ‖h z‖ ≤ ε := by
    filter_upwards [hb] with z hz
    rwa [Real.norm_eq_abs]
  have h1 : ‖∫ᵛ z, h z ∂[ContinuousLinearMap.lsmul ℝ ℝ; ν]‖ ≤
      ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ν.variation.real univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const hb'
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  by_cases hz : ν.variation = 0
  · simp [hz] at h1 ⊢
    exact h1
  have hε0 : 0 ≤ ε := by
    have : (ae ν.variation).NeBot := ae_neBot.mpr hz
    obtain ⟨z, hz'⟩ := hb'.exists
    exact (norm_nonneg _).trans hz'
  have h4 : ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left h2 hε0
  have h5 : 0 ≤ ν.variation.real univ := measureReal_nonneg
  have h6 : ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ν.variation.real univ ≤
      ε * 1 * ν.variation.real univ := mul_le_mul_of_nonneg_right h4 h5
  rw [mul_one] at h6
  exact h1.trans h6

end Functional

section Estimates

variable {d : ℕ} {T : ℝ}

theorem ae_mem_closedCylinder {ν : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hν : ν.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0) :
    ∀ᵐ z ∂ν.variation, z ∈ Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := by
  have : ∀ᵐ z ∂ν.variation, z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    mem_ae_iff.mpr hν
  filter_upwards [this] with z hz
  exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, trivial⟩

/-- A function continuous on the closed cylinder is integrable against a finite signed measure
carried by the open cylinder. -/
theorem signed_integrable_continuousOn {ν : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hν : ν.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    {ρ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hρ : ContinuousOn ρ (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) :
    ν.Integrable ρ := by
  have hae := ae_mem_closedCylinder hν
  have hrestr : ν.variation.restrict (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) =
      ν.variation := Measure.restrict_eq_self_of_ae_mem hae
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hρ
  refine integrable_of_bounded_signed ν ?_ (M := M) ?_
  · rw [← hrestr]
    exact hρ.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  · filter_upwards [hae] with z hz
    exact hM z hz

/-- Uniformly close functions on the closed cylinder have uniformly close integrals. -/
theorem abs_integral_sub_le {ν : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hν : ν.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    {ρ ρ' : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hρ : ContinuousOn ρ (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))))
    (hρ' : ContinuousOn ρ' (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) {η : ℝ}
    (h : ∀ z ∈ Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))), |ρ' z - ρ z| ≤ η) :
    |(∫ᵛ z, ρ' z ∂•ν) - ∫ᵛ z, ρ z ∂•ν| ≤ η * (ν.variation univ).toReal := by
  rw [← VectorMeasure.integral_fun_sub (signed_integrable_continuousOn hν hρ')
    (signed_integrable_continuousOn hν hρ), ← Real.norm_eq_abs]
  refine norm_signed_integral_le ν (h := fun z => ρ' z - ρ z) ?_
  filter_upwards [ae_mem_closedCylinder hν] with z hz
  exact h z hz

theorem abs_integral_mul_sub_le {w f f' : UnitAddTorus (Fin d) → ℝ}
    (hw : Integrable w (torusMeasure d)) (hf : Measurable f) (hf' : Measurable f') {M M' η : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hM' : ∀ x, |f' x| ≤ M') (h : ∀ x, |f' x - f x| ≤ η) :
    |(∫ x, f' x * w x ∂torusMeasure d) - ∫ x, f x * w x ∂torusMeasure d| ≤
      η * ∫ x, |w x| ∂torusMeasure d := by
  have h1 : Integrable (fun x => f x * w x) (torusMeasure d) :=
    hw.bdd_mul (c := M) hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have h2 : Integrable (fun x => f' x * w x) (torusMeasure d) :=
    hw.bdd_mul (c := M') hf'.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM' x)
  rw [← integral_sub h2 h1, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.abs.const_mul η) (Eventually.of_forall fun x => ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

theorem continuous_face {ρ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hρ : ContinuousOn ρ (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Continuous (fun x : UnitAddTorus (Fin d) => ρ (t, x)) :=
  hρ.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, trivial⟩)

theorem exists_bound_face {ρ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hρ : ContinuousOn ρ (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∃ M : ℝ, ∀ x, |ρ (t, x)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hρ
  exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM (t, x) ⟨ht, trivial⟩⟩

/-- The limit functional is Lipschitz for the uniform distance on the closed cylinder. -/
theorem endpointDefect_sub_le (hT : 0 < T) {σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {A : SignedMeasure (UnitAddTorus (Fin d))} {bT b a₀ : UnitAddTorus (Fin d) → ℝ}
    (hσ : σ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (hbT : Integrable bT (torusMeasure d)) (hb : Integrable b (torusMeasure d))
    (ha₀ : Integrable a₀ (torusMeasure d))
    {ρ ρ' : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hρ : ContinuousOn ρ (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))))
    (hρ' : ContinuousOn ρ' (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) {η : ℝ}
    (h : ∀ z ∈ Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))), |ρ' z - ρ z| ≤ η) :
    |endpointDefect T σ A bT b a₀ ρ' - endpointDefect T σ A bT b a₀ ρ| ≤
      η * ((σ.variation univ).toReal + (∫ x, |bT x - b x| ∂torusMeasure d) +
        (∫ x, |a₀ x| ∂torusMeasure d) + (A.variation univ).toReal) := by
  have hT0 : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have e1 := abs_integral_sub_le hσ hρ hρ' h
  obtain ⟨MT, hMT⟩ := exists_bound_face hρ hT0
  obtain ⟨MT', hMT'⟩ := exists_bound_face hρ' hT0
  obtain ⟨M0, hM0⟩ := exists_bound_face hρ h00
  obtain ⟨M0', hM0'⟩ := exists_bound_face hρ' h00
  have e2 := abs_integral_mul_sub_le (hbT.sub hb) (continuous_face hρ hT0).measurable
    (continuous_face hρ' hT0).measurable hMT hMT' (fun x => h (T, x) ⟨hT0, trivial⟩)
  have e3 := abs_integral_mul_sub_le ha₀ (continuous_face hρ h00).measurable
    (continuous_face hρ' h00).measurable hM0 hM0' (fun x => h (0, x) ⟨h00, trivial⟩)
  have hA : ∀ ρ'' : ℝ × UnitAddTorus (Fin d) → ℝ,
      ContinuousOn ρ'' (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) →
      A.Integrable (fun x => ρ'' (0, x)) := by
    intro ρ'' hρ''
    obtain ⟨M, hM⟩ := exists_bound_face hρ'' h00
    exact integrable_of_bounded_signed A (continuous_face hρ'' h00).measurable.aestronglyMeasurable
      (M := M) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have e4 : |(∫ᵛ x, ρ' (0, x) ∂•A) - ∫ᵛ x, ρ (0, x) ∂•A| ≤ η * (A.variation univ).toReal := by
    rw [← VectorMeasure.integral_fun_sub (hA ρ' hρ') (hA ρ hρ), ← Real.norm_eq_abs]
    refine norm_signed_integral_le A (h := fun x => ρ' (0, x) - ρ (0, x)) ?_
    exact Eventually.of_forall fun x => h (0, x) ⟨h00, trivial⟩
  unfold endpointDefect
  have hsplit : ((∫ᵛ z, ρ' z ∂•σ) + (∫ x, ρ' (T, x) * (bT x - b x) ∂torusMeasure d) +
      (∫ x, ρ' (0, x) * a₀ x ∂torusMeasure d) - ∫ᵛ x, ρ' (0, x) ∂•A) -
      ((∫ᵛ z, ρ z ∂•σ) + (∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d) +
      (∫ x, ρ (0, x) * a₀ x ∂torusMeasure d) - ∫ᵛ x, ρ (0, x) ∂•A) =
      ((∫ᵛ z, ρ' z ∂•σ) - ∫ᵛ z, ρ z ∂•σ) +
      ((∫ x, ρ' (T, x) * (bT x - b x) ∂torusMeasure d) -
        ∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d) +
      ((∫ x, ρ' (0, x) * a₀ x ∂torusMeasure d) - ∫ x, ρ (0, x) * a₀ x ∂torusMeasure d) -
      ((∫ᵛ x, ρ' (0, x) ∂•A) - ∫ᵛ x, ρ (0, x) ∂•A) := by ring
  rw [hsplit]
  have e2' : |(∫ x, ρ' (T, x) * (bT x - b x) ∂torusMeasure d) -
      ∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d| ≤ η * ∫ x, |bT x - b x| ∂torusMeasure d := by
    simpa using e2
  have hη0 : 0 ≤ η := by
    have := h (0, 0) ⟨h00, trivial⟩
    exact (abs_nonneg _).trans this
  have key := abs_add_le (((∫ᵛ z, ρ' z ∂•σ) - ∫ᵛ z, ρ z ∂•σ) +
      ((∫ x, ρ' (T, x) * (bT x - b x) ∂torusMeasure d) -
        ∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d) +
      ((∫ x, ρ' (0, x) * a₀ x ∂torusMeasure d) - ∫ x, ρ (0, x) * a₀ x ∂torusMeasure d))
    (-((∫ᵛ x, ρ' (0, x) ∂•A) - ∫ᵛ x, ρ (0, x) ∂•A))
  have key2 := abs_add_le ((∫ᵛ z, ρ' z ∂•σ) - ∫ᵛ z, ρ z ∂•σ +
      ((∫ x, ρ' (T, x) * (bT x - b x) ∂torusMeasure d) -
        ∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d))
    ((∫ x, ρ' (0, x) * a₀ x ∂torusMeasure d) - ∫ x, ρ (0, x) * a₀ x ∂torusMeasure d)
  have key3 := abs_add_le ((∫ᵛ z, ρ' z ∂•σ) - ∫ᵛ z, ρ z ∂•σ)
    ((∫ x, ρ' (T, x) * (bT x - b x) ∂torusMeasure d) -
        ∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d)
  rw [abs_neg] at key
  rw [sub_eq_add_neg]
  have : |∫ x, ρ' (0, x) * a₀ x ∂torusMeasure d - ∫ x, ρ (0, x) * a₀ x ∂torusMeasure d| ≤
      η * ∫ x, |a₀ x| ∂torusMeasure d := e3
  nlinarith [key, key2, key3, e1, e2', this, e4]

end Estimates

section Limit

variable {d : ℕ} {T : ℝ}

/-- **Endpoint defects in the weak limit.** -/
theorem endpoint_defect_limit
    (u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℕ → ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d))) (a : ℕ → UnitAddTorus (Fin d) → ℝ)
    (bT : UnitAddTorus (Fin d) → ℝ) (v : ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) (a₀ b : UnitAddTorus (Fin d) → ℝ)
    (A : SignedMeasure (UnitAddTorus (Fin d)))
    (hBV : ∀ n, HasAnisotropicBV T (u n) (g n) (τ n))
    (htr : ∀ n, HasTimeTraces T (u n) (a n) bT)
    (hv : HasAnisotropicBV T v h σ) (hvtr : HasTimeTraces T v a₀ b)
    (hL1 : Tendsto (fun n => ∫ z, |u n z - v z| ∂cylinderMeasure d T) atTop (𝓝 0))
    (hA : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
      Tendsto (fun n => ∫ x, ψ x * a n x ∂torusMeasure d) atTop (𝓝 (∫ᵛ x, ψ x ∂•A)))
    (hbound : ∃ C : ℝ, ∀ n, ((τ n).variation univ).toReal +
      (∫ x, |a n x| ∂torusMeasure d) ≤ C)
    (ρ : ℝ × UnitAddTorus (Fin d) → ℝ)
    (hρ : ContinuousOn ρ (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) :
    (∀ n, (τ n).Integrable ρ) ∧ σ.Integrable ρ ∧ A.Integrable (fun x => ρ (0, x)) ∧
      Tendsto (fun n => ∫ᵛ z, ρ z ∂•τ n) atTop
        (𝓝 ((∫ᵛ z, ρ z ∂•σ) + (∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d) +
          (∫ x, ρ (0, x) * a₀ x ∂torusMeasure d) - ∫ᵛ x, ρ (0, x) ∂•A)) := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨hT, huv, -, hσ, hσtime, -⟩ := hv
  have hdata : ∀ n, Integrable (u n) (cylinderMeasure d T) ∧
      (τ n).variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0 ∧
      TimeIdentity d T (u n) (τ n) := fun n => by
    obtain ⟨-, h2, -, h3, h4, -⟩ := hBV n
    exact ⟨h2, h3, h4⟩
  obtain ⟨-, -, -, hbTint, -, -⟩ := htr 0
  have hvtr2 := hvtr
  obtain ⟨-, -, ha₀, hb, -, -⟩ := hvtr2
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hAint : A.Integrable (fun x => ρ (0, x)) := by
    obtain ⟨M, hM⟩ := exists_bound_face hρ h00
    exact integrable_of_bounded_signed A (continuous_face hρ h00).measurable.aestronglyMeasurable
      (M := M) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  refine ⟨fun n => signed_integrable_continuousOn (hdata n).2.1 hρ,
    signed_integrable_continuousOn hσ hρ, hAint, ?_⟩
  -- the case of a test function
  have hC1 : ∀ φ : C1PeriodicTest d, Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•τ n) atTop
      (𝓝 (endpointDefect T σ A bT b a₀ φ.toCylinder)) := by
    intro φ
    have hgn := fun n => time_green hT (hdata n).1 (hdata n).2.1 (hdata n).2.2 (htr n) φ
    obtain ⟨-, hvφt, hbvφ, ha₀φ, hgv⟩ := time_green hT huv hσ hσtime hvtr φ
    obtain ⟨C', hC'⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
    have h1 : Tendsto (fun n => ∫ z, u n z * φ.timeDeriv z ∂cylinderMeasure d T) atTop
        (𝓝 (∫ z, v z * φ.timeDeriv z ∂cylinderMeasure d T)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hL1.const_mul C')
      show ‖(∫ z, u n z * φ.timeDeriv z ∂cylinderMeasure d T) -
        ∫ z, v z * φ.timeDeriv z ∂cylinderMeasure d T‖ ≤
        C' * ∫ z, |u n z - v z| ∂cylinderMeasure d T
      rw [← integral_sub (hgn n).2.1 hvφt, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (((hdata n).1.sub huv).abs.const_mul C')
        ?_
      filter_upwards [hC'] with z hz
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [Real.norm_eq_abs] at hz
      calc |u n z - v z| * |φ.timeDeriv z| ≤ |u n z - v z| * C' :=
            mul_le_mul_of_nonneg_left hz (abs_nonneg _)
        _ = C' * |u n z - v z| := mul_comm _ _
    have h2 : Tendsto (fun n => ∫ x, a n x * φ.toCylinder (0, x) ∂torusMeasure d) atTop
        (𝓝 (∫ᵛ x, φ.toCylinder (0, x) ∂•A)) := by
      have hcont : Continuous (fun x : UnitAddTorus (Fin d) => φ.toCylinder (0, x)) :=
        (continuous_toCylinder φ).comp (continuous_const.prodMk continuous_id)
      have := hA ⟨fun x => φ.toCylinder (0, x), hcont⟩
      simpa [mul_comm] using this
    have hlim := ((tendsto_const_nhds (x := ∫ x, bT x * φ.toCylinder (T, x) ∂torusMeasure d)).sub
      h2).sub h1
    have hbTφ : Integrable (fun x => bT x * φ.toCylinder (T, x)) (torusMeasure d) := (hgn 0).2.2.1
    have heq : endpointDefect T σ A bT b a₀ φ.toCylinder =
        (∫ x, bT x * φ.toCylinder (T, x) ∂torusMeasure d) -
          (∫ᵛ x, φ.toCylinder (0, x) ∂•A) -
          (∫ z, v z * φ.timeDeriv z ∂cylinderMeasure d T) := by
      unfold endpointDefect
      have e1 : (∫ x, φ.toCylinder (T, x) * (bT x - b x) ∂torusMeasure d) =
          (∫ x, bT x * φ.toCylinder (T, x) ∂torusMeasure d) -
            ∫ x, b x * φ.toCylinder (T, x) ∂torusMeasure d := by
        rw [← integral_sub hbTφ hbvφ]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only; ring
      have e2 : (∫ x, φ.toCylinder (0, x) * a₀ x ∂torusMeasure d) =
          ∫ x, a₀ x * φ.toCylinder (0, x) ∂torusMeasure d := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only; ring
      rw [e1, e2]
      linarith [hgv]
    rw [heq]
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    have := (hgn n).2.2.2.2
    simp only
    linarith
  -- uniform approximation
  rw [Metric.tendsto_atTop]
  intro η hη
  set Λ : ℝ := (σ.variation univ).toReal + (∫ x, |bT x - b x| ∂torusMeasure d) +
    (∫ x, |a₀ x| ∂torusMeasure d) + (A.variation univ).toReal with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have h1 : 0 ≤ ∫ x, |bT x - b x| ∂torusMeasure d := integral_nonneg fun x => abs_nonneg _
    have h2 : 0 ≤ ∫ x, |a₀ x| ∂torusMeasure d := integral_nonneg fun x => abs_nonneg _
    have := ENNReal.toReal_nonneg (a := σ.variation univ)
    have := ENNReal.toReal_nonneg (a := A.variation univ)
    linarith
  set K : ℝ := max C 0 + Λ + 1 with hK
  have hK0 : 0 < K := by have := le_max_right C 0; linarith
  set η' : ℝ := η / (3 * K) with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'K : ∀ X : ℝ, 0 ≤ X → X ≤ K → η' * X ≤ η / 3 := by
    intro X hX0 hXK
    calc η' * X ≤ η' * K := mul_le_mul_of_nonneg_left hXK hη'0.le
      _ = η / 3 := by rw [hη']; field_simp
  obtain ⟨φ, hφ⟩ := AnalysisBase.Sobolev.CylinderPositivity.exists_c1Test_uniform_approx hρ hη'0
  have hφc : ContinuousOn φ.toCylinder (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    (continuous_toCylinder φ).continuousOn
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hC1 φ) (η / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have e1 := abs_integral_sub_le (hdata n).2.1 hρ hφc hφ
  have e3 := endpointDefect_sub_le hT (σ := σ) (A := A) (bT := bT) (b := b) (a₀ := a₀) hσ hbTint
    hb ha₀ hρ hφc hφ
  have e2 := hN n hn
  rw [Real.dist_eq] at e2 ⊢
  have hτC : ((τ n).variation univ).toReal ≤ K := by
    have := hC n
    have h1 : 0 ≤ ∫ x, |a n x| ∂torusMeasure d := integral_nonneg fun x => abs_nonneg _
    have := le_max_left C 0
    linarith
  have hτ0 : 0 ≤ ((τ n).variation univ).toReal := ENNReal.toReal_nonneg
  have b1 := hη'K _ hτ0 hτC
  have b3 := hη'K Λ hΛ0 (by linarith [le_max_right C 0])
  have t1 : |(∫ᵛ z, φ.toCylinder z ∂•τ n) - ∫ᵛ z, ρ z ∂•τ n| ≤ η / 3 := e1.trans b1
  have t3 : |endpointDefect T σ A bT b a₀ φ.toCylinder - endpointDefect T σ A bT b a₀ ρ| ≤ η / 3 :=
    e3.trans b3
  obtain ⟨t1a, t1b⟩ := abs_le.mp t1
  obtain ⟨t3a, t3b⟩ := abs_le.mp t3
  obtain ⟨e2a, e2b⟩ := abs_lt.mp e2
  change |(∫ᵛ z, ρ z ∂•τ n) - endpointDefect T σ A bT b a₀ ρ| < η
  rw [abs_lt]
  constructor <;> linarith

end Limit

end

end AnalysisBase.BoundedVariation
